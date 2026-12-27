import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s24145 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109962706092099) (lf 155653) (lf 155653)) (node (lf 7583703087) (lf 9298240002412830916708) (lf 7583703087) (lf 7583703087)) (node (lf 14295916741) (lf 1071934785230585870) (lf 14295916741) (lf 14295916741)) (lf 2089087)) (node (node (lf 783713206178758790) (lf 1080971125838446656) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825639465) (lf 792718200235491354) (lf 3825639465) (lf 3825639465)) (node (lf 1099008066820260036) (lf 8707655920994969059354) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424553)) (node (node (lf 120409073885339) (lf 109962706092056) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 103360401735731) (lf 1564735) (lf 1564735)) (node (lf 8855504637150434525356) (lf 1071946879858491428) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408215)) (node (node (lf 8412526037914533249156) (lf 1135012670757371968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 693632416530776078) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224480056518695862450) (lf 891816085681651772) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136348770959384))) (node (node (node (lf 1335431) (lf 864786795295408174) (lf 1335431) (lf 1335431)) (node (lf 1080961229026328744) (lf 135805658841139) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711868629) (lf 8781388850795878055956) (lf 16711868629) (lf 16711868629)) (lf 70926889590897)) (node (node (lf 10403094675) (lf 1144024269602144328) (lf 10403094675) (lf 10403094675)) (node (lf 67623924883483) (lf 1112496871106445348) (lf 67623924883483) (lf 67623924883483)) (node (lf 8121016421) (lf 84668704227354) (lf 8121016421) (lf 8121016421)) (lf 3359031)) (node (node (lf 6241624093) (lf 8855247889082935050268) (lf 6241624093) (lf 6241624093)) (node (lf 17114325179) (lf 1112519962998456388) (lf 17114325179) (lf 17114325179)) (node (lf 9372026984762366017742) (lf 108857020432426) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3244397)) (node (node (lf 3288670245) (lf 1144052855360962684) (lf 3288670245) (lf 3288670245)) (node (lf 1679555) (lf 78070694625294) (lf 1679555) (lf 1679555)) (node (lf 16980549813) (lf 8781541999571487998020) (lf 16980549813) (lf 16980549813)) (lf 954870333855924252))) (node (node (node (lf 1220741) (lf 1026919680415924276) (lf 1220741) (lf 1220741)) (node (lf 93091568025198314593337380) (lf 882803942785318926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846119067) (lf 846758099980615700) (lf 16846119067) (lf 16846119067)) (lf 3195149)) (node (node (lf 810733704834072708) (lf 1117010364661170262) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860085) (lf 135802839924778) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121098281) (lf 90168543756324) (lf 8121098281) (lf 8121098281)) (lf 3473729)) (node (node (lf 10671546511) (lf 8855473070163815612446) (lf 10671546511) (lf 10671546511)) (node (lf 12953559217) (lf 8590590003) (lf 12953559217) (lf 12953559217)) (node (lf 8657969261) (lf 846773495559323696) (lf 8657969261) (lf 8657969261)) (lf 3252619)) (node (node (lf 103915728511141) (lf 8412670159695316156468) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 7305757407988951777294) (lf 5436465223) (lf 5436465223)) (node (lf 16712114361) (lf 1071965570347958342) (lf 16712114361) (lf 16712114361)) (lf 878304192522305566))) (node (node (node (lf 11208351879) (lf 1080966174479351866) (lf 11208351879) (lf 11208351879)) (node (lf 516119) (lf 98415821193230) (lf 516119) (lf 516119)) (node (lf 15504007331) (lf 8781713109969049321492) (lf 15504007331) (lf 15504007331)) (lf 3473689)) (node (node (lf 963857191810515078) (lf 1117019164512288870) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 139100906021021) (lf 96762392371248) (lf 139100906021021) (lf 139100906021021)) (node (lf 1639378441399517284) (lf 8707745998485074772004) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162443)) (node (node (lf 10773348927599102173218) (lf 864786797510000686) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412670172896167502018) (lf 666610815545278478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1007733) (lf 1062946276331094064) (lf 1007733) (lf 1007733)) (lf 107212987154456)) (node (node (lf 131403519221927) (lf 9372081002112122585152) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 891790797853736974) (lf 6107603027) (lf 6107603027)) (node (lf 9372081034554964132026) (lf 1071986461069115484) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 107213927809064)))) (node (node (node (node (lf 286727) (lf 126456924831846) (lf 286727) (lf 286727)) (node (lf 11216124835161333678120) (lf 9298276037806919712880) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443416725) (lf 7305604288900155785236) (lf 16443416725) (lf 16443416725)) (lf 115457138711704186634616894)) (node (node (lf 7600842271574514024582) (lf 1135014321366990912) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362543129) (lf 1112496870435356698) (lf 4362543129) (lf 4362543129)) (node (lf 9003074083391570215076) (lf 846761398515499034) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244331)) (node (node (lf 8043618171440365453450) (lf 1080989262411497496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523358271) (lf 891820490371940420) (lf 8523358271) (lf 8523358271)) (node (lf 1957999) (lf 96762392346666) (lf 1957999) (lf 1957999)) (lf 3277149)) (node (node (lf 3154452519) (lf 1080973873275338824) (lf 3154452519) (lf 3154452519)) (node (lf 1477224663142154308) (lf 7231862345302922264590) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8121131061) (lf 1062952873400860732) (lf 8121131061) (lf 8121131061)) (lf 139651063988248))) (node (node (node (lf 1597579) (lf 1080971124630487086) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 738668407637180430) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 81369229508628) (lf 1745097) (lf 1745097)) (lf 14167680481138641338432)) (node (node (lf 7748434236364146507923) (lf 1035944475614822484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001528627387) (lf 135800692539428) (lf 138001528627387) (lf 138001528627387)) (node (lf 7584145481) (lf 1062934181703286810) (lf 7584145481) (lf 7584145481)) (lf 3359035)) (node (node (lf 103914386186389) (lf 8855301932278463594524) (lf 103914386186389) (lf 103914386186389)) (node (lf 9371810785588751483038) (lf 6174670899) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9372026984762097385646) (lf 129749620490282) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3162479)) (node (node (lf 11342766245) (lf 9150485876150976970798) (lf 11342766245) (lf 11342766245)) (node (lf 1695939) (lf 1071934784022069262) (lf 1695939) (lf 1695939)) (node (lf 9298276040562678857908) (lf 1062957271447371844) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1035935127148740636))) (node (node (node (lf 13221666949) (lf 1080971125033140276) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447573) (lf 98415820800014) (lf 103916265447573) (lf 103916265447573)) (node (lf 1567320846287716436) (lf 882786896999645204) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3326221)) (node (node (lf 7822230220957683957892) (lf 1035953267949748324) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723839311901) (lf 16576544810) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449976939) (lf 792723699739787300) (lf 7449976939) (lf 7449976939)) (lf 3178821)) (node (node (lf 1302685) (lf 9297942731852075089960) (lf 1302685) (lf 1302685)) (node (lf 565315) (lf 135805658841180) (lf 565315) (lf 565315)) (node (lf 70926084186161) (lf 882802290296651824) (lf 70926084186161) (lf 70926084186161)) (lf 3539321)) (node (node (lf 103365905588388) (lf 8412580091001303466042) (lf 103365905588388) (lf 103365905588388)) (node (lf 6375989319) (lf 8707709957593427836942) (lf 6375989319) (lf 6375989319)) (node (lf 8389615675) (lf 1071965571556163654) (lf 8389615675) (lf 8389615675)) (lf 963857191004717086))) (node (node (node (lf 11275387012) (lf 1135009370007896122) (lf 11275387012) (lf 11275387012)) (node (lf 1515687) (lf 806241100255068180) (lf 1515687) (lf 1515687)) (node (lf 6778806341) (lf 7305649328194964455450) (lf 6778806341) (lf 6778806341)) (lf 3195163)) (node (node (lf 153935386189846) (lf 1117024662070427760) (lf 153935386189846) (lf 153935386189846)) (node (lf 139101174472877) (lf 135801497944112) (lf 139101174472877) (lf 139101174472877)) (node (lf 139104127639725) (lf 891802892347424804) (lf 139104127639725) (lf 139104127639725)) (lf 3293515)) (node (node (lf 95119098552483) (lf 1116988376643207214) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412670172895966150788) (lf 8781316789903305113614) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007267) (lf 1071953475720151088) (lf 2007267) (lf 2007267)) (lf 107214463729688)) (node (node (lf 131403384938639) (lf 9371972920119112007752) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 78071500242958) (lf 14698602707) (lf 14698602707)) (lf 70926889492541) (lf 1026927928699289640)))) (node (node (node (node (lf 9518817198302440767492) (lf 136352529481848) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106114751783081) (lf 135799215906830) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641372183) (lf 738671705568083988) (lf 52232641372183) (lf 52232641372183)) (lf 140204511772862)) (node (node (lf 663601) (lf 963880284506996808) (lf 663601) (lf 663601)) (node (lf 12416622761) (lf 84668569772058) (lf 12416622761) (lf 12416622761)) (node (lf 7449927751) (lf 7305793443383040573466) (lf 7449927751) (lf 7449927751)) (lf 3359023)) (node (node (lf 33537051025429) (lf 8855148809891132719132) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228243487) (lf 107764152762436) (lf 4228243487) (lf 4228243487)) (node (lf 110620845065368920025317422) (lf 891816085010481194) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211615)) (node (node (lf 11745435815) (lf 1144039661221429348) (lf 11745435815) (lf 11745435815)) (node (lf 1646789) (lf 738668410522861582) (lf 1646789) (lf 1646789)) (node (lf 7852564533) (lf 1071960072789917756) (lf 7852564533) (lf 7852564533)) (lf 107213927710748))) (node (node (node (lf 7158066364012550996100) (lf 1135014320159031342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417811) (lf 98415820488718) (lf 417811) (lf 417811)) (node (lf 136353804878024) (lf 7305703368091958116372) (lf 136353804878024) (lf 136353804878024)) (lf 3293443)) (node (node (lf 29139004465171) (lf 1117009268907638868) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150620029082) (lf 98417297309732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6912811049) (lf 1071941382300352538) (lf 6912811049) (lf 6912811049)) (lf 3178813)) (node (node (lf 52228882915351) (lf 8855464061865049227292) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788228421268288241712) (lf 12013256784) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70926084202605) (lf 130850474541098) (lf 70926084202605) (lf 70926084202605)) (lf 3309935)) (node (node (lf 12416524453) (lf 9150620984139798331438) (lf 12416524453) (lf 12416524453)) (node (lf 1794243) (lf 7305703364793423233038) (lf 1794243) (lf 1794243)) (node (lf 974951) (lf 1062957271447470148) (lf 974951) (lf 974951)) (lf 1116999920441557020))) (node (node (node (lf 2617368583) (lf 1135014320561684532) (lf 2617368583) (lf 2617368583)) (node (lf 6936804533563976614036) (lf 135799216242702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825364451359) (lf 891794096254402580) (lf 69825364451359) (lf 69825364451359)) (lf 3326223)) (node (node (lf 5838675991) (lf 1117018061242564708) (lf 5838675991) (lf 5838675991)) (node (lf 11658900736126696718364) (lf 135805658841130) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8255266859) (lf 8781442902787499622436) (lf 8255266859) (lf 8255266859)) (lf 3293509)) (node (node (lf 1335331) (lf 9150485872852442087464) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 135805658988654) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991998988336) (lf 891809488611885104) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3391869)) (node (node (lf 1062952877965025444) (lf 8855337980866691924032) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6375989263) (lf 882783597659455502) (lf 6375989263) (lf 6375989263)) (node (lf 16980599019) (lf 8590688336) (lf 16980599019) (lf 16980599019)) (lf 1080950781316562974))) (node (node (node (lf 13423149190) (lf 900827140743299136) (lf 13423149190) (lf 13423149190)) (node (lf 1466535) (lf 98416223453204) (lf 1466535) (lf 1466535)) (node (lf 6778560549) (lf 891797393312661530) (lf 6778560549) (lf 6778560549)) (lf 3326235)) (node (node (lf 32437673615379) (lf 1144046259834699888) (lf 32437673615379) (lf 32437673615379)) (node (lf 139100905971869) (lf 1112518862144634928) (lf 139100905971869) (lf 139100905971869)) (node (lf 139104396091597) (lf 1071946878650286116) (lf 139104396091597) (lf 139104396091597)) (lf 3244369)) (node (node (lf 99517413531813) (lf 1135006073687605300) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 6493947546356924235790) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023651) (lf 96765613948976) (lf 2023651) (lf 2023651)) (lf 109964249595928)) (node (node (lf 1071953480082833550) (lf 9372026963314640552008) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 78073916162062) (lf 1744981) (lf 1744981)) (lf 114852675792889672658288700) (lf 1135014319756378152)))) (node (node (node (node (lf 1335429) (lf 139651064365182) (lf 1335429) (lf 1335429)) (node (lf 132503030833321) (lf 135802302988339) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134423) (lf 738671708118220820) (lf 14430134423) (lf 14430134423)) (lf 70927023841345)) (node (node (lf 5570207763) (lf 1080973874818842696) (lf 5570207763) (lf 5570207763)) (node (lf 16711622825) (lf 90163376373796) (lf 16711622825) (lf 16711622825)) (node (lf 1108012517094375590) (lf 8707745992987516633114) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391797)) (node (node (lf 51131384569883) (lf 1080958479038808092) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575583) (lf 1112518863486812228) (lf 12953575583) (lf 12953575583)) (node (lf 140203907735783) (lf 107757508788266) (lf 140203907735783) (lf 140203907735783)) (lf 3539301)) (node (node (lf 11745419399) (lf 1135039059036438640) (lf 11745419399) (lf 11745419399)) (node (lf 876611) (lf 792711602964348942) (lf 876611) (lf 876611)) (node (lf 16712114389) (lf 891820483728162884) (lf 16712114389) (lf 16712114389)) (lf 837755301926486044))) (node (node (node (lf 565253) (lf 864790093830291508) (lf 565253) (lf 565253)) (node (lf 1466515) (lf 1112485874513608718) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 8707655917696434176020) (lf 6376087579) (lf 6376087579)) (lf 3514795)) (node (node (lf 46732801187861) (lf 1026938372113596502) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738222026805) (lf 98418102239274) (lf 35738222026805) (lf 35738222026805)) (node (lf 8121000009) (lf 90165322530852) (lf 8121000009) (lf 8121000009)) (lf 3350935)) (node (node (lf 10551960982613777367054) (lf 9372026939125384740892) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575613) (lf 135805524607056) (lf 12953575613) (lf 12953575613)) (node (lf 7584211025) (lf 846773493143404592) (lf 7584211025) (lf 7584211025)) (lf 3359091)) (node (node (lf 1342130966160039970) (lf 8855301945472603127860) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1925259) (lf 8707655914397899292686) (lf 1925259) (lf 1925259)) (node (lf 2023655) (lf 1062957272789778500) (lf 2023655) (lf 2023655)) (lf 94568604327966))) (node (node (node (lf 1237127) (lf 878307492936286266) (lf 1237127) (lf 1237127)) (node (lf 9002857884217955877012) (lf 1062927585371848718) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12913288357382577569822) (lf 1062930883168305172) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3277077)) (node (node (lf 14429642899) (lf 1144039659006836836) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665325) (lf 882803945067020336) (lf 103916399665325) (lf 103916399665325)) (node (lf 1941613) (lf 7305793448880598712356) (lf 1941613) (lf 1941613)) (lf 3227975)) (node (node (lf 1351717) (lf 8855473075661373751336) (lf 1351717) (lf 1351717)) (node (lf 11953940565910847266882) (lf 6493920524759159963662) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132507124990128) (lf 8781541988576371720240) (lf 132507124990128) (lf 132507124990128)) (lf 3441023)) (node (node (lf 61026184060943) (lf 9298239982621621616704) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714383) (lf 8781532962685419290638) (lf 16040714383) (lf 16040714383)) (node (lf 17114816731) (lf 1071986461069115472) (lf 17114816731) (lf 17114816731)) (lf 1134993976845107230))) (node (node (node (lf 17985404932) (lf 1026927930309902400) (lf 17985404932) (lf 17985404932)) (node (lf 2023591) (lf 81371847163924) (lf 2023591) (lf 2023591)) (node (lf 130307497681061) (lf 7305703371390492999706) (lf 130307497681061) (lf 130307497681061)) (lf 3178789)) (node (node (lf 10404369013426501156891) (lf 1144050657881211000) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9298023808194401697948) (lf 103359462211635) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497500845) (lf 1071946878650384420) (lf 130307497500845) (lf 130307497500845)) (lf 3391829)) (node (node (lf 125905424130181) (lf 900825490133680192) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486430125394151096454) (lf 693632413309550606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056403) (lf 882808886426894396) (lf 2056403) (lf 2056403)) (lf 126453166161944)) (node (node (lf 1450033) (lf 9372026971011221946454) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 1062927584633536526) (lf 51132995510293) (lf 51132995510293)) (lf 1139548161054703804) (lf 102266125246522))))) (node (node (node (node (node (lf 286725) (lf 116561320181844) (lf 286725) (lf 286725)) (node (lf 4362477609) (lf 9372026978707803340900) (lf 4362477609) (lf 4362477609)) (node (lf 14295916693) (lf 6493947549655459119124) (lf 14295916693) (lf 14295916693)) (lf 70927023726687)) (node (node (lf 927828394254614662) (lf 1116998270033264704) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825639449) (lf 806241100657721370) (lf 3825639449) (lf 3825639449)) (node (lf 1099008066820260004) (lf 792718205402873882) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3506473)) (node (node (lf 6862900449933387776138) (lf 131952938975256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592315) (lf 1071960072789655603) (lf 4362592315) (lf 4362592315)) (node (lf 9298240007368015970476) (lf 846773490995822634) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539287)) (node (node (lf 8412526040113556504708) (lf 1144019870012129344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 738668407033200654) (lf 4899528773) (lf 4899528773)) (node (lf 2007157) (lf 891816088902877244) (lf 2007157) (lf 2007157)) (lf 136352529055768))) (node (node (node (lf 1597575) (lf 878307492130979886) (lf 1597575) (lf 1597575)) (node (lf 1080969475564880044) (lf 806225706689396750) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761481) (lf 738671711339446292) (lf 1761481) (lf 1761481)) (lf 70926889590849)) (node (node (lf 14161191059) (lf 963886881576763476) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 1112497970618089508) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6913040457) (lf 1062934181703188506) (lf 6913040457) (lf 6913040457)) (lf 3408183)) (node (node (lf 10478164998020038606868) (lf 9297969746852769595420) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 108857020432435) (lf 12819226783) (lf 12819226783)) (node (lf 9372026984762366017710) (lf 108857825738794) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3260781)) (node (node (lf 3825541157) (lf 8855301942174068244526) (lf 3825541157) (lf 3825541157)) (node (lf 1794253) (lf 78071499931662) (lf 1794253) (lf 1794253)) (node (lf 16443547861) (lf 891820486949388356) (lf 16443547861) (lf 16443547861)) (lf 963877533110681628))) (node (node (node (lf 1351813) (lf 1026927929504596020) (lf 1351813) (lf 1351813)) (node (lf 93091568025198314593337364) (lf 891811142040076302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 137453652033690) (lf 846758102396534804) (lf 137453652033690) (lf 137453652033690)) (lf 3244301)) (node (node (lf 954848892909928580) (lf 1117010368419266646) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860061) (lf 108856349188138) (lf 68723570860061) (lf 68723570860061)) (node (lf 8120770601) (lf 6936768495413189017636) (lf 8120770601) (lf 8120770601)) (lf 3506497)) (node (node (lf 12819095695) (lf 9372026940224896368670) (lf 12819095695) (lf 12819095695)) (node (lf 12953526449) (lf 12013535312) (lf 12953526449) (lf 12953526449)) (node (lf 7584194641) (lf 7305793455477668479024) (lf 7584194641) (lf 7584194641)) (lf 3424633)) (node (node (lf 130304007577765) (lf 8855464075059188760628) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 846754800640425998) (lf 6376005711) (lf 6376005711)) (node (lf 136905708437688) (lf 108860241739846) (lf 136905708437688) (lf 136905708437688)) (lf 864777999202385950))) (node (node (node (lf 13355835527) (lf 1080971125435793466) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123072213014) (lf 806234503185203220) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15772442787) (lf 1071938083765469204) (lf 15772442787) (lf 15772442787)) (lf 3490073)) (node (node (lf 153933305790484) (lf 1135033563021803622) (lf 153933305790484) (lf 153933305790484)) (node (lf 106115557138605) (lf 98418102501424) (lf 106115557138605) (lf 106115557138605)) (node (lf 1639378441600868452) (lf 8781532974780047196196) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195211)) (node (node (lf 10773348921001831055364) (lf 900815594529030190) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7822338331541218279556) (lf 666610816350584846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 111830139851395718072385586) (lf 1071953475720052784) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13087637528)) (node (node (lf 105015240155279) (lf 8486529204579442917448) (lf 105015240155279) (lf 105015240155279)) (node (lf 102157552558725185994768402) (lf 8707754993589701623822) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2072701) (lf 130850474541148) (lf 2072701) (lf 2072701)) (lf 878307491728326696)))) (node (node (node (node (lf 286739) (lf 131952939196528) (lf 286739) (lf 286739)) (node (lf 97318524526761) (lf 9372063014101892137072) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098995421161226388) (lf 693635711844433940) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204578824383)) (node (node (lf 401423) (lf 1144019867797536832) (lf 401423) (lf 401423)) (node (lf 8120705081) (lf 84667764465690) (lf 8120705081) (lf 8120705081)) (node (lf 1099008066820014244) (lf 8707709964190497603610) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3260715)) (node (node (lf 8043618172539877081226) (lf 1080990361923141656) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 1112497972765573188) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574823) (lf 96763331870762) (lf 69826572574823) (lf 69826572574823)) (lf 3293533)) (node (node (lf 6912548903) (lf 1117002670294368328) (lf 6912548903) (lf 6912548903)) (node (lf 13490512069) (lf 7305649321597894688782) (lf 13490512069) (lf 13490512069)) (node (lf 8389566549) (lf 1071960072789819452) (lf 8389566549) (lf 8389566549)) (lf 711654512359882780))) (node (node (node (lf 1335443) (lf 1116988374428614702) (lf 1335443) (lf 1335443)) (node (lf 434227) (lf 806234502782550030) (lf 434227) (lf 434227)) (node (lf 2040021) (lf 81370034814996) (lf 2040021) (lf 2040021)) (lf 3162371)) (node (node (lf 1220629) (lf 1080980468130512980) (lf 1220629) (lf 1220629)) (node (lf 138001394393243) (lf 90166127910948) (lf 138001394393243) (lf 138001394393243)) (node (lf 7584145449) (lf 1071941381092245530) (lf 7584145449) (lf 7584145449)) (lf 3391803)) (node (node (lf 12684861589) (lf 9298023790048298139676) (lf 12684861589) (lf 12684861589)) (node (lf 1581121) (lf 12013240400) (lf 1581121) (lf 1581121)) (node (lf 9372022478413690945710) (lf 130849266335786) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3211631)) (node (node (lf 11879653543) (lf 8486529190285791756334) (lf 11879653543) (lf 11879653543)) (node (lf 1794255) (lf 78073915850766) (lf 1794255) (lf 1794255)) (node (lf 2023543) (lf 1071964470836330564) (lf 2023543) (lf 2023543)) (lf 1080949681804935196))) (node (node (node (lf 13221798021) (lf 1116991672963498036) (lf 13221798021) (lf 13221798021)) (node (lf 101716973625493) (lf 135799216144398) (lf 101716973625493) (lf 101716973625493)) (node (lf 1567303803656110108) (lf 8707745989688981749780) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3162383)) (node (node (lf 954862087519248516) (lf 1035953271707844708) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 68723570810909) (lf 6174433322) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315742763) (lf 792723700545093668) (lf 7315742763) (lf 7315742763)) (lf 3195205)) (node (node (lf 1581215) (lf 9371729708147047514152) (lf 1581215) (lf 1581215)) (node (lf 581699) (lf 1071986465699643500) (lf 581699) (lf 581699)) (node (lf 8657969233) (lf 8707746005082144538672) (lf 8657969233) (lf 8657969233)) (lf 3187075)) (node (node (lf 129754184655012) (lf 8855301948771138011194) (lf 129754184655012) (lf 129754184655012)) (node (lf 7449731143) (lf 8781496933888400261134) (lf 7449731143) (lf 7449731143)) (node (lf 8523833435) (lf 6308986960) (lf 8523833435) (lf 8523833435)) (lf 963877533244899358))) (node (node (node (lf 13422870660) (lf 1135014320964337722) (lf 13422870660) (lf 13422870660)) (node (lf 1515671) (lf 1112485874916261908) (lf 1515671) (lf 1515671)) (node (lf 7315693637) (lf 738675006653104154) (lf 7315693637) (lf 7315693637)) (lf 3244315)) (node (node (lf 153935386189844) (lf 1135039056821846128) (lf 153935386189844) (lf 153935386189844)) (node (lf 139101174472861) (lf 98418102616112) (lf 139101174472861) (lf 139101174472861)) (node (lf 139104396091621) (lf 90166128148516) (lf 139104396091621) (lf 139104396091621)) (lf 3342667)) (node (node (lf 99517145063587) (lf 837768498280611892) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 666610818766503950) (lf 1630279) (lf 1630279)) (node (lf 2007251) (lf 96765613932592) (lf 2007251) (lf 2007251)) (lf 107214866432024)) (node (node (lf 131404458745999) (lf 9150620998433449492552) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 78071634460686) (lf 14430134419) (lf 14430134419)) (lf 70926889361469) (lf 1035935127954047016)))) (node (node (node (node (lf 1106053) (lf 138550008963196) (lf 1106053) (lf 1106053)) (node (lf 132503030849705) (lf 135800021213210) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248672278) (lf 6493992585651732906004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204243271870)) (node (node (lf 149538950479886) (lf 1026930675532202056) (lf 149538950479886) (lf 149538950479886)) (node (lf 16711622837) (lf 1071941381091909658) (lf 16711622837) (lf 16711622837)) (node (lf 6912794663) (lf 882790194729222170) (lf 6912794663) (lf 6912794663)) (lf 3440943)) (node (node (lf 51129237069845) (lf 810742501396086812) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341855) (lf 135802840121412) (lf 8523341855) (lf 8523341855)) (node (lf 110621361578709332567638062) (lf 103359462211626) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3277151)) (node (node (lf 11342766215) (lf 1080990365949755494) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 8707601871202370748430) (lf 745551) (lf 745551)) (node (lf 7852433461) (lf 103362683699260) (lf 7852433461) (lf 7852433461)) (lf 783712106397941788))) (node (node (node (lf 1089541) (lf 1144021519413788718) (lf 1089541) (lf 1089541)) (node (lf 1482931) (lf 135799215833102) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 792714903646765076) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 29139004497941) (lf 1135023667417153620) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126003273486450842) (lf 1071946878650048548) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8121098341) (lf 792723697592254500) (lf 8121098341) (lf 8121098341)) (lf 3244349)) (node (node (lf 52228882915343) (lf 9371981903129110954012) (lf 52228882915343) (lf 52228882915343)) (node (lf 11806492703664705601592) (lf 16576659536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129856946257) (lf 7231970450385677025328) (lf 62129856946257) (lf 62129856946257)) (lf 3342703)) (node (node (lf 12416589993) (lf 9298239972726016966702) (lf 12416589993) (lf 12416589993)) (node (lf 1925315) (lf 792711605111881742) (lf 1925315) (lf 1925315)) (node (lf 974935) (lf 1071964470836428868) (lf 974935) (lf 974935)) (lf 1135014318951071772))) (node (node (node (lf 4764852231) (lf 1144013270727770164) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759972) (lf 135799216259086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418591) (lf 8781541973183208931348) (lf 69825364418591) (lf 69825364418591)) (lf 3490065)) (node (node (lf 5838659603) (lf 1117018065000661092) (lf 5838659603) (lf 5838659603)) (node (lf 106115557187765) (lf 846773490995847216) (lf 106115557187765) (lf 106115557187765)) (node (lf 16040960235) (lf 846766895268331556) (lf 16040960235) (lf 16040960235)) (lf 3342661)) (node (node (lf 2885984291) (lf 8486529186987256873000) (lf 2885984291) (lf 2885984291)) (node (lf 1859779) (lf 5682263785514463297550) (lf 1859779) (lf 1859779)) (node (lf 132507192107185) (lf 891809489417191472) (lf 132507192107185) (lf 132507192107185)) (lf 3416479)) (node (node (lf 1433647) (lf 8855464081656258527296) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 882783598464761870) (lf 7449731087) (lf 7449731087)) (node (lf 16980599003) (lf 129749620605008) (lf 16980599003) (lf 16980599003)) (lf 1080971123556745246))) (node (node (node (lf 13423149188) (lf 954870336271843392) (lf 13423149188) (lf 13423149188)) (node (lf 1564839) (lf 81371847065620) (lf 1564839) (lf 1564839)) (node (lf 59930162274341) (lf 84667764391962) (lf 59930162274341) (lf 59930162274341)) (lf 3490077)) (node (node (lf 50031738707987) (lf 1135043454868357240) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100905906333) (lf 1071955129416925232) (lf 139100905906333) (lf 139100905906333)) (node (lf 139104396091565) (lf 90168544067620) (lf 139104396091565) (lf 139104396091565)) (lf 3260753)) (node (node (lf 95119098552453) (lf 864793394579767354) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 6936669404126758780942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023635) (lf 8781713125362212110384) (lf 2023635) (lf 2023635)) (lf 116561319460888)) (node (node (lf 1071961176731410574) (lf 8855473099850629562452) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51132995625029) (lf 1062927584633520142) (lf 51132995625029) (lf 51132995625029)) (lf 139105067180221) (lf 1144021519011135528)))) (node (node (node (node (lf 1597573) (lf 878300895061114926) (lf 1597573) (lf 1597573)) (node (lf 132504104607917) (lf 16576544819) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430036119) (lf 738671708923527188) (lf 14430036119) (lf 14430036119)) (lf 70927023808625)) (node (node (lf 1812127763) (lf 1117002668079775816) (lf 1812127763) (lf 1812127763)) (node (lf 1116998273120764072) (lf 98417296883748) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1108016365720617126) (lf 8781532969282489057306) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424565)) (node (node (lf 4093878293) (lf 6862999529118679597084) (lf 4093878293) (lf 4093878293)) (node (lf 17114341567) (lf 1071964470836232243) (lf 17114341567) (lf 17114341567)) (node (lf 132507192058031) (lf 107758448312362) (lf 132507192058031) (lf 132507192058031)) (lf 3309929)) (node (node (lf 15503581351) (lf 1144046258291196016) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 846754799298101262) (lf 876635) (lf 876635)) (node (lf 16712114357) (lf 891820484533469252) (lf 16712114357) (lf 16712114357)) (lf 878304192388087836))) (node (node (node (lf 2483200005) (lf 878307492533633076) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 846754799298174990) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 8781442893991406600212) (lf 6107586587) (lf 6107586587)) (lf 3547567)) (node (node (lf 83417800140907063963435012) (lf 1026938375871692886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738222026781) (lf 135801497583658) (lf 35738222026781) (lf 35738222026781)) (node (lf 8120999977) (lf 90166127837220) (lf 8120999977) (lf 8120999977)) (lf 3375425)) (node (node (lf 10671579287) (lf 9298275991627431346204) (lf 10671579287) (lf 10671579287)) (node (lf 12953575601) (lf 130849266335795) (lf 12953575601) (lf 12953575601)) (node (lf 7584210993) (lf 846773493277622320) (lf 7584210993) (lf 7584210993)) (lf 3391859)) (node (node (lf 1342130966965370923) (lf 8486403092794760036404) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8634058124478226382986) (lf 8781442890692871716878) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2023639) (lf 108857825820742) (lf 2023639) (lf 2023639)) (lf 107213927727134))) (node (node (node (lf 1368199) (lf 954870335869190202) (lf 1368199) (lf 1368199)) (node (lf 466995) (lf 1112518859862933518) (lf 466995) (lf 466995)) (node (lf 6913040483) (lf 1071938082557263892) (lf 6913040483) (lf 6913040483)) (lf 3375385)) (node (node (lf 10671546503) (lf 1144039662764933220) (lf 10671546503) (lf 10671546503)) (node (lf 139100906021045) (lf 1112496871911751728) (lf 139100906021045) (lf 139100906021045)) (node (lf 68726792478821) (lf 882795692287361060) (lf 68726792478821) (lf 68726792478821)) (lf 3293511)) (node (node (lf 55528894275619) (lf 9150620980841263448104) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953868501719538221060) (lf 6936642382528994508814) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132507124990128) (lf 891809491833110576) (lf 132507124990128) (lf 132507124990128)) (lf 3309953)) (node (node (lf 61026049810447) (lf 9372026958916594040896) (lf 61026049810447) (lf 61026049810447)) (node (lf 130855776862350) (lf 882783600880680974) (lf 130855776862350) (lf 130855776862350)) (node (lf 17114816699) (lf 129750962896976) (lf 17114816699) (lf 17114816699)) (lf 1135014319085289502))) (node (node (node (lf 1171471) (lf 1035933476740448320) (lf 1171471) (lf 1171471)) (node (lf 9076653869361316282518) (lf 806234503587856410) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 134706081079493) (lf 792718202181648410) (lf 134706081079493) (lf 134706081079493)) (lf 3227941)) (node (node (lf 10404369013426366930962) (lf 1144052856904466556) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9298023808194401632412) (lf 103366106153020) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139104127393965) (lf 1062939679261442084) (lf 139104127393965) (lf 139104127393965)) (lf 3490133)) (node (node (lf 6641602578041397330052) (lf 1026926279700283456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 693632414114856974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056371) (lf 882808887232200764) (lf 2056371) (lf 2056371)) (lf 126456924258328)) (node (node (lf 3288719401) (lf 8855473108646722584676) (lf 3288719401) (lf 3288719401)) (node (lf 64327672045589) (lf 1071934784022495246) (lf 64327672045589) (lf 64327672045589)) (lf 139105000128700) (lf 107214867365946))))) (node (node (node (node (node (lf 548869) (lf 125355869429860) (lf 548869) (lf 548869)) (node (lf 7583703081) (lf 9150666050922397696102) (lf 7583703081) (lf 7583703081)) (node (lf 16443416773) (lf 6936669407425293664276) (lf 16443416773) (lf 16443416773)) (lf 70927023726655)) (node (node (lf 927837190347636870) (lf 1116999922857476160) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8120639541) (lf 1112485875318915098) (lf 8120639541) (lf 8120639541)) (node (lf 1062975421309026468) (lf 7231970438291049119770) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162411)) (node (node (lf 8043492070650799079562) (lf 1035937872303685656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592303) (lf 103366106546236) (lf 4362592303) (lf 4362592303)) (node (lf 9298226494919463764140) (lf 882802288551657514) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178845)) (node (node (lf 8412526040113757855876) (lf 1026930677746794568) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416071) (lf 6493992582353198022670) (lf 5436416071) (lf 5436416071)) (node (lf 8389599349) (lf 103360267681852) (lf 8389599349) (lf 8389599349)) (lf 138547794247704))) (node (node (node (lf 1204363) (lf 1026916381881040942) (lf 1204363) (lf 1204363)) (node (lf 1080969475564880040) (lf 1112470481350590478) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 2040023) (lf 792714901499232276) (lf 2040023) (lf 2040023)) (lf 70926889525313)) (node (node (lf 10403111059) (lf 1026937272601968724) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 90165322604580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6913040425) (lf 1071941381092147226) (lf 6913040425) (lf 6913040425)) (lf 3424567)) (node (node (lf 10537361557) (lf 7084387479601361141788) (lf 10537361557) (lf 10537361557)) (node (lf 17114325167) (lf 108863664291910) (lf 17114325167) (lf 17114325167)) (node (lf 8855513644349823500462) (lf 6174670890) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309933)) (node (node (lf 10920724719606218145828) (lf 8412616113201252728878) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925325) (lf 78071634149390) (lf 1925325) (lf 1925325)) (node (lf 16443547829) (lf 107758314192964) (lf 16443547829) (lf 16443547829)) (lf 1026906486276390940))) (node (node (node (lf 1613957) (lf 1035935128759353396) (lf 1613957) (lf 1613957)) (node (lf 93091568007182266614972436) (lf 1112497969141694478) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 51133398294557) (lf 7305793440084505690132) (lf 51133398294557) (lf 51133398294557)) (lf 3260685)) (node (node (lf 954862087519248530) (lf 1135024763170685014) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35738221977629) (lf 5369126954) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282160192310947151912) (lf 7231916400593078714404) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3522881)) (node (node (lf 855771350710796430) (lf 783720904437121064) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 869299194305118384) (lf 16576938064) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7584194609) (lf 882802289357127728) (lf 7584194609) (lf 7584194609)) (lf 3449251)) (node (node (lf 130304812916909) (lf 9298239976024551850036) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449747535) (lf 846754801445732366) (lf 7449747535) (lf 7449747535)) (node (lf 8523849851) (lf 1071965570348056646) (lf 8523849851) (lf 8523849851)) (lf 878307491057238046))) (node (node (node (lf 13490266247) (lf 1116994971498381370) (lf 13490266247) (lf 13490266247)) (node (lf 1515699) (lf 81367283351572) (lf 1515699) (lf 1515699)) (node (lf 8634112179769926238370) (lf 738675004102967322) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522841)) (node (node (lf 1261038683667218452) (lf 1144040762276560998) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139101174472885) (lf 135801497845808) (lf 139101174472885) (lf 139101174472885)) (node (lf 132507057873125) (lf 882795695508586532) (lf 132507057873125) (lf 132507057873125)) (lf 3244363)) (node (node (lf 10773348927598900822020) (lf 1035923583350390830) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 666610816484802574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023669) (lf 96765613834288) (lf 2023669) (lf 2023669)) (lf 107214061027352)) (node (node (lf 131404458762415) (lf 8855464086054305038408) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 8781541969884674048014) (lf 14698586323) (lf 14698586323)) (node (lf 70926889607277) (lf 130850474541150) (lf 70926889607277) (lf 70926889607277)) (lf 900827139132686376)))) (node (node (node (node (lf 548883) (lf 131954482970736) (lf 548883) (lf 548883)) (node (lf 106114751783085) (lf 9372081028500401651824) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 693635712649740308) (lf 1761367) (lf 1761367)) (lf 140204511772910)) (node (node (lf 663567) (lf 1144021520621748288) (lf 663567) (lf 663567)) (node (lf 8120639513) (lf 98416626106394) (lf 8120639513) (lf 8120639513)) (node (lf 1892455) (lf 8781496940485470027802) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 1286173) (lf 1135039055815114776) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 107764152664132) (lf 4228341791) (lf 4228341791)) (node (lf 69826438291503) (lf 1062946276330831914) (lf 69826438291503) (lf 69826438291503)) (lf 3342685)) (node (node (lf 6912598055) (lf 1135017068803883080) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 738668409583337486) (lf 13490512069) (lf 13490512069)) (node (lf 8389566517) (lf 103362683600956) (lf 8389566517) (lf 8389566517)) (lf 878288799225069596))) (node (node (node (lf 1597587) (lf 1116999921649516590) (lf 1597587) (lf 1597587)) (node (lf 483379) (lf 1112479277443743758) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 6936768486617095995412) (lf 16711852233) (lf 16711852233)) (lf 3227907)) (node (node (lf 29138736029715) (lf 1080980471888609364) (lf 29138736029715) (lf 29138736029715)) (node (lf 855787295844221082) (lf 98417297293348) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8121016393) (lf 1071941381092261914) (lf 8121016393) (lf 8121016393)) (lf 3440955)) (node (node (lf 103364630364308) (lf 8855337961075482624028) (lf 103364630364308) (lf 103364630364308)) (node (lf 70922862567473) (lf 16576643152) (lf 70922862567473) (lf 70922862567473)) (node (lf 1974385) (lf 8590589994) (lf 1974385) (lf 1974385)) (lf 3260783)) (node (node (lf 101716705222821) (lf 9150611976940543574062) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925327) (lf 6936768483318561112078) (lf 1925327) (lf 1925327)) (node (lf 991351) (lf 107760730112068) (lf 991351) (lf 991351)) (lf 1080971123422527516))) (node (node (node (lf 1105927) (lf 1116999922052169780) (lf 1105927) (lf 1105927)) (node (lf 103915996881045) (lf 78071500005390) (lf 103915996881045) (lf 103915996881045)) (node (lf 1567320846287716380) (lf 8781532965983954173972) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3211535)) (node (node (lf 1237015) (lf 1080989264223535204) (lf 1237015) (lf 1237015)) (node (lf 11658630518499585720348) (lf 6308651050) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7449960491) (lf 792723700679311396) (lf 7449960491) (lf 7449960491)) (lf 3227973)) (node (node (lf 1581213) (lf 8412616109902717845544) (lf 1581213) (lf 1581213)) (node (lf 1614019) (lf 1112519965682810988) (lf 1614019) (lf 1614019)) (node (lf 8657969201) (lf 8781532981377116962864) (lf 8657969201) (lf 8657969201)) (lf 3219847)) (node (node (lf 129754989985965) (lf 9298239979323086733370) (lf 129754989985965) (lf 129754989985965)) (node (lf 5302181903) (lf 846754803861651470) (lf 5302181903) (lf 5302181903)) (node (lf 8523833403) (lf 129749620588624) (lf 8523833403) (lf 8523833403)) (lf 1026907585788018718))) (node (node (node (lf 109962438164612) (lf 1144021520219095098) (lf 109962438164612) (lf 109962438164612)) (node (lf 2023609) (lf 882803943187972116) (lf 2023609) (lf 2023609)) (node (lf 7315693605) (lf 738675007458410522) (lf 7315693605) (lf 7315693605)) (lf 3277083)) (node (node (lf 1269787) (lf 1135039060579942512) (lf 1269787) (lf 1269787)) (node (lf 103915996946589) (lf 135801497960496) (lf 103915996946589) (lf 103915996946589)) (node (lf 132507057823949) (lf 90166262366244) (lf 132507057823949) (lf 132507057823949)) (lf 3178833)) (node (node (lf 125905424130211) (lf 864790096044884020) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 6051225688587089690638) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007219) (lf 1062946276331208752) (lf 2007219) (lf 2007219)) (lf 105562444922904)) (node (node (lf 855780697969049742) (lf 9150666034429723279432) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698569875) (lf 1062927584633421838) (lf 14698569875) (lf 14698569875)) (lf 68726792364093) (lf 1080971124227833896)))) (node (node (node (node (lf 1138821) (lf 138551552737404) (lf 1138821) (lf 1138821)) (node (lf 132504104607919) (lf 135800692301860) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104419007622332438) (lf 7231862348601457147924) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70927023841401)) (node (node (lf 1204243) (lf 1026930679290298440) (lf 1204243) (lf 1204243)) (node (lf 12953526441) (lf 1112519960179884058) (lf 12953526441) (lf 12953526441)) (node (lf 1108016365720846534) (lf 882790195534528538) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178801)) (node (node (lf 4093878299) (lf 837764099160358940) (lf 4093878299) (lf 4093878299)) (node (lf 12953575611) (lf 107764152778820) (lf 12953575611) (lf 12953575611)) (node (lf 110621361578709332299202606) (lf 103362683437098) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3318163)) (node (node (lf 15503532199) (lf 1144040760733057126) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 8781388847497343172622) (lf 876623) (lf 876623)) (node (lf 16980582645) (lf 103362683715644) (lf 16980582645) (lf 16980582645)) (lf 878297595318222876))) (node (node (node (lf 172037) (lf 837768496066019380) (lf 172037) (lf 172037)) (node (lf 1532083) (lf 792711603165724686) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 792714904452071444) (lf 6376104027) (lf 6376104027)) (lf 3326211)) (node (node (lf 46731190542357) (lf 1144030862913814612) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078618) (lf 1071955128611618852) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7584129097) (lf 846766893926006820) (lf 7584129097) (lf 7584129097)) (lf 3277117)) (node (node (lf 10551816850382935736334) (lf 9150666010240467468316) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806492703664705601584) (lf 129749620490291) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 62129856946225) (lf 7305757426680649449520) (lf 62129856946225) (lf 62129856946225)) (lf 3457393)) (node (node (lf 828759099802173604) (lf 9372026949020989390894) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925339) (lf 792711605917188110) (lf 1925339) (lf 1925339)) (node (lf 2040055) (lf 1062957271447486532) (lf 2040055) (lf 2040055)) (lf 1144000076588236828))) (node (node (node (lf 4764917767) (lf 1144021519816441908) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424759956) (lf 1062927584633184270) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12913288357382577635406) (lf 81370035126292) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3490067)) (node (node (lf 5838725143) (lf 1135032459752079460) (lf 5838725143) (lf 5838725143)) (node (lf 106115557187757) (lf 846775148047990832) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906726115) (lf 846766896073637924) (lf 15906726115) (lf 15906726115)) (lf 3162439)) (node (node (lf 15235063971) (lf 8855464068462118993960) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 6051198666989325418510) (lf 1613893) (lf 1613893)) (node (lf 16175186156) (lf 891809489551409200) (lf 16175186156) (lf 16175186156)) (lf 3359103)) (node (node (lf 26941189349391) (lf 8855473088855513284672) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040714439) (lf 882783598598979598) (lf 16040714439) (lf 16040714439)) (node (lf 16980598971) (lf 130849266450512) (lf 16980598971) (lf 16980598971)) (lf 1116979578335592478))) (node (node (node (lf 1171595) (lf 963877535526600768) (lf 1171595) (lf 1171595)) (node (lf 1564823) (lf 135799618797588) (lf 1564823) (lf 1564823)) (node (lf 107598678076771388835266596) (lf 6936768489915630878746) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359007)) (node (node (lf 10404224882845128286226) (lf 1135043458626453624) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 7084401006900703232156) (lf 98418102894640) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139104127590605) (lf 90166262464548) (lf 139104127590605) (lf 139104127590605)) (lf 3293521)) (node (node (lf 125905692598437) (lf 1080966176693944378) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093634) (lf 7231817309306648477710) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2023603) (lf 1071953476928258096) (lf 2023603) (lf 2023603)) (lf 125353654517784)) (node (node (lf 8781505959783715618958) (lf 9372026969911710318676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995624981) (lf 1071934784022478862) (lf 51132995624981) (lf 51132995624981)) (lf 139104664527037) (lf 107214062059566)))) (node (node (node (node (lf 1138823) (lf 837765197531136046) (lf 1138823) (lf 1138823)) (node (lf 132504104607913) (lf 16576659507) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108003719927611542) (lf 738671709057744916) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70927023808577)) (node (node (lf 82814444134824463330082835) (lf 1117002671837872200) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1531963) (lf 792723697793630244) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 891797393983979546) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506485)) (node (node (lf 6241361941) (lf 7084360458003596869660) (lf 6241361941) (lf 6241361941)) (node (lf 12819325103) (lf 1071964475467087940) (lf 12819325103) (lf 12819325103)) (node (lf 140203907735727) (lf 1071964470836232234) (lf 140203907735727) (lf 140203907735727)) (lf 3178861)) (node (node (lf 15503515783) (lf 1135043457082949752) (lf 15503515783) (lf 15503515783)) (node (lf 1486246157188972610) (lf 882783596853936142) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16980549861) (lf 891820484667686980) (lf 16980549861) (lf 16980549861)) (lf 878307490923020316))) (node (node (node (lf 4630683653) (lf 900827139937992756) (lf 4630683653) (lf 4630683653)) (node (lf 33538661720085) (lf 846775145766289422) (lf 33538661720085) (lf 33538661720085)) (node (lf 8255135771) (lf 792714906867990548) (lf 8255135771) (lf 8255135771)) (lf 3383707)) (node (node (lf 83418980840616371454885892) (lf 1035945575126450262) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311931) (lf 103358119960618) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778593321) (lf 90166262054948) (lf 6778593321) (lf 6778593321)) (lf 3408193)) (node (node (lf 10671579279) (lf 9372080982320913285148) (lf 10671579279) (lf 10671579279)) (node (lf 106115557171377) (lf 130853897093200) (lf 106115557171377) (lf 106115557171377)) (node (lf 70926084202577) (lf 8707709976285125509168) (lf 70926084202577) (lf 70926084202577)) (lf 3424627)) (node (node (lf 1342130966965346338) (lf 8855337974269622157364) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15906480325) (lf 792711608333107214) (lf 15906480325) (lf 15906480325)) (node (lf 2039929) (lf 108857960038470) (lf 2039929) (lf 2039929)) (lf 878297595452440606))) (node (node (node (lf 1630343) (lf 1026922978950807610) (lf 1630343) (lf 1630343)) (node (lf 466967) (lf 1071934784022142990) (lf 466967) (lf 466967)) (node (lf 15504023779) (lf 81372451045396) (lf 15504023779) (lf 15504023779)) (lf 3408153)) (node (node (lf 14429708439) (lf 1080990367493259366) (lf 14429708439) (lf 14429708439)) (node (lf 103916399599773) (lf 891809487940640816) (lf 103916399599773) (lf 103916399599773)) (node (lf 1639371844329750628) (lf 882795693092667428) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342663)) (node (node (lf 55528894308389) (lf 9150666016837537234984) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940559313576148996) (lf 7231790287708884205582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175186096) (lf 96763197915184) (lf 16175186096) (lf 16175186096)) (lf 125353654517827)) (node (node (lf 91277957943850287122137102) (lf 9298276011418640646208) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271052884099144) (lf 891790796914212878) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16846250171) (lf 130850474541136) (lf 16846250171) (lf 16846250171)) (lf 1144001176099864606))) (node (node (node (lf 3154370575) (lf 1035935129564659776) (lf 3154370575) (lf 3154370575)) (node (lf 1515577) (lf 1112479278249050138) (lf 1515577) (lf 1515577)) (node (lf 134706081079461) (lf 792718202986954778) (lf 134706081079461) (lf 134706081079461)) (lf 3309861)) (node (node (lf 10404369013426501148690) (lf 900805692213133336) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9298010295745849426076) (lf 135802303152188) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9298240007368016167116) (lf 90168544182308) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539285)) (node (node (lf 8412526040113757855906) (lf 1080969475228827712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489704943750) (lf 8707556835206096961550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859795) (lf 8781532987974186729532) (lf 1859795) (lf 1859795)) (lf 131950724382744)) (node (node (lf 4362477615) (lf 9150621013826612281444) (lf 4362477615) (lf 4362477615)) (node (lf 12544308438262509879316) (lf 8781713106670514438158) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139105000063164) (lf 105564660129856))))) (node (node (node (node (node (lf 155655) (lf 125357413204068) (lf 155655) (lf 155655)) (node (lf 7583834161) (lf 9372026979807314968678) (lf 7583834161) (lf 7583834161)) (node (lf 14295802005) (lf 7231817312605183361044) (lf 14295802005) (lf 14295802005)) (lf 115457138711704186634747966)) (node (node (lf 927837191354310794) (lf 1135012668542779456) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4362543145) (lf 882803943590625306) (lf 4362543145) (lf 4362543145)) (node (lf 1099004218327990436) (lf 846761397710192666) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195179)) (node (node (lf 8043618172539944263818) (lf 1080973869248479256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592287) (lf 135802303545404) (lf 4362592287) (lf 4362592287)) (node (lf 9298240007367613317292) (lf 891809487940616234) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3195229)) (node (node (lf 1368103) (lf 1035937877001551944) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 6936714440123032567822) (lf 5436416069) (lf 5436416069)) (node (lf 8121131093) (lf 103360401899580) (lf 8121131093) (lf 8121131093)) (lf 138551552344088))) (node (node (node (lf 1335435) (lf 1026927929101942830) (lf 1335435) (lf 1335435)) (node (lf 1080969475564863656) (lf 806229005224329230) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711868617) (lf 882786895388819476) (lf 16711868617) (lf 16711868617)) (lf 70926621089857)) (node (node (lf 14161207443) (lf 1026937276360065108) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 98417297195044) (lf 105016045559963) (lf 105016045559963)) (node (lf 8121098343) (lf 84670985928730) (lf 8121098343) (lf 8121098343)) (lf 3506487)) (node (node (lf 12684861595) (lf 9297996768450533867548) (lf 12684861595) (lf 12684861595)) (node (lf 17114325151) (lf 135802974240838) (lf 17114325151) (lf 17114325151)) (node (lf 9372026984762365821102) (lf 6308888618) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3342701)) (node (node (lf 97318121824421) (lf 8486403089496225153070) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679499) (lf 1062927584633110542) (lf 1679499) (lf 1679499)) (node (lf 16443416757) (lf 107758448410692) (lf 16443416757) (lf 16443416757)) (lf 1026927927893983260))) (node (node (node (lf 11074183301) (lf 1080962875944468532) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447589) (lf 78070694699022) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718556701) (lf 882786896194338836) (lf 68725718556701) (lf 68725718556701)) (lf 3293453)) (node (node (lf 954862087049461892) (lf 1135024766928781398) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723839311925) (lf 12013142058) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605658472488) (lf 7305703376888051138596) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3547567)) (node (node (lf 12953313437) (lf 7084333443002902364200) (lf 12953313437) (lf 12953313437)) (node (lf 1597507) (lf 130849266434099) (lf 1597507) (lf 1597507)) (node (lf 70926084186193) (lf 882802290162434096) (lf 70926084186193) (lf 70926084186193)) (lf 3506553)) (node (node (lf 130304812884133) (lf 9372026952319524274228) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465167) (lf 846754801579950094) (lf 5436465167) (lf 5436465167)) (node (lf 8389615723) (lf 1071965570348073030) (lf 8389615723) (lf 8389615723)) (lf 954870333990141982))) (node (node (node (lf 13490266245) (lf 1116999922454822970) (lf 13490266245) (lf 13490266245)) (node (lf 1564857) (lf 792714901700608020) (lf 1564857) (lf 1564857)) (node (lf 1876069) (lf 6493992588950267789338) (lf 1876069) (lf 1876069)) (lf 3162395)) (node (node (lf 1261038683667218452) (lf 1117024658312331376) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115557073053) (lf 96763197677616) (lf 106115557073053) (lf 106115557073053)) (node (lf 139104127639781) (lf 891802891542118436) (lf 139104127639781) (lf 139104127639781)) (lf 3260747)) (node (node (lf 10773348927599102173188) (lf 1080959579624177710) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8412670170696942895236) (lf 8707529813608332689422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056437) (lf 96763332231216) (lf 2056437) (lf 2056437)) (lf 98965375057944)) (node (node (lf 131403519221903) (lf 9150611991234194735176) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 891790800135438350) (lf 14295916691) (lf 14295916691)) (lf 70926889492573) (lf 1026913083346157608)))) (node (node (node (node (lf 548899) (lf 136350985707640) (lf 548899) (lf 548899)) (node (lf 132503030849709) (lf 9372081032898448162936) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 8781343814799604269076) (lf 52232641470535) (lf 52232641470535)) (lf 1148555360443678910)) (node (node (lf 5436219407) (lf 954873085252239432) (lf 5436219407) (lf 5436219407)) (node (lf 12953526453) (lf 135800021450778) (lf 12953526453) (lf 12953526453)) (node (lf 6913024071) (lf 846761400931418138) (lf 6913024071) (lf 6913024071)) (lf 3326251)) (node (node (lf 1946378261) (lf 1144046255204073496) (lf 1946378261) (lf 1946378261)) (node (lf 8523341883) (lf 135802840023108) (lf 8523341883) (lf 8523341883)) (node (lf 110621361578709332567834702) (lf 96765613572138) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3162463)) (node (node (lf 11342766243) (lf 1080989266438127716) (lf 11342766243) (lf 11342766243)) (node (lf 1646791) (lf 738668410388643854) (lf 1646791) (lf 1646791)) (node (lf 7852564565) (lf 1062952873400959036) (lf 7852564565) (lf 7852564565)) (lf 878294296783290396))) (node (node (node (lf 1597603) (lf 1135002772938129454) (lf 1597603) (lf 1597603)) (node (lf 417827) (lf 78068748468238) (lf 417827) (lf 417827)) (node (lf 2040009) (lf 7231916391796985692180) (lf 2040009) (lf 2040009)) (lf 3260675)) (node (node (lf 46730922074131) (lf 1117009265149542484) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126004373065261234) (lf 135800692637732) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8121016361) (lf 1062934183045595162) (lf 8121016361) (lf 8121016361)) (lf 3506491)) (node (node (lf 1302559) (lf 8855392004271011168284) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779568176) (lf 6308888627) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7584211053) (lf 130849266434090) (lf 7584211053) (lf 7584211053)) (lf 3285391)) (node (node (lf 11879653541) (lf 8855473078959908634670) (lf 11879653541) (lf 11879653541)) (node (lf 1695883) (lf 7231916388498450808846) (lf 1695883) (lf 1695883)) (node (lf 1040503) (lf 107758448508996) (lf 1040503) (lf 1040503)) (lf 1116978478823964700))) (node (node (node (lf 1543626759) (lf 1135006071473012788) (lf 1543626759) (lf 1543626759)) (node (lf 134702859460773) (lf 98415820898318) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492372788973043740) (lf 891794095449096212) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3293455)) (node (node (lf 2080579607) (lf 1080989267981631588) (lf 2080579607) (lf 2080579607)) (node (lf 11658900736126696767516) (lf 130853897093162) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7181459499) (lf 8707655926492527198244) (lf 7181459499) (lf 7181459499)) (lf 3260741)) (node (node (lf 12886196380) (lf 8486403086197690269736) (lf 12886196380) (lf 12886196380)) (node (lf 1630403) (lf 130853897240686) (lf 1630403) (lf 1630403)) (node (lf 7583965233) (lf 882802292578353200) (lf 7583965233) (lf 7583965233)) (lf 3375485)) (node (node (lf 129754989961380) (lf 9372026955618059157562) (lf 129754989961380) (lf 129754989961380)) (node (lf 7449862223) (lf 7305793436785970806798) (lf 7449862223) (lf 7449862223)) (node (lf 17114833147) (lf 130849266434128) (lf 17114833147) (lf 17114833147)) (lf 1026927928028200990))) (node (node (node (lf 109962438164612) (lf 900825487919087680) (lf 109962438164612) (lf 109962438164612)) (node (lf 1564851) (lf 81369229582356) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 738675009874329626) (lf 7852564549) (lf 7852564549)) (lf 3293467)) (node (node (lf 32437673631771) (lf 1144046256076603504) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100905971885) (lf 1062947930162167856) (lf 139100905971885) (lf 139100905971885)) (node (lf 132507057823917) (lf 1062939679261327396) (lf 132507057823917) (lf 132507057823917)) (lf 3211601)) (node (node (lf 125906229436579) (lf 1080962878159061044) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848834) (lf 693632410759413774) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2056439) (lf 1071953475720167472) (lf 2056439) (lf 2056439)) (lf 107215269134360)) (node (node (lf 1071961176731410598) (lf 9298239987019668127816) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8043744303020015894674) (lf 1071934784022380558) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 114852675792889672658419772) (lf 1116999921246863400)))) (node (node (node (node (lf 1204357) (lf 139649520590974) (lf 1204357) (lf 1204357)) (node (lf 106114751766697) (lf 16576307242) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430134471) (lf 7305649324896429572116) (lf 14430134471) (lf 14430134471)) (lf 70927023841393)) (node (node (lf 1812111379) (lf 1035937878545055816) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 84670986248218) (lf 16711688377) (lf 16711688377)) (node (lf 1108016365720846502) (lf 882790195668746266) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375413)) (node (node (lf 6241361947) (lf 864785696924631068) (lf 6241361947) (lf 6241361947)) (node (lf 12953575599) (lf 1062957276212330564) (lf 12953575599) (lf 12953575599)) (node (lf 110621361574202983892762670) (lf 891820483057057834) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3514795)) (node (node (lf 15503515811) (lf 1117024660526923888) (lf 15503515811) (lf 15503515811)) (node (lf 745539) (lf 738668412804562958) (lf 745539) (lf 745539)) (node (lf 16712114405) (lf 1071960073998024764) (lf 16712114405) (lf 16712114405)) (lf 878300893853155356))) (node (node (node (lf 303109) (lf 878304193998700596) (lf 303109) (lf 303109)) (node (lf 1466531) (lf 806241099852414990) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 792714904586289172) (lf 6241869851) (lf 6241869851)) (lf 3416479)) (node (node (lf 46732801155093) (lf 1144030866671910996) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 135800692932644) (lf 1548349) (lf 1548349)) (node (lf 7584129065) (lf 882795691481841700) (lf 7584129065) (lf 7584129065)) (lf 3309885)) (node (node (lf 10551960982613777399830) (lf 9298239962830412316700) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705568816) (lf 129754385449040) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8657969263) (lf 846773492338098224) (lf 8657969263) (lf 8657969263)) (lf 3482023)) (node (node (lf 1342104577880973346) (lf 8855274923874838855732) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1794187) (lf 792711606051405838) (lf 1794187) (lf 1794187)) (node (lf 2089207) (lf 1071964470836445252) (lf 2089207) (lf 2089207)) (lf 1144021518205829148))) (node (node (node (lf 1171591) (lf 864793392365174842) (lf 1171591) (lf 1171591)) (node (lf 9002839869819446395028) (lf 1062947927880466446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12913148743045081579550) (lf 81370169344020) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227925)) (node (node (lf 10671546515) (lf 1135032463510175844) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472891) (lf 1112492473865175088) (lf 139101174472891) (lf 139101174472891)) (node (lf 16846266603) (lf 846766898489557028) (lf 16846266603) (lf 16846266603)) (lf 3211591)) (node (node (lf 1017911383462019235) (lf 9150611973642008690728) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55531042054213) (lf 666610812995141646) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507124990128) (lf 8707755012281399296048) (lf 132507124990128) (lf 132507124990128)) (lf 3383707)) (node (node (lf 61026184060971) (lf 9150666030031676768320) (lf 61026184060971) (lf 61026184060971)) (node (lf 13893165199) (lf 8707745986390446866446) (lf 13893165199) (lf 13893165199)) (node (lf 17114816747) (lf 8590704720) (lf 17114816747) (lf 17114816747)) (lf 1116999920575774750))) (node (node (node (lf 1269899) (lf 1026926277485690944) (lf 1269899) (lf 1269899)) (node (lf 2023615) (lf 81370034888724) (lf 2023615) (lf 2023615)) (node (lf 130307497681093) (lf 7231916395095520575514) (lf 130307497681093) (lf 130307497681093)) (lf 3490079)) (node (node (lf 10404368998033204142098) (lf 1144050654123114616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9298023808194401697964) (lf 135801498239024) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139104127590573) (lf 1062939679261425700) (lf 139104127590573) (lf 139104127590573)) (lf 3342675)) (node (node (lf 125906229469349) (lf 1135009372222488634) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 7305604285601620901902) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056419) (lf 7305793462074738245692) (lf 2056419) (lf 2056419)) (lf 125357412614168)) (node (node (lf 1071961176664227982) (lf 8855473100950141190230) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 78073916260366) (lf 64327672045637) (lf 64327672045637)) (lf 139105000128748) (lf 107214464712756)))) (node (node (node (node (lf 1204359) (lf 878304193596047406) (lf 1204359) (lf 1204359)) (node (lf 864788446912544936) (lf 135805524607027) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1761493) (lf 8707601874500905631764) (lf 1761493) (lf 1761493)) (lf 70927023743041)) (node (node (lf 10134659219) (lf 1135017070347386952) (lf 10134659219) (lf 10134659219)) (node (lf 33539064422427) (lf 882803944261713956) (lf 33539064422427) (lf 33539064422427)) (node (lf 7584145509) (lf 84668570009626) (lf 7584145509) (lf 7584145509)) (lf 3522869)) (node (node (lf 51131384569877) (lf 7379508363183486566428) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325087) (lf 1071964471440556100) (lf 12819325087) (lf 12819325087)) (node (lf 140203773452463) (lf 107760730013738) (lf 140203773452463) (lf 140203773452463)) (lf 3195245)) (node (node (lf 1384489) (lf 1144050656337707128) (lf 1384489) (lf 1384489)) (node (lf 1695949) (lf 891790796242894862) (lf 1695949) (lf 1695949)) (node (lf 16980549845) (lf 8707755023276515573828) (lf 16980549845) (lf 16980549845)) (lf 954848892238331932))) (node (node (node (lf 4630814725) (lf 954870335466537012) (lf 4630814725) (lf 4630814725)) (node (lf 64325524299813) (lf 1112492471583473678) (lf 64325524299813) (lf 64325524299813)) (node (lf 14698569883) (lf 846758099175309332) (lf 14698569883) (lf 14698569883)) (lf 3178765)) (node (node (lf 99516339626131) (lf 1080981571400237142) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064504349) (lf 107764152565802) (lf 33539064504349) (lf 33539064504349)) (node (lf 8121098313) (lf 1071946878649974820) (lf 8121098313) (lf 8121098313)) (lf 3440961)) (node (node (lf 12819095707) (lf 1080958479173025822) (lf 12819095707) (lf 12819095707)) (node (lf 12953559225) (lf 135805658841168) (lf 12953559225) (lf 12953559225)) (node (lf 70926084202545) (lf 8781496952580097933360) (lf 70926084202545) (lf 70926084202545)) (lf 3506547)) (node (node (lf 10994736881380318601250) (lf 9150485879449511854132) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1695823) (lf 7231970431693979353102) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259515448) (lf 1062958370958999622) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878300893987373086))) (node (node (node (lf 10134610055) (lf 1035935129162006586) (lf 10134610055) (lf 10134610055)) (node (lf 516147) (lf 1112519959374577678) (lf 516147) (lf 516147)) (node (lf 15369789603) (lf 1071938082557378580) (lf 15369789603) (lf 15369789603)) (lf 3424537)) (node (node (lf 14429642887) (lf 1117019160754192486) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021037) (lf 1112497971423395888) (lf 139100906021037) (lf 139100906021037)) (node (lf 1639378441600868458) (lf 882795693226885156) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3457353)) (node (node (lf 10773132748219717271556) (lf 9372026945722454507560) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11953940565910645915652) (lf 7305577264003856629774) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175169712) (lf 96763332132912) (lf 16175169712) (lf 16175169712)) (lf 107212852920344)) (node (node (lf 97318524477583) (lf 9372062987713613070400) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 891790797719519246) (lf 5839167571) (lf 5839167571)) (node (lf 16846119099) (lf 130849266450524) (lf 16846119099) (lf 16846119099)) (lf 1144021518340046878))) (node (node (node (lf 9961593105864873598982) (lf 1080969473014235200) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362543157) (lf 84665818234906) (lf 4362543157) (lf 4362543157)) (node (lf 130307497435301) (lf 792718203121172506) (lf 130307497435301) (lf 130307497435301)) (lf 3326245)) (node (node (lf 102815008792731) (lf 1080949679992307736) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808193998979228) (lf 103360267518003) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9298240007368016167084) (lf 8781713118765142343716) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359063)) (node (node (lf 8412490009117514285188) (lf 1116998272247857216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8781343811501069385742) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 882808889648119868) (lf 1859763) (lf 1859763)) (lf 131954482479128)) (node (node (lf 62126769446959) (lf 9150666049822886068324) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308434414017740820) (lf 1062927585975828494) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 139104597409980) (lf 107215270019136))))))
set_option maxRecDepth 524288 in
private def p24145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9e40c88195068a14ac2f9871a8efb312408b8c06882f0ee40148027046616843e185f68807173c73d8e7884d71ff430e880e84a7065424c41ff9c620ee41d381ff0f6a21fc129842b0b3e10a4473861d11de173c2fd85f704d60bcc28085cf0b6e1844742826f04e6105a135c77d1bf61f4434f88610b3e173c2fd85f70b6e0ee41d387ab01de09ac308884b04ce02cc4238e7505de1f52135c59f0b9e17dc2fd85b707720e9c01280150806030411982ef0b02140422e8e8484a707fc45587b510fe01dc1358253025a052415b82f10fa21df44238289019e164c05b8e9284a709ac71883b9074e009400a812b018e17f411982910b42094c0b887d582ee1402135c1ff0f5601dc3ee826b10c238b416f880a84d707fc45587d50f6a21fc42580ef0fa209ac6fd88ef0c3a20e4473484b80ee01d4605808d16a51f76012801501851f5605a877c8f6b01dc0128015029a1eac3d788ab0f6a38b4430814b0efa030c3e880b51cee03bc42382bf18091ed6174880a83ff07fc3d7c4291d1d1c0e18b8e4483ff07fc38187678b6e173c38d47039c6207fc0a68025002a3a2438180c31ced1c0e0128015029a03243b383b9075e01d40a587af115e38e43ea83390e06391429347af8296009400a814d01920ee41d7861b116a214c3ee854b0a9a1c0c61982110a4d1d9e3d7861b0f691c0e03b876710961c0c605853d181d1c0e09987029097317c29e8c568ecf02d405c87668e0701d408b8b6283ff07fc7188e891106186c44587030b3a12cc43b47038b9e16dc38182670c211c0e74488830e0612fc4374703885200a401283b708460fbc2e785b707720e9c30888df1d0907fe71883b70052009431388f70b6e173c34f8e8710ca0c0c44d8429084622bc3c088c107de0a2406885b307be18447428273064a20ac71d81ff0ad2168424c884b06d60ae438184149c7716dc2e783b9074e1844742826711bf09bc139858108ba173c2fd8e3b0bed226e2db8e870b9e0ee41d388df032a1844133826f113617ec2fb84171c7714040e38e3b0369105e1d78029003a11747278581082e0dda44dc89b0b3a12d446848df913612a446f4e858b9e16dc1dc83af1d093a560598e938c6e090a47bc61f0c4e38c474488f69c8b064410881ec907316d472247798ef212843ba47c38b0213ac232476d831a08b42d6883910421db43e1828500fa0c2c06786929d23009400a80c09d1f007400a806a9d1b0c9428e819103ed3a2e2bc85fa9d1316d4743c2991c893a163088e791d070c942924e81852a0c6c10e83449cff0d1413981b48b8716d414c85c29cfb16d42e14e7b8aa617da73ac5a104ad214e42980b911691a7e1908e748c7718ec34f42438456090a73cc5b70b9e183273bc23305ca0a3c2d0825491d716e47274887910e188c310887e910f23ac31388869c8f391c0724e7580ee39ce11a85db05691f2606880cf0f91231627985fc8fb308d416a82ac8d43034406788c50d421f62738c6bf0e8a1d0a735c075042a39aa737c59d0bf539b607487478c721d1a12cc23304b139ae28e81f09cbf01dc11a8e5e9cd308cc14782549ccf13cc0e64e6589de0602350c3270d4138e63d7884b00ee399416582bf1c7139963d7884b00ee009400a8781018202cc620cc05022e3102731c5a10bf51c0e381832f0d8b18ec3624e61865e391c074465f8e8a197a72fc31505591a8603b807501ba051231ec2630d4218f472ec65b01d1396e2da85971c9e09a42e14e598b6a166c14985c29caf02dc0734e558ea6197239cc63d0e72158a729c6ff0cb5394634c865c9c9f117424c4e0384c6380c19746998ea61a62135c26b04ce01dc03a81449c9b176c3084e4b8c7a1a8413146818e8a1a0231bc6990c6e19740724e49865e391e32f87450d7d39162ca85c28e6b1cdc39a4e438af609ea720c5cf0b0138fe2d282569c7b10bc0374e3b8b9e17dc0e285fa98a7038413d466386da314a31cc6390cc538e64798e2d10c938de11a85b70bb6160271ac23304a5095e11982569c67352c2f38d46854708b41514e31803a00540344e2f8996137a37fc7570dfd07ce2e7860e83e307c413981f28cb31b3c2ffc72f0cb1094611982508bfb17fc2b385fc9c5b08d42ea82b29c5708d41564e039c061aea245c5b9032e118424b4485890a15a42454dfd873a01e46fe86e09413275c5048619141538a62d184808e370c6c30844c58da21314319c6330e35389e3908e258e821b32711c27306891a4e0ee82630d261d143524379869e0de2710c1950935387e03a80849c3b066c22e84969c37151470c46858e961a1270cc46b09b9385e2268e158c8a384e39787089c230d24239803f06b91a36319868c9c1f134c1dd4e0d807e0d241ae81651c171b4433ec7150cf91a1e3a686868c9b19343434e09899a075c0dc473b807e0684380c47102c5104e20985630e021d4c39d46d58e961b52703c53509b9381613186971c071d5c3504e01835e01b26ffc6851bfb1d2c31f4dfb864e37e62e78dec8c971d2c3254df78e96199a326c74d0c9937d639287150c8d37ce321867b8e8219ea6f8c46d09b937be1ef84129bdb16dc3084deb8b72065413d42b18642176c158417982da05e4018451f8b6e147c6f4c19b093925764ae8a05096e256a4aec49f094a25726f3c195092d05ce0b481730061) (q (ReplayFast.packedGroup 6 0x1444743c7310db53a1632387c909be179c6c64e7b8086388273ac1af044d38860d780689c3b02840824def80d223de19d88f690cb079c70f486190562f0a427c12f027e361c643875b88721a6a3abc1b91a251d4e47b80688ea30f541bb474d87b220aa3a5c1e707b2021a0adc15b0c551d160fc8061032206a46c581d10ab2259c0eb8d128e830284061473f8a82363239ec1ab036609ea39bc3d700c6020a394c08b1a6d1c5e097869b0872361a262c34909891c5602b806a8d3700d434d435b86920d6a1afc34906bd0d661a4835886bb0d241ae470f8b6637ba2dfc5ad0b7d10562d984148c1316bc30446078b5e181a1b7c34b06dd0dce1a58372848308ac1204245845609121b8c34b06e11b8e11a884e8d8f21941e088608ccb1b1c33246b98e8a1b8a32ac7450ca918d635c86348d1f1ae4347467f8d7219fa338c6b90ce1194635c86508d4f1d34353409d8e2e027237dc7170df519ce38b86728ca71c5c32946df8e6e1b7a37bc7530ea11aae3a986aa8d231d5c34846758eae19d2374c7150eb51ade38a86b68c5b1d0431646d98e821b62351c74b0d4518ae3a5862a8dcf1d2c39446e58e961c3a2b1c73f0ac51b8e39e856287c71bdc1f1439d8dce0e72370c6e507391a9e371839c8d4b1ba41ce46a38dc20e72131c6a704c5195635282628c5f1a8c131409d8caa0272008c62f002118d631a80108c6318c4008462d8c5a0042315c62b002137a602283648f730d343dc42538b72094a0f9c5b703e51c6e2db871a9bcf16e470e48218b723882083c077020d040e03b8102821301dc084410b80ee042a1bec34f06f90dd61a78374810301d4040408980ea0222306c5b70c190ad611a82b4856708d4159460f8b6e183a082c07702090d8e1a683628c2716dc30940a9847202a212ac23304a912662dc84988e5f16e46f4449d8b72127224ac5b909291cb62dc8de6892f16e424b449b8b72126a1bdc34f06f50dde1a7837688cb0d4c2324361869a0d821b4c34d06d10d9e1a6836686cb0d341b24157846e055a041c075010510762dd841c80c30f6403045758aea2082389c51308b21cb439787128d37043c04b869b00f1395602e8e4f808239361c7806a849709ec12580c09c8b06cc0d58e3b827e04ec13d4e39836601a26e3c8af180b06cc0d587f9180a053a6bdc1df04f51cc638a873098bf132c3ea4c0f8c06144a602c7f900ea0cec108827b00be020247bc3430d9923ce2658d128d9b016436648ef8676079411246cd80b609ea0c2c185018507a636687410c8601e20c2c01f00d105f61ae80739c4e1372038c071002601ca042c5ed089900660c2801902f9018603a806103d20212432c86507920f2c6ea46698e9a19a2473c02b018d19063a6864091bf35ec2f38d7e9183230408c811f16a523065b1811116f50ac611a82b08e131c2439786ce916b17b426f48af80ae22ae0208068855f08d4157489b8476031a445c1211b99221e010817e910700840bd46778e2e19da43fc44b10f71c1c377471f8e3e1d3437746a99c3211ac354486f9bea01e232bc7410cad199e333874b0d9121a602b8e1e810f01d4043486590c237041e78dbc90c30f141e18dc68df3395437c485781162f72429c02d0775213e2ea82ae90970d4c2c048478476059a417c6850e391ad639786b48c931ae432447078e9a1c1a415c07500ae020a410c2710afe125a262c4c506b919b6397866c903b101c06148178382087a409c7c90e15203e11c823700611ff66fa84de8e4b1c5439284de8ff305040a1827a8fab00d403c8df509b91f2638a87248f8716dc1908e4c8f7301141c88366855b01dc11a82ac8f5f0924060479f910e220c479862511cd1e662388e0c8dd71bac1ce431f8d961bba156c31f05591e4e18d83448f1701dc00a801d004a01d43c9814d029601ac034878b16e21e643d7842907222ed4061879f175e0fe43e147af802a009408787c301820b4c17187b901de1fe23ccc07500ee2dc472f8bad053e04543cc478b8f5605340a5878b00ee023463d81171ab91eae03a87028f2701d45cc808d1a111e2e3c5807d0f251e1614a8068854b08b407782a48f0308b415247558eae1d523bcc439026603da3b6c09701ed1b2e3a686ca8e871b5438e46a99c4e0d72350c075060b0c145de469b81ee105e6fb863e876f192435c86d2860b02346b2426b9c621a7c03a8e8d04d63a3c2178423060a219441587811182105c0fe828901a23982182c69f04d60a2c1db8869105e1e14350830503fa39821dbc623076d18463a2869a882f0af41824403816e090a1f7c7570d510c1615b82b9109e0c1440943b7851616b42c285bf0e861d1435f8333056e0af416388350ff20c160b881c884d70c0c182881c83ff3a3c71881ff0f5e1eac74483b70052009421183ef0faa0864135821303f23a242db85cf0d3e37ec73c8519080618442848553082e167418085fd056e1de43e488831042215c3b6887a8ef31de43c047c985121f2473047d58f5e00a401283b708460fbc0ff8e31004e00542ae855f09d613cc3ea85b70b9e1464308841704ce09cc3eec18303691f560ff8e310abe13cc3d787ab1d1209aa3e8c19103da099c0da426b84d6205a3e1c0750f6b2d640468c328f570ee41d78027002a053414a821d0fba39dc2ae855f09d613cc0c181b504e6) (ReplayFast.packedGroup 6 0x30a000c0011af21cfc03881af19a611c401c8c3f1b0a0f8c6c0c6d3109f1924752400180021cfc06583bd1bd211ec02280f1109e1ca4689c07100d606cc00f8e350181213e39f8c3f0e5201140788afb15fa01c403581b30d9a0cec427814e8e7f0e446bc80391b0a3604689837f01e22bec57e873f187e0104457819f1dea334c238835d0da21b4c33e864902ce01e411d8117018202846434ef580ae06c40d487f90102053c779c31706891cfe01c873f023a3bc61fc8eef86b61b3c709844a9ddb0f6403087f91055393e21c876c9b1712444c94d819a26015c1bf80f115f62bf46e38c3f006a036c66988651b1636147768d79069211c41c7835d1b021b241e58e4e9ddb03c457d8afd008a3bb2432c3d910c93bb602b8069036606ac3fc80810422053a689cbc31a261ca2775c3b706b93ba626a85809dcf03040618ebb8b4e38d2689c37f072235e401c8d1319a611c41ae86d30c9236140788ea500f230fc08b8c870142010421480c29a2736146bc8bc300022bec57e87531b16344c1c78d809a273aec6894779812e043c3bc4ee582f605fc23e8254849713340a9824a908f0fc41ab884701893b8e26686a69dbf0d341de83ba91df0f2c75e40cb877a23ba062c0cb002e031221fc43f0b010e4e09e83929dbb0c743714e4f8e7e1a8c2668d128edb043c3b6481d8092207222bc71108ad361e1eb8e1e9a6f0e0c70e40f19a2603c45e180571a6e1cdc097813d1b0e321c21c869b1c9e30fa69bcd1301e22f0c02b810d15f62bf46c08edd1af200e403c86470c7e192433e868d1bee1b5476f8d8b07b2018441588650ff204bc09e8d371b0e321c21c869b01ee30fc00588af03621cec6694edf8696015c26683cb0dd63b7c0e981b90012054c66980431d863a5e1e58e969dbf015c040813d1b0e10e46434edd9a2603c45e18ed780ae3afe022839100d53abe02b814302821c0639e806881e303c46c087010e5123be23f8de88e0304340008afb15fa23bc3a98cd3006e054c3258d7900f2191c321867d1c4a1c0457e8afb0002192c6bc875319a601c41bf8e1d88e20d72477c10d0002362c26683d303b6192c6bc803900f2191c34681b902a2054c75f8cd28c97011475740f1821a000457d8afd0696014c0458d371c3a35e401c80790c8e18fc321867d0d1a192c7128ed71b16154c3a98cd302a618ac6c2870111de3b7c11281d301e2321c038812506fe3b72770c3f906b53b7e57d8afd06861b34038806906fe010476ec35b07f230fa380c19f0e011d4e0e187529daf043401c80790c8e1a340458d37079a000426681db1dae06e466981511d7f070c0d78ebe81e3014c1e681b701e201fa70ec10d00023b6466980371b0a01e43228e13008a0ef470e873f08953b6e3158ed49daf13340ed8ed69db301140e1847f035e3ae276bc10d006e054c0dc86851dab18fc03c404b809611fc1b44ed38642176c3074ed1873e0eb42804ecf8106017c13d4ecd89a6154c2804ecb8cda0e7206dc04301b53b2626b84d51d8f100420285809d8b10dc07d47538086154c0d788ef0ea6089a761c37f00d53af623883831d793b0636a86c89d7f010c0bf846700d201c4026805d06fe360475ec35d09221b2436a83729d77014c26683d306920e0c24883730dae1cfc3534eb982fe3ade01080689b1301142038d889d6b167c2fd4eb3877a012c23f839106c93a6674c8eaa8e8b00f43a24eaf871a017403546318f9218c2755c097022603da326c07f0c9a06e274fc5e70a92138a26dc4db089d3a6633383e29d0b007c0354e2182a606e22d1c5a3090538761f88d8987220d8a479c05d0061218626581530c6a1baa3acc6eb0d1e18d40dc804d03a6020235cc6b903711d5e36680688e8b137471383e28d731a3c37546098c121ae43ac473f886a361a000cd890e7e00021c9c1251c39092e0ed81b8800336140008bc304960e4c1ca83bf0e8a04f46c38c870792045c6c080630eae01e401980391af20e340354757827a321c09786470c7e1a346fb80f70016387c0e987568e8b092c1df800110c1092e0008bc31b0a2bec57e8e21025e04f4643811711e618fc03c8033006e092c6698d3700ae01a43a281b10ff123ce6c281171b1223cc74c4e2180022f0c6c28d891056015c1ec83d70102361c6c58d8103a610d4264834b0d4a1cc42488510849700cc01b8cd301b7015c710400180020f446c340018e5236247428e9f1b0a3a9461f804115f62bf47578ea5187e01040978afb15fa01e40008005006e334c0d78069003e036c02d8eab190e04fc092824a9d5710dc07b866d11e60e7274fcd890c7e3aac61f8e9f0e513ac621b80f89d3f01046c28afb15fa3a7c757c10d022e321c09f813b01421cf40618ead885201c2755c63f1b123614394811d1d3f23cc74f4e859d0a1ca46c28ea5187e010457d8afd1d56043408b814f190e0cec1a180a10d9a030c214806a9d5701e401c80371af2334c754c1af1d4f0e440384ea5823a00d403c474180920da21fac1250e810f8e1fc835e81330fd4207809907c53a166c28d8911e63a12751c00b02c5092e023824a9d431cc42884e9f825e3a646438afb15fa04fc09d8d870e7a10d43518349069635e46c08e9d808a01741c6806c9d3337dc21b8e9901ed3a6e6fb843701f63a6600686a29d2f12441b94e8d86e6))) (q (ReplayFast.packedGroup 6 0x2354150858d0482090c2f880371d4a37cc78541898f4a07e413f83310d7a1bdc35d86910eaa1afc340861106563e34402807503123e140e282dd05e6217446a81dd0542163412082430be2054c7528dff1dfd07765ff808d1bb506263f387a503f23e3440281d3031208947c8852d03ba076c3ea860711aa0bcc27981ce8c0f163430385ef11b2172434f885c8fab132c62f8f890ff907763d281f91f1a201403a8bcd03ba071417984cd17fe23543ea8f889f2300dc0d24f8f898239644684f8d80ea2eac0468d2c9f17009c00a884103023df410b88769efb0ae47be4f898b1a090a362c85d0d3e2362199c6c506653e1e0468bac9cd721043d28077002a009403a861511b239ac0a588250f9a1dd4060807d01de02cc5a94f859efe00027c1c28f1f03168471a4f7f80ea02345e64f7d858e217471688d49ef7201410b81cc8c63132c0a9863109b93de60d7817e9eef17243c04f75864a184a3d5c201040e081441288770f561f9a716c07705be38b2430c03b10c106ee3428df7037606dc1cd800b01f539c66f981649c8f16147384051852216940bb8256809f013c0288654866f391c19b4f73852609527b8c2930b3638d235ac6b50c893dbe1dc83a7052205c40e481cf1c6a08642d285a109f93db671582b304ce159c71a4f6b83a60892724ce4901c53da61698e5e9ecf054c70646e19c4a1b823c9c2970f253d96020806a8cd319a46a58f63812236a27afc043048e06c40bd4f5b82a6382278cc3b30a550b3e19682ce9c9f133478c4c99899a054c2888733037119a63348da919320e146cf4db580a63a5a64cc38f1ebd21ee43d844c8cd336a43348f5a963309340508f3c8cd336a458c852d00ae36d41e183dd0dde19043348c9901020854034814f0066043403c4c999b6a04bc09e88af1932393c6254f0f9e1e0f727b0c62d0d1206f2443c013110d3d7e58c80708e671a3c3994f5d80ba0de222ec45d09292c666d48213162e2c643378f5b811a2f5a337c057036606ac1ccc7f901010b3e2f582ce872f04fc0a7400d872e00341cc8f57053e19bc7acc68d03793d5e14f811901f53d56126817a9ea713347a9485388fa11e42c047138106387c09781d30e251a960a4873686cf01141b346098bda13243fe45cb878a3b8418f8f10855701dc22082ab10a50c4e2e5831308a218221cec4cb053e0e74352866d0d1a03ec0058f24810b10d40424e578e3e137219ec03906b5097619e81ad044d03ae1418e5681c703ac12e80e29ea7180c28748e7808e239c0c14f2b87be0ff24bbc06307ae0dda429c85302111cfe009873e92e701141b4496d879a3caa4b5c59f0bed245e1938612922b24545c4846b17252456238846d17ad244e48a896b12260ae448b496b922a0aec15f896c882f105c03c4915922a25ac162897292e33d4c4c08971057225da7a9cf5312e60b044b64f53857a0b1c4b54f51831a1a4a7a7c08b0122292a51bcf45146d3d3633686f29e9711ac7a4c38706b93d1e0468bc8946f2b8c0468a369e8b022c0488a489e8719f4323807881b303640184bb99e8635840468bb89e8702440458bec81af035c018407f80a60f3403f4f4181162f4279fc5b90b6e148279ec04701813cee04f80c09e7313241e286a29e6f045c21b80f69e6b10dc2264f33886a0f0c3534f3180a60dca797c60308b11b9637286c88ffb1ff403c4f2d8682088a795c05306e13ca6022838d0e293aae21b8eaa8e1b19c43864f2780820cec1a083431dce1b3404f87009e4b132c0de44db89b60d7a31bc05710c9141e31b824489ff39640bd43a589fe0e942834f238336125a790c19103693c7e2e885d307753c76009802103053c6e0f58143010d3c660eb81ba9e2f10d43524d878b9e17da4f5c5cd0f01279e2c584470be125460318d868c0f1714303494f864a14740f947478b0e03943a385be929b033c72b46758cea25444a784a1129919d633a84bb095e278a33ac9eb094a279a09cc08d01d204e433a865a9ce3188c14585bf1ce20cca78ac4d30a053c4e21a844c8c6b18d436e4f118a7a0f72224ce1308913ba628385010ba23ba276dc1531db53c3e35186ec90c3025c21b88609e1b150c265846d09ba19fe785867f0e4d226e04a889a82c7191c31f867d0daa0dcc255849f02c53c2e0a981628db31b643784e0b807e11c439d8e0b06b905f61a4846b0a8a05f2784c01f00dd3c1e26985269d433a843524ecb9d9603ea782ce0b02c502fe01880bf03053b8e1e58ee29e0700fc239835e9e03132c3514eff899606e277ec38f0e293bee37287049df318d4369835c9dc300f47704ef78a5e137277ac47708f6160222bc66908ad0e2e1c583629d931cf44574e078992381a61fc045069a0ef46f4836308ee3b2461f8ec6909f112c427870c9c3700dc03c4d85806e07a469b4d7b8996386a6bcc3cf0d45334e0418cd31c3d344e775807899a70c8c6bd4c878086015c7004c3f88820eea5e1c4cd037110f61ec8082887710ec21e83fd15fb1bec2b142af8642176c1574afb80920ef420383628e7f00840c04717832207ba18ec31d03e9056e0ad80bc81e304cc34d40018002015c39f80f115f62bf403580710086010461f8c050e2e02040a781910e530a540da4717827a1c5c643400197861ca439f80f100e206bc00080411a2601ac00f80c10b4e) (q (ReplayFast.packedGroup 6 0x23be3cc80db156517c64778057045208b411583410faa39d40d581b314ba1fe40418c05073e0eb409585010a0601442f88539136d297650a89eb870e1e66117822b0f3123be31b83411cea2acc23888ee93cf1a2433d8164929b0cc437648ef845e08ac59d8ab3070e383200cc24d00310b7601f82dc8a0f0a0c28348d9806e3b6a46ac03f1d79234601e8e98816339e405848cd879e3d4a078c43901e11d1e146874691930a0c4a648b987863c5a452c3c51e21224e01f88ee81330d2c04c400f886e3d5a006c00f00191ebe02087ae90ef00fc69b409d846202721f1c03d07c521761e68f3090970c3c4f5484187b23c6a039c07306b920961728f82900b165c2e146f78dee29723f3c3ad0a051f561a082268d77133435d462d8d761a24316804d1cf51f361c1835c8f570e0c74b47a5863e0d72367c647099a3d62008c011011a2ca235dc22d045e06f22ffc08d00010cd618b81f480230cd400886cf0bfe1a040468a6e8d5304ec0a74011866a004402e8039011a29bc1f1808b15c239ec2388aa48023023401c8a6f164604740298010866b1aec37b8039069208c4117808d1caa2c8c029838306691a061fc86a88cb300e408e8ee10cb21a023bac1170ee91d7601c822f045611c40b247558b4a120235dc6bb00720d24118822f011a1d5454581170eea19ac32b862d0d0201347b28a6e8eab023450d808b15c21aec01c8231045208ac3ae839714de0fe405e85ff0d9e0f8c23584710ea90e5e0208f65024a181c47b83968ebb286c114811d024229bc57c80410142184430346bb8eba022c35d478b80820fd23bac231045a3b123aec08d071e2c8a35dc039069208c4114822f00a618ac364808d14362b8435d8d370eab2cd43a98aa48e6b3a0c29046f7811a2cea362c0431ef11b060d78dee8d770d2c118822f007211ac1c18ef88d5308c41158035023a02f2350c0471ea91a7e3218e250c8e19f428084670d3e2acc23f8b1b00723d2234fc22f045600dc0b24691877a3622008c231045e0d2434085ff00211a06118822b07f202f2331c38d1bd1197e1e285391a6e18d618f83dc8c23049c153813f0205181e03580590e7a01c22f8c2d705c2053a07bc0f71b1915460218e0081ef02440468d41179a03dc6ca8b07160a254439b81e3025e050409e8ec9191e1d6c62140f7811a2f340488d410c6e365c29c85511afe0f1402b8d951b0617c4040812f027a323c21c80f701b6335a07bc0390c6e365c5838b051a6e3af436480071bee03dc3b6810d1b8e310a2f8c6371b2e124401c81d31a2a036c2668cd70a2234dc365872a8ac312442624551811a2f340488d410c6e365c5838b050a7215440d981ab0cde1fe410582130e6e360c4108d8a8aa3015c294c04500d1148e020818487731bbc1ee438b8756020a19bc35110950cd631a8e9686630d2c21a83c90d45012e1de804a860301141c542dd9e0a0d7216cc3490d510ab61c28e968543132477b429385be3b72135c529075a148a0eac29f099a3b2a042cf390e0a02120c4c0a1020502c630987c306360bea027c5910485009606880e8802b0ee400a801d075e009403a804f1c6207fc46a80b111b2186430a887711a21c0c14a8e59085e10ac2128825108239f43ba8893114a031c45c83770ad202dc12988c90a56143433140b18162013c0ff88d51c6201d434f885d03121c0c14a882504d61e2c3d588cd100a0b8c17388411d2239ac3d288d11cfa16644528447017230ac0ea8b6284d738c40c482171009062634f80b1009e07fc46a8e3110ee189431188cd11a209ac72c821905ed02c602781ff11aa38c405888d9031221dc31288cd04d6086440241898162236402781ff1c620ee41d38e8109fa3dea058c04f03fe235430a88d1085e3a3a027c0750162013c350809117e102c6027808b0d41013e0588805009e07047c240b1900a013c0e081f900ee3e2c0b887e7016221747b48e2b05660ab443b82670602159c3e6828704aa02ac3ba80cf066d02c67c6829f00ea01dc5c0808d194d013e402804f056e073c05888771efa21047b787e70312217415e88d509e63e3c466418980ee3db2058c805009e0adc0e78f8d07720e9c03b8075041a086c058882509fa21747c1829f10822e0415f807d0f4a051c3e6404f809e21dc1a08f8481630b5472f404f809e0c0c18486c4809f07e47c6880500ea013c42080b10f4a0bb45e68cd7039e3dbc01b815309b21f9c0b282870cf20cc434286c10496023439a8d970aa2154c46640b18162013c4208f8d100a062435f86bd0cbe1bdc14981171b250a4e17782d911aa217415089e7114a169c72388d10526108412b8775117202ac14481dc831307e419a40b1809e21040fc880500ee323c17782d911aa21742e487810d561af419a404f865607e47c688050eba01dc03a822b04fe0cc435f86bb0c220fbc0c48a97191e31bc5c081c5006e054c0278caf09960b743d285f111aa1384716871d10ba18ac3c080b10ac2090a2f8c23b0bc6163417c8243053a02c47b042dd85ba0bcc42e8f7711a906260fc827f06621afc32f86110312043c12185890b26234445284210eea22e40eec0d101c906260fc827f06621af437b86c10e6a1afc3088f8d100a01d43d28189033e082c10c8825119a07745e681cf1efe076c26c855083bb201416e82f310ba) (ReplayFast.packedGroup 6 0x2bbe048803915de333c61c8d73199e197c6ab4c399ada0f644158d0d025e04f40a98c8108721a6c61c88af033e2bc623882dc95df02446ab8d6d07862bbc57880570692010c50a80691dda15640d488211ae6124429c87f9010225040e98d7308a23432621ce25152d0b662a182d891a310dc4684c2b87e23c0a607c249018930161bf8bcd80861c52117c3cf045d1b861a48d5f1992358c1e786e09787178c17c4add95ba2b925c0cacb15c52d1e5998b310ff12d0602b8080965f2cbc3868eaa9027204c2714aab8a662aaa370c43909921b8259dcee10e122cba59ac12f0e6d2cbe21b83f90226112a594cd53092235a2591c17101891ae626681530d712c1e24888dc960b1a9c39546e18dc23842581c3c307b928560218a14960304ac1248aff8852031238fc71f09c52bf618b81ee89c30d7471384e0882738941ad43f780563cf21f9c3f707e6104a57cc31b0c2517762ee82b295cf29e453b843b181911960aa846495c30f7c57e8f2a86b3119c1ac4add958a2b22569c1d3150234220becac502fa132469546678a8a2b14417866718e52b365628c28905f20bc6924acb958e2b162a2882e83030bb40c0453588d614d453f4ac39bb233bc6df8355090a15640d084710a7612444fd882112a92af636887c909c52ace23982dc83ab10e40ea4aab88e629fa052c0a500612a96119823703012a761e083c31aa92a660b8829105da0942228c1ef099a0c947508451140d2a5e01f8e1c952708cc11b856d0afe12040c0409f8082027c0614a91836206a413d4a8b8daa3a5a540c4cb1c4120be23584cb105e000c0394a7f899201ca1cec43702320e72417cd7b105e3bfa3f3c3d70fcd299e1c18b2694cb0e0c5924a5d801602f2526c7810d5618ba094c0a102523cf2523c7150086072a51dccb910ee348251ac07500ae010c4074a2f846608dc0c14a2988e23062510c039022e286c50ece1500f1286e21b8117089928662388c6a942f11c46784a1399d6373c2208d2494230d0417f49e787460ed428147e78b7216ec031837c8eeb1dd408a812119551dd664681171b211d661c780668d9f00e408a829f0d9e01e23a5c1e302860202033c06700e1199e77086671d551aee2388cf88d033604770466b813e038232cc47102a60b722bac067115d035e2dc837c80cf25440f1873707ae18dc02b81b301ae019c1bc83770aea03746f540d7836625440f181df0e6e0f5c1a7863700ae01d4407871501fe0df42dc848b01ad11060a98bc2882f0e7c3f34231878a14e41ee422f88721a8a114c435099a35e20dfc3c5078237120dbc437086a3282049c239046a0422008c011036e291c0488011036e024c51a81c31452071451d8a4d024206fa0dbc1b701221d6450841b78cb2105c32c80930692070c0db8229045e1104000422f846208bc01c8349024201e4323863f0d1a37dc3158775009a29fc43286bb1525110631b866a845300e4565844100f2191c31b868d0d762d1a0dbc039069204f43a58229036e01e4090866b000106de09e8231045a08bc01c83490c8e18fc321868d0c56195c0268681010602041d581d3072606dc532466b957a2c0c35d84cd0d1a22e45804229827a1d2c5658aab04522d1a32cc093038a19aa049c0110cb2291c04980110cb2024451a46b580f21ad4166465993ce19640488a12942b06c40344a13845a00e45948001024201e432386b7059e2d0232cc9e70126105e5738ae115a6048401c86591502105c3ba49e7812619ac04889e7142300e45948a8b0eea045c20b49e7812619ac0488759827a1cdc118822f00720d245948b2f158a2c8c21a882b07920f643ac84cd167519ae57389e715021dd408b84370cd637dc32b8e250e0a1a04533812b089639541f88add018a21dc1268a9c93cf2b8432cc13d0e6e2b7407683810cb220ac1d589e68e7700e47a1873a88832bfc08a8a90887f110421f49eb80ae3d924f3ca810726299a477c01b005e05ea3ccc5a51c691d7617f86f785ee1a7e09382b48c5b159c2bb848684bf1fe476740ff8b76037413d40fd85ee03fc17f40938022024c07e8a46845308bc115803908e2279c35d41bf80723d0c3ae40fd81260044118822f00720d2451780fd0dee13341c387990c5a28a207ec01101262844114875313d628a2049c63701262cec56286bb0d1219ec3ae80db1549024e049852d00721a7c1e280fd07ae23bc509825e81fb1a7c1e28057045a08bc0418e1f03a606fc097813d01f9272637386ec91df2b0c1c3865f01b62a6234fc637070e23ba1dfc3cf181d06fe26681bf0d1a097e37a838707b903f6118822d159a29fc1c3843901fa3d341ee40938c6e024c12f83bf073e0eb41eb850108ce00e434f8ac516762c8c50a87cc8d3f1404233803913921a7a50ac6d114271a3435d49c9870e14e4361c63506b91a7e01c8b03168e048434f80788ca7124429b85f18c06281a12fc5f10452286c12f40d780ae01d439e806701ad17c602b8083012618dc1188229069204f412f8a171442287450c8a13078a10e408a81d484bf015c04181411c3e0c8c39e8cd30686089a12dc59d090d024e0fc801104b6097c15b85f106821f5404982231cea06ac0d9865303c61b0c19789c90e6e2a9459183830f312726114822d06aa04f43fc85650ade15c450a82b5090e272250ac4711429)))) (q (q (ReplayFast.packedGroup 6 0x19fe29883950c6e00e4235897a8a630e1c2a38395007218dc3ac86c715dd13863828f1289b70d0440b43b79d4a0edc1f14395872a0dfc4f28531072a0dfc26c835509c21214235867f09b633cc5a18bf1070606cc6e183d500ba39541bb837900d6375c62e841b002e03c46f58ca70c220004128841f1ba208f41fc89c089b719fc0cf84e108d60e5401c84db0dce3c0c36887c90cfa1b147858ad28dcf0e54270867f09b6067c23580390dce1c84393867b0c923c2c0b38079021a02e44238c288dcf138423586c50bce150470c84cb1a491b162a084e289b711ac1c1854119ce395460c84db19d519fe1ca866786fe01c2298c395148e0e541bf803909c214c46958ddd19e2132c23980710a8238640cf867e8a6313841ca837f09b200e41aa84c908d614c42aa84850a5e01c44c784dd033e085c38e87210e4e1a1433d8e250c92199c0b3835f147601e405c8e55185114c62648b8d19e632e429881db09ba1c7437383bf19d913861c383948827384c22743958072104c1ca846b06ba1b4436987c90c9201e4270808d14fd138623584e116d6046c07b4395872a07041a084d906aa06bc73a821f0aaa079436280211cf51b1602181af0d8a05ec119824f1386010c0d7890888270e5401c841308d60d7404686d30c9201e45cd8add17012e6e01c846b06ba1b4c3248079021a1b443e4808d0a82138c2f185e9000207041268a1095bb070456e44138072104c235835d0da21b4c3e4864900f2138407b812117ed13862a084dd09c6132c2f48b9a88270e5401c8341038204ac1268a1105ea178c14e841308d60d7436887c909c615045d54413808e132c2708467030600ac0a880c9037a0fc42098688995723dc73d4add849a011c0d788831cf529fe000811b18ba15042f484e2872b0e54046803914fe11ac1ae86d30c9201e456e8b8181ee04846e84add872a00e40468a7f08d60d7436887c90a822b742714a7f811a0d042358b8100720d74368868d0cfa33cc53f8d2c970300e4235835d0da21f24046854109ba138c2658ad38bce349253fc4cb0cce14b4039497b86ba1b443e48a7f0a8225ec26e439595a60e5258ccb79021e2d821cac395007213641aa891506ba1b443e48b190a822fc258cc4e317e22b762f4800095a70e5401c84d906aa24541ae86d10d1a19f43e4834115a614b42a08b970cce2eaa569c6e309b90e562a1803909b20d5448a835d1c4a1bc436887c909ba0e541ee4ac5849a2b12566c233046a0bd2565cc210d0233e2562c3f70d41199e54086671e152af62398abd1c2129fe2988a7e8033070400c474986821d22561c05d0aa1291e1bf89e5835e01c24e1c571090125ee2658d2a92133d7c3ab482f9b9e1a0462d47cd822e10dc6fe47498382089a304c1210c111d167858ba08dc7132c5d046e1853e04540dd8ed48ccf067c7b544db807204741fc87451d4a0e6c3228e130c86389426d456387063722094c24d0251146e03c84671dd508be087822f1da90cce02b8a151dd905f619989e502fa35842b18c3300c611ac3338cc90dc6384436887370d1a04f428d86e118f51b8e1bf8f648ccf00e43718c051a25158e19989e502fa0f5c4158d5f025e04f43ad8c7a866705f44f28d610ac633243338c331aa221dc368868d08e6015c457851b0665199e6a883830ccd158e4f2817d1aa2158c6b0443b886e10ea371c10d1aba045c0908c7b16320002333c6811ab9158e2358ae515c6015c0218a1500d23bb4199c19f0666358a29ac03908a1146e1ec8ad31c3d114603c86431c4a0f2601c846b0f990cce01c852f0706158213ec31505ae1b8a04ec09d0ac5090e08e85e70ff905f64f2817d1caa0e3c5e68737025e04f4121814300e20f5c02b8379032a0d5424281b504fa0a6414a82910792156439685770c1e11ac2a28a0313fe274c4e1898f0c3a0c242c485bf03a21d2415b833287930d542428737025e25441eb805706f2146c523824308d6263c103897a8487374c62c875b194505f61e489e5007211441218bcd06fe199c0be85351679199e29a8b3e848727941e484510a8a156402b803906aa1214235898f1212074415b824306fe3d9454e8e070e421c9c712864906be01e405a8383189d090e235854500720d7403986d10da613243e4867d0c9233c427180790342059c2c682830166090c72880e282fb015c5e68043142a0dfc03481a90ff202040e9803902f911461e4805713ca0f6470f81d30cce11445328b808ccf2c9c1c18adc88a30f241aa89e508a2121423581cb1dda199c1bf8071052a25ec103855f131d199e776835513ca1144242846b00ae072c1ec8e1f03a620ac09e803906ba1b4c32480790cce0a54562897b18e6081c08b882e8ccf279402b83d91c3e074c415813d025e22bc3338acc88a3015c1ec8e1f03a620ac0a08841179a010c1bf806915962b7454843c993ca36fc6e983c916722cdc02b8349070632ac2ac8dd91586124429d8043142a01a441081a90ff202044a081d31bb211446944cab96722cdc02b8eed142a34a46778c8f82a6382a640c233018d2a761c18dc093cb0e1c4f28a9d071e2f341aa848508d6072c4c24c6f8aca15cc2da840b086130e65758a830eb629a254ec9e50122150c54e803915df18d47a549e581220d54577838f179a333c61c8559090a35cc238853913c9) (q (ReplayFast.packedGroup 6 0x2402b81471cf60fcc03c81d50cde0dc21f9c64105ba1bbc6778cfb130a2c0a0eac14700ae22bc2ba86370d8e0104004874b00e601d41088e1f01020ea40a0813d101e1c040ea8b38828f234403980db00120fcc31b814715a627a454b414798c21a046f040ff96962d3413d400980ae1d2c31b80ff0aea22bc0d981ab1042051c0048341038a04ac4238acd029e371c3098b47167e2c9c5478b2d168a180c2488117126500260a380ff0aea22bc0cf86370d8e015c73d88d10002002467886591a55002601c8349001232e4676853119d50026578800902a62354690414781fe15d402b8e7b015600443a588d10c6e051c1a081c50256211c5668dc70ade0ad417d85e306b62a545108b4886b716ac01c834904621bbc32086cb00f20d741ad8a97121211a42378a7d154610ec771414781fe15d41aa86370d8e051c0ea866f827a04940a741d580ae39ec46880390c6e07543ba80790c86190471286ef06ba11c468084458a960f720eac8af033e015c73d857511a2111429c81d5196a330465e8a651975075602b8e7b11a200e4266866f03aa1bbc4528b0319f919be45780571cf633546368aaf155a1b840e9866e888b00e45788a970012054c36988d5156219245558d1083ab00e41a486410d961a9c2228078828f22bc0d980571cf6084410b821d1c3e02047688417130e051c3168eb5018903fe06d875900ae1d2c468863701fe07540e2882f0c261b9c3408a29189e315c62e84910c061aea373cceb1ba2372c6dd860308e2124435dc99108ba26520eac0ff01b6234401c800103aa28a41ae86d30c9201e431ac12118a9075600080db11a200e402b86370d02046c03c86470d1a075409e808103a6284a0eac0db0c6e234401c8001023601e43218e2506ba285c3ac86c70692286451d80970d9e07540a98cec81ff036c31b87590d8e234407f86bb184218d463146bb81b623444f488d10d7623442668a971846306c60b8c1d129a229235dca97182103fe06d86370eb21b1c46886810d760d0437380ff108f04f442346e79596378c31aca970a9618d207fc8d10d02036c31b87590d8e00e429c80ff11a2036c266863514c51aee468868101b618dc53d8d91159634bc35d86e694f7234434080db0eb200e431b8a7b01ff348c32f80fe9563319432f8c7094f7234434080db0c6e1d64363803900ae29ec09e808103a614e41dc86410d0e01e4220811b19a9298e34080390692298a54dc56b1d1529ee26688d10d02036c01c834913d2298e54b8c6d045e33d24f4ce250de208c24f1cc41022a048460649878f323e041d249858a7233fa373c23d1ecd143629c84c485bb310c32140ff9982304465c8cbf0b9632ea033c06700ae3d943a58c8711a218dc038819f036606ac41080ff0426082c4c48987094e127c4c58805130903fe01c8355069202040a0813d14aa183c07f856d0afe121c16e8a6315362ad45588ab714f50b7623889a513c60b744f481530a1a1b9a55bc4cd045d296603c8dff088129562b78e4291a30dfc02b8f65190e0e1c1c1806719ce36ec627888b88e20eda07fc7f901fe31ba07cc47111a103d6095824d05e9026e03c86e1053e191c31f807d0d1a37dc07a80f900160e6c0de401981360064039808d15a6023400080730072222c6e680790c7e190c6fb8e2506b60fc4694878b19461b8414f891580fa3ac21f9cc1f0d0233da1b8c371022a048465443719916045c6c7409b80e600645e48a5514b200e41aa8bed156e18fc32186411bee1b5471286ef06ba0d6c48a846907e22e9c5f9868102422d9c73d804d00ba1e2c5f18b7d0782003c14f8e9b06e60dc404d84d1093e2c0c1f94ab780f204845f94019956e06bc00c8acf011a01cc569cc590d023732567c073156e06bc00c8ace95a30bb40634ab7956e01cc01c808d19de2a5c23886d10da619f43248079021a37343408c59030a067c7858d28956f0d540398b93122a00e454b86d30c9201e40868073156e2b3e5b3868117e52ade54b86d10cfa06140cf8f0b174d15562aa835c835b014c44941a7835a069c13d488b91160002545c26915152aae08a80789517099c0fb4a818142049408440fb81f6002c0de4a7f84f207da532c039143b048450e8a478bd63c4a4e1ccab1e4d2706050897b824a03020c2c0411d5a061204ac0951e6d242665d811718c91116222835a8ac70f4c21c81331e5d155654586c88a370c6c293439583c20e520aac239190100660e0803906aa055400c810d0a350e66119823702f50e560f2827a82ab011c12680190d4200ac0aa8e29019101ce1aa839500e60dfc1cc895100ae3d943a5808102821554038873d0b7631ba2aac38714c90e6626c8355072a01cc1bf8c87090a019c0f3839908d615542b1852f131e082c0384073872a015c73d8072902f010c0344073872a015c40b8081027a04bc31b8399007211ac484807306ba2d3c6f28cb10d9219bc21c8df7115e1db46314817872a036c1ca81d30c6e0e6401c846b06ba1b443468073102d24265a28ab715562d42423c127029d205e6808a811a611b9e5688acf0ff11b160908115193d19fe22183ba80e71324235852f00e514c611481211da90e661ca84d906aa14c433f837f00ae18dc643874b0aaa1504242846b0c26263c5018067153a29940388603035606cc1058b330731) (ReplayFast.packedGroup 6 0x2182504c08d177919ae3388a090cd6276a338c6010ce1096e1a6825a84bb070412e430f86963b8a122c59304890a8e18782a28b5700e42d54a0f845e2cda389c3cf0e25056e01d815a8273033c09c40bf808e02fa4e4c9c9000127761c1801893933d1c04880091a790e2e02b813d07160e4a1fac049080e0fd24dbc001132a34ec004808d178d265604880009323011403543ad875a13f24c2c0171d092536095814e90d3047470b8ea48a8b15146dc854d1a9515162a285411a9d14460458b5c830336d4743852f092213241e5851082ff06040bf4759811630d2369c08b17a51aee1c186808d6319ac504868f8cd61a3a338c6b1141219ac33846b18c36187c30b89dc8d1f1894507466b8c4e187433546718c3618544ec466b8c462832331c211052a3bca06dc03901b601e231bc2131e41168e03b8c3e8603198c2d1830088c30a7c0dd86b10599065e0cb84610931091614180b70489120e023824d03050a8e2e682a28773010c0bf829115221b3405240fb8ce21a3c07d40d3871a2b0a00ac015011a08bc1dc8a61145628c42a380d3147a17a42418121149d120e1178e2f0e4e1a3c3fe8003006a3c94511829f106a289a069c22f09b215ec2b6823504660d040e085f705ed0056117815900e613642bf856d0a8611b4241808d002a29040aa8a23008a1d3c52183c101a6293a1dcc4cb14610556024840702a908be1dc894d011a08bc52b8a370fce28ac4348637152e288c3698759106a192451e866b144d18de3408a4e845f0ee44a6803901220d2400480570d762bac541898515e6015c03a827104de2ae40f784cd1c3e08bc1d4863714d1261e02b827104de28d40f783a91c3d2616004809100ae1aec1dc894d00720f644158e1f157204bc0e98a83046608e461c86e100822b544bdc12b018121a61dc8387129920d6020897a8eb304ac49243b98e720ee40468a5687731ce41de8985011a0ee46c48a2287731ce402283b914860e34747874e87731ce451887e71456054c01b834b07820e1441a8a2700ee1d64527804d1d4a19040b183b8906b1ce43f38a2b006e28c411a8233012e043c03c88d90c8a0134709875910d228f411e829f106925ee119823912f524566fb89150375261639c8a36929b25340488ad8929b0024499c08d148124ae02080c0924b08d41198341038a0bd2479c00902f921a611a8233038a0d0417b82f5149e178c0938a1b144d1aee11a82390d751ce603a8738905f0b1c15e89b6901f19ec0af466f82a600ec33747e783860dc60d783708edb079c1ec84d30aa614923a7c23704720d3c479473980ae1d62367c92b05822492343c04102a918de020880e8bdf00e403c86cf0c7e002c6fb800e8aeb0a7c68c448b90421174245817e88833ccc0eac6ef1605036e0ea864281a720bc752409d812e236204cc0d30139002606d80090c6e02642208ed71641110676b84408ac30e446f444418132002458787e716160f2c5508057006e124429c83851582326446881d300f2020409e8a89022e2c4a1fdc4911931026600480570c6e01d422080990eb22c7204cc0990882015c3a5856111aa002431b8da11b6e313439b812f027a0fea04cc09900ae1d2c46a44578872115c3b64515899611b42a18e5707b9026622080090c6e02642b08c4c813318dc004844119c602646d543fb8eb6326a04cc637001236dc1e0803b16362c7c68e81531b66047475284350c8e18fc32286410c9219f41988e130dde026426884cf0996112c22683fb0e721d3c1c28445160617bc11e87750a191106004805700ea14543ac8a9f0d0e2c244a88575157e074c220868d0c8e29b47528b108d0f002403a80570eb215fc138863706d612743438041101e0ea44348a9f0afe15b411984870922202442288cb041605743f54759869a0114407468780122a7c5368009162a0d2c11a82390012015c3438a870d7704f404183ab02151a1e01d8ab7157d14562b085148cd7045470d45618082015c3a58f65115e1cf475784230cd5145602b874b00121d6446a8515188a366429c856103a60204097813d12651586004875919b2345c0a984cd1b3a06e4343872b0d7514563ac80570e96235400485ab0c6e1b1c2488515184e30546238539070a234464c807903a6020409e877c8a2b002402b874b11aa16ac248834b0c6e1d6436380570e96235400485610a720e144a68cdf0a2a074c040812f027a261228ac00919be1454672494d80ae1d2c46a8009129a074c040812f027a261464b869b086e36ba4c2c75b11a23a9464a494d8012326468d8d1f0a2b180c1ee89c90a2915860048d191b4e13342b086a7000214c46d249339b3a1d6c6484909825e1d6a46ac0450722181a468c3c5105f19041dc4775896e057a373c7f702ba201a35dc3bf1b4515866238da71b32158464946a78682211a337c23d02c916ae01b8035182915861a5822e8a1b046c11e8e7100f111be1c3838319cd10ee1c38a6687e70e1c1c18dbe87331244238850c84b70d4c1d083b30a06096c280437180860e621adc4710ac10756712835e828f1bbc3658a9681ff140c1d284d5090d019e0878c888013051c02b8e7b115e06cc2ba80670356010405580090e96234403980390c6e0fcc03c810d03aa0d04423814f085205040aa870101fe2ce450f835a83ab00e431b88d100e6))) (q (ReplayFast.packedGroup 6 0xb661c382d88c63083c70f460f8bce204c40745878b9204622bfc92f124202dc47f455b90fe0f722acc49103ae3262224c4351d3e179c22487228aab01741c7855089bb132c45a44c388ce00e42aa44b98072045c21b8eee87f70a2c2c388c91ca2100a1c6c2971cf90dc61ef80b707fd0c061228e5101d5037e2cd8f7281b3037c06c40e781a20f7c05b84151ca6039a137c5d71cf2140a11cc5090a6e180c73c89f1140e12b42588a0b0b86257a11ac12b05f108262438ed081b703cc104823500e608bc5538471047229c411b8687021a0fc406d4239876e2caa11ac0f30012056c4998b0c8413056c07987e7035e010c549415b81e605560aa800902b62554117415b9d7e01340228457072201c40cf89e50af615b411a823314e22cac5538b25023a0d2c1048a8d02b60d0409382f9124a17da0adcb2b023a00d40008e1b047a191c31f86430cfa195c0af81610016119c0ad83f10f7108265388aa7164a025c1a588d9158d07be233816081e72b8c11784d901e506f633886b113c103ce4858a3681a7052c041400381e6002400140938e860ab200ac1db07f5000e00a8a49060203cc2968233158e076c0018aa7006e092c34686850c8e1c740698093141e12e403c8e2f000204342f18a108127005456383010a5a29240ed83d301e6000c5538c99091a09bc049827103ee15b41328e7d092208241c78b2481a700545248301158e14b407981db00062a9c12586850e3a1a3432386891c4a0f4c64c848d006e09bc049827103ee15b4132821b0432034c50784ef1cfa124411c84c3164a0e340f740d3846a08cc26c80791c5e073c0868bc2800713343f381af06e2283c0de81c108ce000426e871d0d0a06e400180d2897300dc180852d01a718245954015845e136407984b901a600540468385148512e6079893300e608ba1d3c05305590c0607981f901262cf411784d912a62552104c2090472258c4d484ef0942269211cc4a3095a25a427789ac8413269c4b289b109de12e44d540f3946e03cc049827104ca261c0da41bd80862a92079c209037a024c0798558846f08cc11c892a8413024c571822f09b215620f7ca97161906f6049857b04e209bc132860f0ab613641178b3d15c62d0c0f78ac703ae08244a28aa7038e0d140de80008413024c296827104de075c7ad81ef128a252c34284f30d2a252430c8208837b0cb44a340d3808a034a079c4d9045e08dc119819f03422a9c0218e6502f5024e39c852d141e24ec4a98a3712aa292456384cb00e62c3402280d3164a0d2c02983cd1d522a9c236803702a61374318871d0e4e1a143518649037a10cc0798079151a043404940d38afe034c18083a70e9d2556046801500e60e14520864b1485254e004890a92773d14048893a8e7309c41328233047213642a9822f146e0f6402b8739158e387c0418b0d03a604bc01c8411168e2a343ad86e114e20004020897a927b0e0c59d493b91e61ce4586486186960f34430490b91e61ce456c40dd864e03746f6857908390c4618880cf1c952426292860e81ff03fc24248c182fa2ee2099c133165d1c5662a809118690da61d083b30a090a961de8368823f0e9c1d0818e82330c34152411387523c62088c1130232047c4608111011e315208fcbc5011e0002088c8c10222023c64f411981ee30d40888c7c82271c54089808f01ee047c08c8c02822723045ad811316e51c56000811f0232302a21ec1ed087a07ba33ac7150c42185449c40678cea278c08e806691bf266416189748eb31d1c46f89c88e8f17ac2f48db08e2b24dc49d861b12791bae1a686d189d6120232fc4670da2197a33ac11b13c5130e33a84c3094612f425c895a8987130c25684b112ad130e4a984c313f91b4625d84b30fd9197e3f788e9096e234a182c30512ba27fc37589fc8bff140c24045f18eb22d8a0c9c193081b02447a041939a8a02345d7418f8326063a07bc0f70bfe2eb44578c2d00e20dfc3a340f7800210340d481b115ae2b540468bad00ae0ccc3fc8d3f0e6e020429c8d35093612444db80f70aba3dd42f8445780ba3932206c40d08ae0e3c69a445788ae34cc6618037033e11c443b86d10cfa3c2c681445787221036484899112123d946168001136e0f0c32f8d35011a2eb439b8977025e04f4206845718e9197e0008f87136e24247b28c2d0cbe0f6441584110e29197e66180011a660e0401b865f1a7d1ace21a86b29213000402b8f8689d313a42fe480f8bce3c4a3a3ced71a661a0469c4715921231d2359c11d006a0e0477843c98d920f22230c00100e600240468bbe831f063c01842cd82a60a7c23082cd03f6203c35945d78bae183233fc349045115f601c81211a25117e0c881f482cf01d41ec8e0e82c3059c001816082af117c0ab4463805e055c2be857708c619fa375c4ab12ad0c1618286eb12aa12844ac46eb897612bc4fd43058982129c259895283d335c40f48c3d060a39546ad4411827a20aa07dc0fb0dd50c166b28a0903d230f402b804115ea2bdc18283d90e2a3b5c776882b1a9e387c580813d0072343c0e980f70dc2320a182cd7503d230f4020836b0e2a22bc2ae88210a7212444858423085e10a44fb8a0513e610443a341e983d2353c76b830483d307a46b542dd85ba386a0f4c11d007a284c0f48ee094270e1c6b2486180a6) (q (ReplayFast.packedGroup 6 0x1284403442781aa0a0407e8427059a0d3401183a90aba12f42508501110a064c70f851d11f2186447a84f31021140606a834d0a0112f606a855d059a0d3446984bd10f2140614a81b500c2064a25ec62311ae13cc403442781aa0a0414c86370a0107ae14181ea850303f425e84f30aa2129425784b111ae234c44a8e59085a210c45382810b1a109c45d81eb0eed15463f484a309421f9421787ee897b03f440384a50fc103f624684ef01fa13fc2a843ff816e30520f5c0b707fd03f607e84bd100a13ac27780d5069a008c1d481eb00060d3428e872703622b6c77681928e4f204440a82cd069a008c1d486150c462234069840c81fb035425e880509d613bc24682cd07660ea407e889d0a56198c393489d869a008c1d488238a3a07aa07ec34d06a6121c2d2862d01aa12f427584ef091a03f428e80d50a030d3401183a903d7387c0c940fd8766008c1d4852b0fa2064431b81eb052a0bdc15a80fd087912f606a855c8417161441140d580460ea410580d50a0212f41098e1f134112f606a84bd09de082c27f889c8d071a0c3f8489d89de0d3c1a9889c912f0d341a78d77092235f2280c0d5097a13ac1a783530416125443282cd100a087414344ff86a60d34017801b09fe165c24344bd81aa0d3c1a9820b092a0b3428088cb12ae086c10c84f30fd60a1c25e842f112d255e1a7835304161254404850184161402432c01b0a0b008c03445018012268206ac20b069e0d4c24a83b30742035428084fd0a0a219446784a1094a23a474487ec90cb127c43284a71d12234a282c3b30742082c06a850109fa0d4c1a7849511ba232c43284b31d12238206ac3b307420b3410589570a06035428282cd0416255c12d89a9135700bc00d8e59100a05ea4d4c2cd0416261c4abc34f06a612541a6895709ee165c4bf821710ca23a446e89a7895e1fb2414c829105a188441849a587660e84281820d12fd23be1d08353069a0d4447784871dd1267e1d983a1107239f42cb84fc8cf309942b68e7c841707e406d820a8a0b173c73740d5859a0ecc1a683a901aa141459085531e7d14161a6834f161616dc2da85b909222384472861d068221f206ac1c5059a0ecc1d08353069a008c1d4834f0cf2000c2a98687092a141406a84870b2e267c109821d1c3e0a1c4d0c34d069e26842488d99011a2f3a4d0c34d1b5602345ec4287850e238a4cfc1c507660e8433c80030d0e14141a68353090e165c1a78553113b12542a8c811101212bc3f040d5838a19e400186870aa600bc00d81af09fe008c06a837f0aa11a0e3f186230fdd0a1e470862310f903561a78353092a035447181a591ea12bc3f840d582b20d3c1a9849503f20b344cf889d11c21fbc0c58341110a0a1c30c81a511f2245c21186830fae230c3c1863901aa03a24cfc2cd0c460d0443e84af0fc52676438889d0c46227a33cc1f901b619e24bfc97f11da23a4311888093231ecc3d686210f61261e40c880d0c3620424c0c9810c3e189c47c49839306187c31288fa930723c430c88ec9303223430d888492ff25fc4448621110925fe313862511e925ee12d85cf10a525de00d802300d521961a9834d12ee1fac25b84c111962194470497786a60d3425384ab093e1fbc43287e89127129c25587ee90cb165c4ab4695832a1272318c023075218c2344c09103d10e6646787e90982234a166c69503d20b341a6800917b602346d642cd859a25dc34a81e90036008c1a780390d1201a4004819f035e02346008be707322e5a344c9770d2a036c0f4802310ca0064105c3a90766154c79f83530036008c1a780690ea6094c105467987660e840e28688859b1a540f480731bb60d3c6e183b306a6006c01183a900d2002473d825317e233cc02988931bba154c105c5250416096a0ddc29f02a60b3410181fd02be06ec33c49778036008c761496981162fc234ac34d0d2a02446d646958d2a0d3c048808b1b862d145a18bf107060ccc6968c8f19e51a5604881f90aba0d3c1a984951b861a546ee444f9c2a113a493c79d10b20b0c44446cf8d9e0ae4163892692cb046c70d49638086115a4afc3c3088925762a581e88efb043c3be473584e6126439a495b937e129c4dd4959818e1ac47b84957890e070c240419d80ba067424c495587963a324a9c5cf0b2a17e237cc0b712750856172828f042a3bca2dfc597090116164188623105909862c28e470b7e098473640a580ee016405243ff87be077437c83fe8dfb0c541a24665850602cc2c682cb1d25038e37e866501c503ae06880ea8d0b0bc4342494b81a20c024a4c295042e0d12091cf77024619cc35749478b320e324a2c10f024504de077813692770a0c7c44933888e3032492c0b9016a1da2188c5b1031a0c422c4c5891d29242e14782e30689066e290819b0a4d23261de847f0a0122d61de8362832f065c24c8353006121fe6d8846d19b91ce6351843718fd1c9e39c8726821f04740878813993e024463e8009011a2dea3c0c72b077d0d6e0d0835a86eb16ec2dc83748e9f321403989c88e87154c78a44e789ce13d41dd47398e72260430a897e8e73187430c899c8e4f26844c18623133d1ac656880c28d2b14ec58346898d0e140a036c01b004601b2241c1c709051a1e2f985f5066d1a162d082548c9311c47854137861a1e0409b86770d5d) (ReplayFast.packedGroup 6 0x19a42f38cdd08da201a151c34d059a03543ac802f00360a8c3f7817e854700bc00d8241100a1222120c2cd0c46204210ac0890482085406a85fd05e60bc415b82cd10221fdc30e88191bf6361c3dd859f10060fec3b1421584820854044421384261c5a10ac815059a23d430e88fb041a25fc01183a910ca086410a83250a3a064448b808303e90856166820d12fe219410c834d00460ea42c281491c3e1f6c0fe8214848b008c1d480831c3e147448b424181120904151824506e20bb47b84371848a21441ff85c301aa0be446b834d003600b42cc88b30f0e0dc44ac80b708da312a1ffc85101aa0be446b85910fe205741a683510f0e0dc421085990816231c05580d10a0d0dc63c3834d003600b4459895907fd0be61a9834d05f1091606a8353069a16fc0ac88d71cb221442c8842b11661e1c122869d0df610941b888c6891339640c142f98b2e1222151c8150483022406a82cd0bfa16542fb85d505e60a8c17c880705e20bcc3fb861f05e20bcc017801b0b2a0a8c0c182b7069a09fc2c885930ff63a243f086e719ba32dc12084cb0d2e137c1f787231096384c79a4593869a19a440642f9811203542fe82f30b2a17dc2e7881885470d4c1a68480811302243d882a31cb21e5a151c0890f6208343ce80d5059a0ecc1d0834d00360d441d4802d047609fc3af80c105f21ecc2fe8595056e102c2fb8d870f420aac2ea87b70b2602dc201879b0c3e312c6248c070d2e10dc1f7844d05461c2c265872485f308ec04487b1041a1e7406a82cd06a60d341a885e30c4a18643ac87ad0f6e0be43348e370bce166462480b70f410226106879d01aa0b341d8801b00460ea401686230c3a189c3d987b70f5a361c4a78dfb0b3e16840448795020a1e34064834d00fa2dd45e9882396ba146e21b886888c323a4478861511d90c5e1d983a9062e146a180c0cf0601083606a820d08c20d042af446188c2203410680d5069a0d042a2446188c2083416683b1003600b417182e705aa0ba4084899101821fce1a6877c8e8f0d343be8583803600b40604461841a035416683b1069a006c0168e59071a166423082e705aa0424064877d0b06197c3d6458388c2035410d855e88c339641c68597005e006c0c1829710720354166834d102a201c230865f1019118606a82cd069a19a42f3887e88b70d4c1a78636841b083406a886506a60d3c1298551043a155a106c2cd01aa0d3432f845b01aa0d3410684611391083622d880d041a085c06a82cd069a160c3a388ec8b070ecc1a983a9069e160c46e84950a4e173c4a985f90b3a0e6222dc0d5069a151440680d5069a1514166845b0fe617f447647f3869a1d1a22dc0d5069a15141a9834f04d2126446e8583112e116c4a445838b06170446785970719197e2a0854b1b510e6632f83988fdf0d4c1a6802f00361214240824f02f5034e01183a901a51fa618b843c8fcb033c33247278b3e102a31dc8b1115a186c45b4575800215d464944f391f2186447a44b3859a188c30c891711f1096e1668889110a185448b888c842b01f45d740fd8f06188c3b740d584b612cc31d84f31022096c31d84f301fa03541a9834f0e4e12ec10a88090c6f146424a421589d613cc00182cd0fca187439a87e90fd60854089855c842b0a54017801b042a060c31b47e986a60d3c2dc84990d0e09a61348e228fcb0d4c1a788e504a61fca39ac353069e21f412987e28e4f13ac00182cd06a60d3c46585b9092a126428c868704d209cc46d83450c3a21e231dc63b033e219231dc4b304b603f406a82cd069a008c1d4863b050e052c04181928c770d4c1a7863b09291c661a9834f1196094c3f4463b86a60d3c12985190fde1fc430a87f2896712cc282c01b06a60d3c12985048967096c07e84b309e62022259ce5901fa2114471858d085610943bd88a903d622f2258c8e10966232a12dc0d5069a0b3438c825a88b70ecc1a983a9069e1cd212dc0fd06a6006c011834f11ba094c03440fd81fa096c258845b059a03541a6863b0e3315342a58d448cc705d40da463b81fa096c25885c1091a035446788e911020a5431d82cd07660e841a683a90a0623b40ba86150c5a06d447882730322242231dc4f71019170644989a711d112c64cf8475052e220425587e284b703f4166825b0b6a396433c899f08ea17044778583096212ac31287e909ee1fc2258c7ed096210bc44c4583893e12943f6425b81fa096c22dc4a1093e23a212dc32b01aa0b3412d845a88eb0a644cf445b869a0d44474897f11a615344c084f715b22b6c4bd425b86561364166834d06a216f4313861d12fe233c47884f70b6e173c12d8853045e2c32213c5b70b9e0cda1b4c8850503128443c40fd81fa109c14083691d1212f2213c427050203f424680d5059a13cc0e3845b0942235c311855d0aa221e222dc281084e05c40e384f301aa116c23a88f5109a0b1c280c99501ed11d622d8281084e05c40e384f301fa0d341a7847511ae210c1638d77000210bc1c2889488eb116c06a855d09e603f41a680230752128c41182cd085e140430c88a088b712341408427038e03542ae855102e2056407e888510f2116c23a45518cc63a04089447581aa13641d983a90b86160c2cc84750e3218ec2a887930cc614aa2a8c83b10e609143b7450191ae128c44f44bd9022))))) (q (q (q (ReplayFast.packedGroup 6 0x219c18a82d31c5503962e282c3023203bc09b86af08a619cc4618945088e107c45840df82ba01b41d8801b005a222447a80df01fa22cc3c3828d029605343ed81050f66030c06780b500ce039415b82d30cb621ac1f785cd0231037e06f88b301fb10a44bb40df8a0a21440368889059a057430080df08c205fc07e812282ff1414471815d0349048e0368889059a057430080df08c20a5410e81b502b2052c3ed83010f0d03f61d983a910ca08740c8852b0ab9037e30d861711e9035621582330b6a0ecc1d8801b005a166c19b85e105a6053406180de81930354217887906ae21c2036c04f059a01b4300861909be260c217842b01aa227c459835711ad01b619580fd0192048c03688f5059a26741a9834f04a612b41434123819203f447a828b0b5a0b34195897f11f6116c2118429050e1e1c46388b301a20f7c074865b0dfe105424987c310d608b41818e4a81fb03241a780fd100a396c06a87f111c612ac47640fd8192013c46b842f113e0d5c21588b281ab035440284fe81ab13bc0bf40c98192057416686230f62035443384df0642176c34f82ae81ab0b3419580fd045a0cac166862309be048c0a487d7060e25fc14480cf01aa19540c585190a3a0a1c0c6820a8317061c166897f06a60d3c24e8287031a062c1058683064a084a091c2cd12fe0d4c1a785b10c6e0a1a06ac2cd0c4605243eb8289057a0c1c26f832b12fe1afc19780d50a3a3dd206ac32b03fa082a064c0c9021a006c01680d51cb2030206ac2f901560b24166862306560d4c1a8897f09be116c14385b10812107c71b87831186219c14480d1045a0c0c072865b07de392c2c3818d0fae082c28e84b2819b0c9c6f640c9821a0b3431186250656013c1a3834f019203544bf84df07fe033445884470b16116c53b8c5114f20a1c1c1848f133a315421183c115ce230c78785c715c103361668623019a107c42688c30f06034433240d581923964215804f069e03546288383085e0b2441e888f04fe3e2421287710d3a224431c80ea81ab0434027834f088e045c45b842f07fe223c1c18c088193032472c810d059a137c1ff810e819b0d341a885a70815032616680c908560222064c6230656213405980fc8113249441f80b30ee5013e166834d01aa02240648123019a083c10a820d130619a402788fb0bce31242158370809f035406482cd042a08340bf834d0112043410780cd076200b430c830910a2235c13f82c50f0e02cc02786990d7a1fcc1978105027a1442106c089042a083c0668123041a0354166834d111a222441d8617110219a42f38c4901661dba10ac0c90b2a083c044810d01aa0ecc1d0834d075217f42fb82ab0ef9083e06684888247022408680cd003600b4060840c819b3964064c089021a083406a82cd07620d3401680c90212090416f820f10ce08b418182bb042a25fc47a866908b6179c14385b10fe602ac122812301de1f5c1938917028a147407e80cd04160a240c681fd1c05085604480c9042a083e16f82a3041d0bb62d08426841f0b7c1668623048200b4044810d07620324084820d01aa25fc22d82870942235c107874685bf09040168089021a0ec40648109041a03541668353069a0b7c4bf8889124e19a422d85e50bce0a1c27987c5064e37b42b3848106d10b7e1068885048203541668421084e167443c84bb09421cd2120c02d011204341d880c902120d3412084890ef90906166820d048222144468615095e2222120c2cd09be0904151c4af09120fea120c2cd09be0224064821584820a8c086834d06a208542cf85830815090606a85fc8193022408680d5059a006c01687c305be137c2ea82ed12d603241fd824085bf0b3410687c301aa22144468615111217f416f87fe89e7216407781190d5e19cc4a243ff876200b41ff44df89e6188c30e88fa895f035410682cd0bfa0bbc257861d0ffd12be11985a1084e0bbc40c4489811204342c14421869a000c58b88810a92036a1fdc2cd0c3a0fea206c089021a0ec401687f307ff1f0c08443fb81120d343be80d50bfa022408683b1005a042415382df1bf220621b8c8b70172215217cc10d003600b406142ed8b42175416d85f885470bbc4084215821a006c01680c90429090606a85fd0112043400d802d0bee1684064821505be204210ac34d021a0ec401681090ef9083e1a9834d0ea905fe1a9834d0b7d05762178976811302240ae820d02fe222406a85fd05e61ffa0bfc20d01aa0b341a6817f090a21e443f85e70cd2220424f84b70e6905fe0bf82cd01aa178c106897f110a1854446845b10fa12bc34181af0abd05fe1a680d506a616fc16680d5069a083c3ac8e59005e006c0bf82a30305083e16680d5069a1d6472c820d110203541a6802f003615140e089ab0305057604480d5059a0d3401183a9042a1d6412082ed041e05740e08e330292020c206420f84820d3416680d50c46178c106897f0cd2179c17c8e330c62083c5e9858500fa05243eb42f9859a03541a685e3041a25fc33485e70c4613cc12286d282bb0d3416680d508420fec3128353069e0be41b888cf1092109445f815d0fda10bc44c825307fd108667085e719b90ffe1b688dc87f70d341a78d9f0bce366a1b8c3710036008c71e437181aa0a8e10c855e84830b3431280d5069a0a8c12082f9101a) (q (ReplayFast.packedGroup 6 0x86e4608d4a842b02345c242058072344a101ccc518ce332c59d8c1283eb17043f588dd098223820cdc3b3003600a401183a9005a0d3c0cd81970a41022604487ed04062202044c205040e1f8a036c865011201b205cc1f504a602e20fac353069e23a40c6c2530269037e05c80de826b02e411688dc81bf08cc46e40b9843612c2036c13511da0d3c1a980b9042a147c471818d01be01b4103888903ea0a541d483b31e7e11d416686791dda15245dc4215817204d41d483b301be06441a9834f042901b606f8135017206441d9835307520d3c036821589321482036c0b9064a063406d813507520ecc06f8f3f032201b414a81ed84be07b20bac17d1b51037e05c8353069e1cbc471813511da037c0ba81f481bf02e41a9834f0e5e238c09a821511d902e605c80de846723a4116c4a1119d086e24f84a711a5085624f88d683eb129c47a407d80fa2eea05cc0b9063601b20ecc1d91766075c5d041d983b207d2109cd63041f022c5f7420d811a2eea105cd6303ea2eca0fdc353069e1a520fac1db1a1107ce1298524834b02345d840b9826a0ea41d980b90a4a184a09ac06d01be25dc044818d003600b42148245029a052c09a87b307fe030c3ed88310f860694435414580460ea452a81450322387a06fc08901be23ea0c6c865031a0874036c08900da22220c6c86507660e841a9834d069e094c0fd818d035e07cc47184b111c21dec31081f483e7129c04488f4831b21940d7886502ea013c0fd83b3074213f41a7835304a6067c0f98009003105d61d983a106a60d340c6859702ea17fa0fdc08911d907d62428487051a140c2d28217108a21f4163826083e712a425f84b511c2063438c41dd9b4a02345e9418d8b2e0d4c1a68486831700ec2864187846e270a06ec61f01b905fe01c835c826f16541c64123863607ca044c5e30111046611983b8810b10d404240e5806a090a071c3910b450376296868e81ab04542f740d1870e2a72066c835072d03263f3875281730d4c1a78252816b10ac43980c9009d02260368089019a109443a842b10e61dbc1ef858b059a396441d828301d602dc32e80b50d3217ac20140b581c60ff2044c0cd01be006c016842b029a034c06180d1068202d4044857b0e3502d621580df01aa22dc3db8855088e02e42f8408986820ce415b814d005a10ac1d8814b020a034c14b85b500461094070827b030e39cc05a8e59011102d6016842b0036030c3b5885b0f3602d42238714811300b400d80c30762041404487bf0ed21e5c41f80ef016a24ca044c22d005a006c06180e5011217c422387730f8e228c14180cf12760c3406e40e5845a1e843c6875f0f460c3414180cf0df203762d98e0481a30534016801b01860ec40a581050b6a008c03387b706361e4c21281f901c2036c38040cd8232034406680dd059a18843bf821b0ec5037616680d1019a07e406d81190c42052c09180e501ba033c3e94123805a008c19d83430036061c07484610b6e09ec07084230c0d03a610e886481cb046414680d1019a0d0416686210b5a052c06e84610fa605341ff82b11322218c077822d0b920b0c1868a4c81bb008c06880cd0036087403440cd81a20b3408c80df00da0d4c1a6897f111a037412d80cd0a32154c2b3828709020a0206ec06d02320b343b780dd10b208b414680df111a03440fc85ad0f8a033c18680e503160c34067822d051a16b4131863901d103964bf85090a3a1464105828700fa3d4206ec0df00da1f0c44640d181be01b4072888d0f860b3408c806d01ca037c446897f0b5a0d3c42c822d0246096c06e851d0a3221d43b7820b050e0344146830b031a18f2091c06d01ca216408c87c502461dba074c28d01d1048e067828d0b5a3974067830d045a037c036888d059a25fc725818b0a3a14641058311050d039608c812301ca16b406f82cd069a052c0a6878d0f6e26443cd875f061a2be409a822d051a033c28485190f2a1ea403e818d0d2607ec25087910f1e1e9c27781750909039606f83b1005a052c0a6810501ca1eda091c0df0246052c086802d0762041418a8137056a176c40c4137862a1f62091c2cd0232188406f812310c621b40a5831b0f821dac1468135103e2be428c885f0ff6242c41b822b059602cc1888697127504d618d80d30036008c28e81f5032201a2091c02d021a0ec40848137058608b408c85ad01be008c091814b0fbe1e2418680ef0b0e0a3406786af0d5618bc33b8187026a01f43f488328247046418d890b0586006c0868023005a052c06980c1024605fc0d287bf0ec20a14059893b0d3a18e40ee87cb084601aa0d2c0ef00fa043c5a941238036008c091417f821a006c01680c10f7a1d9440d80ef01662d4c0458c02826f0b0c11681190b5a037c011881902960c6c3dd8763061a03bc2c3828d019e1ab435786550cee061c09a843d00fa1fd2091c70300d1046606f806d110a23e418d81230232242c408411980da22140a6806d110a0d0406f88f9059a0d343d881190296034c1ff87d70562219c07782c316e601f43a789a51051048e426806d02462212072c31b1ce5037e03682cd02ba037c30a888501ca2134091c14b029a1f5c3c187e50f6103960ae806d059a037c30a80e51109046610d881081cb0b3430a83b1005a052c0a687d7020a1e0c3d880cf01ca) (ReplayFast.packedGroup 6 0x2fa45b081a11d4a191c33e82a308ce1d12044c0a1008a0ef41a5805301160c446648d5d023a063c00081ef012e31ec09383911d4e23f41b180891a12247c05688d8812f047404580530696025c46c8d0883df022c6ae8311023a028402283bd06fe0d8c1f88d5f086a213a0c7c08b1aba0c4408e8cc9014208f470d86470cfa3a9c151819f03dd02860c98357000228dc11983590142063c5c68be906e22de20c7c0010142022c6648d5d06e231ea050c12b008201dc05086110f5e1d5c0c781b486e30e0c1b4c47106b7045c102435986b22fa435d8b6086b30c440458cc9111635721abc359171a0d5c5f44359811633246ae835788e20e0c2be4353870608141a8c10f06222c621a7c11b1b090d3627d81cd1cc50d1e0a9818a866f187449c432f97662e845bc8001053e1b8408a81fd0d690c961c08680821302445b88bb502121ed218dcc55193e1d6c6e5409980a60d2c36a83310c5602644b643178002369466d8c930aea34640908e1b122a18fa04cc4d101310c460458c32861b0fe45b0430b806e00d460c4309821e045460540b5827a02d2181c0a1024a3b9a167c121059d0be672c843085db071c12688e685d72fa42be8bd085cb110c23183ed0061028e05180a108850b7e03b80a1006102e60e680b90bf50b5e0518ef485a7118c01883ed01510b460d784da859b04545bd42cb849a04ac79e42c596ce04745f942c3880e03120b3c3330ade059a159c12b090609341fb416786660f640b385730822110a158c1c30aa6134c06481af0aca15bc79f87490bf6105a0cec07d033a14a2157c24d02563cf4062802b07e20d6424142ab89aa1192151c3bd0ac10a2e0048b94850f04f43a6428583ca1aa413d409f813e10a4303426b8c1609aa140c009172109fe0048b8e82b707e40ad88d484f30714796414382862d02138c121148d099661d8c3704523092131c0091725096e265815c84af00245aa42539646148a122cb8900123312120cbd70012352a11bc0171e11027e04f8c0f04f508ae11e85eb05a108461c38e1c83eb0e4402281f483f7154c0fd418d80a606320fdc1c50be63c520fac4070f7201c44c28177018d02961c889851039000e00180a483e7000c27340d9800603620c7c003031d059e00181668233000c08c41ed800628d20e6c0031e3d02fe00180be82f3000c0bc41bb80060eea0b9c00302e500c600180308337010c75b86a0832f0c7c0bf4191814e214a0c6c1db099a25520c4c4710af905762a18df0828b1dd43374135886a156a091c15f094a2172089c19f02c104261c08b3a81fb0fe422540eb8bbe0aca074c00d0739037e01d823d0375030601f835a817315ac22140b5824a0622044c5a70522095a03ec19511d501b632b8a5c80cf35240be8bb6809f0a440bb8798805f165c2028366805b00d40878078805301741ea838f06ed008e0048d4280371c1c365844d1dc210d460e4003805e00a400182cd00da006c4bb842f085222c430e88b7084e167473c85190181006e4bb802f085e108c00d828905161e0a00dc02f00520b34036801b0046167401688d30eee22ec115861d01d6236c32d8dfb129e1f3c413845b0622232a011c02f00520b340368353069a008c30e86d111a500b62ce85a11085008e014800300da109c01688da803700bc0148003059a01b41a9801b00460d3c0348253009e019c30e84a111ca0bb4422404f809e11c403e84a11186252c3c1407d917a252c3bd4067805201b4426881105de2312017c029005e02d40368353069a019c2ce86d080cf22141b4887909761cd2016c02900da0d4c3754029805e02e4440806d02ba02e4474807d059a00bc00d8029004600b41a7861d11e2109c132827101b6065c0fc808900ce198c06f407d86a60d3c2b6859d031a01f205cc15d059a00bc0368353069e15344c080db084e01f42ce80b8818322c445484a1114d019e103880c805f03a4060814d005a0ec418a81090046006c017806b0852006c01687a10186019a074c0e9018301b417482e500360534017834d06a200b40608727100503a6074801b00461e141a240e9805e01b4074811301fa1d9c45b41138c020b34017806d069a0d44011815d0c76167c20580d388523d9203ec35306a207d41cc85b900fa1674720407d86a60d3c0cd8494805f0ecc1a983a9069e0b34432802f00fa034c10881f281a70c5c14a806d0762008c016834505d60b5c08480d303221c0c21e8141028a1c6c0cd40d387520ecc1a9834f03e501f603e80d30b7a07ec0368123130e0ba40e684f70269034e2de806d0246085c4c3407d80da01f410b8e89102101f6036807d05d22044744806c80fb07ec0368123052a008c1d48ef3068a387c18c8e8911d2238447c882d0fae142c100807c805f01b44328353069e094c00181ed084e00bc08980d30e0500be036886503da087414a83f1005e006c122823704820b9417482790fb909162758556848321940f683f1048208de10e802f003600b41228237030639a40a680c2846f399c03641ed80da0874017801b0aca16742d0823703da09041228e670305091610e8243852a39fa120c21d000601b4343855683db08741a9834f04a6000c14a83a90aa2044c19c819103d908de036859d1d120d4c1a782531d020ba425e880884673d3c51c808d15c908b66a884911ac5))) (q (ReplayFast.packedGroup 6 0xec1588193007202440468bb5070a0f0407b812100f2190437780a081bf0fe401e8eee813f3acc01d40899a8a332432c8d08807700ec06f809f011201841ec8287105604bc0e4818503f63064635875b19d907ee1ec882b025e0a1c0f381ef03420dc40878d8483df324c6d3875b188d079e63d8d5f0eb630ca0c2c03b00c2022406f81c907b220ac0978287070a06140488c1318ce1d6c6664185812200ec030808901be06140e4c8af13d62c040da418580760f64415812f050e027c0448157030a063e238810f0409061660182dd022e1c520abcc2f18ee1d6c6a440df80760f6402b8e1f03a621041438e2b013e022403081c9030a00040c580df115e27ac0cf81b505220a541bf8913021a063c65c8cdb02ae31aa0c7ce1b0c8e19f40c782dd1a31063e01b86e11e1611c464940df80020c242d5818f03de037c3708cb881bf037c6c28d1883173514684815718f50616044803b07b2015c70f81d3105604bc42082871c56027c030807b030a22bc4f5819f036a0a4414a837f0122072407b8913021a062c122803903f5062e70d86470cfa062c16e8d04831700dc3708f0b08e231da0c2c3d900ae387c0e9809101ee16ac0c2810f03f625940f3864707361a34710818b1a0907ee65986e118cd079e34d8c7703170e0416e418581ee30bc6098c030702045416e409f9dae00ea044c03b00c221041ec836b0aa6079c3b68f07093215dc6f6407d858e27ba02ac6f7142100ee1b5808903f2154c06d803b00fa015404f81c504f21f540f281e1033e0e7404c409f824a027c1bf8071033e02ec1c18316813f0494000809f17a22e3423882ea824b010409283030366061204fc001062e1b1401c82dd031501f601d808903f2036c2a984d300aa01f40e2827903ca078410480998256010404f407d80aa0f0401d8089011a0e1403e8185021a02640fd415780721b8204cc157013107ee5e982dd171d02665ea82dd050101f61c2819f013201040d9830302be067c1e0815700f9057e090811716e5055e21a815705ba2e1c5328b9682af2f6c0568bbe81332f4c5c78659174501f65ea82810cb22e9202ac691007702240fc80db06d6154c2698055077a00ec0e2827903f61f54766874303ca07840d9807d0bc6055c6f68521075e057c04c8b2d14ea08fc5994099811207e406d80550aa600ec13c83bd03f6071476687d503660dac0f0815709a601f40f28ded0a420ebc0af87430bc602640468a5114a608fe21a886882bf079402283951dea1b340538030813302340af403b80aa01141de808903f2036c1b58099047e0e4415180bd06c6119c5168a51147e0fc401d811d00d908fe1b5815f944a02f204cc08d013105160a9823d0076051205ec045077a154c1c88ea70546056c1b1807d08ee02f204cc05504b20dac044800101322e345b0823d04d608fa091c04d1d7d026602a808902460964000826b077a01141b58553061602641c882a306c611dc0af409980020dac04c823d047f154c1c88ea7054626f403e880512b502660768053079a00042a98a6f14e630a462b815318aa048403c863f02c61b54198896d099e103c04c8391047e26f2135c045077a154c1b5837f06c60d9423b826b02be00ec142415f808a07e406d815e850b046c02283bd06fe0d94233836307e201b205ec0bd1d8d048e044805500020c941858123031732e404d8c6a824700040c58123050909661de82590b4e11ec4b9412392ca048c31f81531bee31cc3bc8d26850b0c2c605809b1851062e1858045077a07e406d836b0aa60dfc1b1836507e2119c23b826b00da057e554815e80db08f44b2818b00da190a135c04503f2036c53a815f8c0e3b1c0ce80bd83ca09aa02ac08903f2036c2a9834700aa07143ea819f01760f041c28553038a1f540d98279068207e405e824516aa28b413f8b3b03462db205ec553038a1f540d9819f04f20d040af8659017a28cc0d1c1270509057e5ae8bd31d4a1904377844517b502f632c8ba316ae2cec5b740bb97422f441ac8b8c80ab0d1c04481f9069e0e142d58055048a2d543408b8e80ab0e141e0839707422efc5ce811b12ca08f40a986470c7e190c320818b0cfa1b5432b86ef02be068c25b84a506e60dbc0038055017a02ec012865b0dfe2c0c38743a1872e0b74340811b17890e5e5ae8b5b08e215f45b1434f80022f445c6834f16c10d1e04481f901b6154c2698347038a0d0413c87d5033e06cc1cb8127050a08262b2857104123cfa1cecaa9161e10ec32c8ac8850b07841424397872e02341ccc10f06e10e5e029808d06e20e5c6358cdb127a33aa1cbc34b072e324c04e8d18872f0e0c32c8c73167634921b8cc19188e30a41acc3830cb10d1e1a3808d06af000408d863500010d1e046818f068e336c1c1868119d50d1e0c7834700020b7468c8153024708f401d80790316191c31f867d0daa048a1a3c001047a00ec1bf83831a3201c40a9819f02be19f43238964864b0c2400041ef98d6324c6398471068d063e60c8d85188d02b62f5887b0889022605683bd01120234048818f1b122d620c7c089012202b40468bb5023a0e141e08bb7086a01141de839106c60fc44ae855a815b02240c98381078202340488b8510ee389437880a1888a07a204bc08d01222d641928bb4811302841de8d8901420c2c0448bb3171a) (q (ReplayFast.packedGroup 6 0x59e15284f102cd0a961ec84d9007608fc14d803309a60a92154c0431cb20a9e39f8068854b3cfc199429b845e2c92070ca0113a6188c4ff40c98832038204cc033019208fc01d809906662b7c0488b26849f010c75c4099819208fc04c4235865a08d206cc3eb01b10926216804a819300cc26985530386105c79f80c883670e3412440d981b2107209dc1e90d1225a208cc043038e28bc03b81270276093c0b5843f02320a9c09f81068277049c02181c7145e060c17f82f5005617d415381b302762a42148c04300dd0a1e08787b480df01741c7806e84d717cc15482f6848f06c4123833f05350926402822680ab0d0402a423f92c600ca11ac9cb13720b044ec420786522a42050c0a11a89080e367891b12460af448e420186fa108c1bc41fd871e3d720afc08d02be0b3206bc5bb01ad07be0f7896703fa25f20f7c207040225820f3c1e7105e271415c89cc83cf275c25089d4837b1b1400041b3887e0412013c4f5008639bc0e6802702f5037633881bd0cd6037431089de83430bf417d828f1c7d055e238823e8283385470d40bd822e31fa04ac2830b11018611d89c0807f0b5c152403380c200fc01983d9012a0a1c4158c6b19da04bc3ad8e5518310256030803f0066025405e83d9050e20ac09781411a4a0c6c0d98c8e828306840a089eb06fe196416e811718e5050623883b7181630a408b81530e7502f6019803f00c20f64143882b1e5204bc72a81ee812b00241ec8287105604bc72a81e680c300fc01d8ce7006600dc6dd8b27164a015c1ec828710563bb470f8c9d036e348409781d3022e1a6c3708079189e000431f812b1bee02543d7403f807600cc01f80910012331c143864b198a0e1c0048e55040500fe0308033007e0e3c1ec8f5d091a0024038819f006e11c41c38125098901860488033007e02f402b800907b23ca4041812f1caa055a01fc0bd006600ec0a0803f012201820d9c37f13d5018602b83d91c3e074c415812f00c200246aa8c791a0e1d6c3708c31039203da0a0c03709b208bc048805707b2387c0e9882b02820184004807509a6350c63c8adf1a0e0ef40228edf0dc23bb417282d301ee07342ef8249067e08d205ec2870065026e02082de813300ec0fd409781162d82019c09900ba0e3c3a8841b07aa0dd404d8033017a025c72a826b036635746af8c33050b11c421a811d047f0f8c38480fc812f07e406d8096817b00cc04c805d071e1d4420d83d506ea026c05e8b0d0326025e2a981c5012e1f52019c099013602f4000803303260a440508e55036711c4045818597d20edc5b04033800201741c7875108360f541ba84d303f2154c03880db08ae3d944c2819f036608fc39e8033072a0cec09f8f07029e0c84086810b0866061403c86470c8619f47128285052333ac6798a6519d90a16238864906be34941fc8c28830b36946d68185188d09ae1358b8c812f025c39e426b811633220f0c03f031311c41c387a512bd026e26c822f0132017405e8189011a026c1c7819301223d945da8bb716b20e1c0d1c11d01bd026e04c83d500ba134c2a981c50faa3cfc04d41898132078404681a304d639540c4426b89b208bc2698553047f0f5479f805d071e39540388751025a06cc20d873d072a0cec2938327029d078604c81a3011a395411f818983c20e1c0c4423f80ba0e3c3a8841b07aa0dd472a803909b208bc269855300e226140d9873d072a0cec09f8527029e0c84086810b00f210cc32186451c4a384c11f80fd04222e3a11fc21116a907860488bb483131a045aa818916b5068e04c80bd1caa02345e98bbf17aa2d745ed8435030b17ac43441258a9e257204dc0970e7a0e3c20d8750813300ec0fd803b01320614593409983f2036c2a980bd0076068c6738bdd1b7634846cc8471076e313c04d81c504f2025c0f080988137339c23883b7189e00dc00081250242026c64e41a383f2036c2a980bd007608fc0e282790faa025c0f081b3034609ac6748cd918d20e1c59d8099182d09ae2a981c50faa067c0468b9f179e0e1c32c423f807608fc01d80bd014602345e08bcf070e06220d1c341034508fe0468b8a817b00ec05e864b03f707ec42b8d5083f702440d240bd8c9607ec0aa803b164e02f20fdc1550aa600ec26981fb1e7e192c05e420987860f1c5f041fb87aa02f40c2c08d1489028e0468bde813f01141c884011169011e023824d02563cea04bc1e50676088a01dc03b013e025c0c2807507b2210414381ed00ae20ac1998e1f025e15bc5878b33151e2b240e982b500721d6c3708a750002093409582cb038e0acc17e80a303e5045608a809a830b025c04f803b0562064c0c28be9070608240fd868116c107ee09482b303f62de2104c09f00760ac40c98097030a0e0c5f480390086000409080790d0218fc3218b611bee38945d0833d07e21e2c5bc832f1136003a0c2c09f00760ac40c98097011635741c1818500021aec1888129056631ec0fdc46706b5037e21a80de830b00ec1588097011602866ae81e914ca357a04bc09f0076025c1ec84d9045e0ccc02b8e1f03a6134c79f8385050e00240b384ed01222b6c5768a8515762ba401c86b3086a045c3708eef14d603dc1f882ec812f027c048808d0076010c1c282b1176a064c0508097049a04ac4e080c516e20fc425c40a1813e) (ReplayFast.packedGroup 6 0x3fc08f81b4802f005c4c2806908ae0dfc0cf81fb0112022c05d403d8066000c01381250062012c57c814d041e08cc19f83390d9a064c048807d0296053417182d5007a1ed457f8f64807b00cc01e810f01c2040c1d183b5002e261427e845706fe119c36386c280fb000c018804b004e00cc57c8125132e266c032c6151331012e013803301ba184c306827304ce15dc3168497036a0c12018c003004e064c019812504663964018804b071a0a5c4a3833905ce0b542cb86cd018a02a4217814b019201c44c281fb033e040c08483990afe0dc2025c03303e205b40c98125009610bc0388805053206d4054819500b608040fd806501a20e040ec406593de274430c89f0809726cc4da8619134500c672c83a50c5a165c73e838d04ce1d72013c033038a0d041d2862d0c1a03742cb81b2803b012c46485d11d69000e03e813b000600c40f3807d0066010c04c801d056609a401384570316126c09281710459009e1598043006607fc22b83db014d007600180310066009c0bb824d1cc622ac2e9801d00ba0f6c0f94027806600c427b80030086115c03283db0336009a04cc0030062079c03e803303e2010c73c80a1046614040ff8457024a0f6c0cc818b0362029c2d080f51cc60d340b585d3150202e404c815f037902e605f814906521b32053c1990086270405384e909f602e40dd40a791ce3c74069406b923225bc15f8974800700c40bd818b035206c403e815900663acc09280031cee05340358a9b068a1c9c18c8501014e0d5c08d80910f69029e47f8911125e0c04490406b808601f40e383391e3a060c035802b0296108c1198c52800700cc018817b0316010c22b8821047e01f409281b103ce07c473c80a70d0a000a053c233035206c40a78099014e38ec08840a78466071c08c81ef050d000e01980311cf23acc03e8193046605ec0c5804308ae208411f83db0d8e04940ff81a9036207c40868149014e04b406f84e909f605a40dd80030202081a06fc0431e3a07bc03587b506fe088406f422d9326265c250898e81bf357406f8d5e84430f7437786cb1dc2082e0468bb4814f071c2fa85f305c23c742c08329014e09ea0c5c043006607fc22b83db049e0ae40c5417b82f6019601884f503ce010c03e8033046607fc22b83db03e6073442983e907da0f94218806502f105ee019807d024a00c427b81f10086082c73b8eb702f5082e23e8479006213dc0f3804300fa00cc73c823303de07fc22b87b500d20f6c010819903e605ec21f82f1021e02620f3c1e71d120aa20f3c04309ee201441c8e5903cd07f64cb861d12f90496092820a833313d40e68e6e814304ac0e385f301420aca0b7ca2119490386093810680fb070c021803301c201f207ac5d505b617ea070c33b035e1b0453f8220819727444f6861d13e1028612680f51e7a03144e082b507ce09dc4294099926a0cdc494408f94ca375203ec1c31ce900c6019807d12c600c40cc8269093608fc047847f077a012c27e84d704663b1a047c03112c601f40cc826900660cd424d81fb0a0204ec0508033006201f40cc826912c6032c09d8501046607ec24d823f15f21b1c1c2812501c207f40a6814b045a10a4129826909360cac182819f02e2252404785a9062a05bc04c422d870a065c0c941fd83fa1bf446f814d041f026449a41fd80860a5414781e791062852065c26900660cd424d832b0d8e16f472c838d019611f40fd85010276062c0cf81e7014302842a6820f03b212444d741e7870a023e09283dd0dea18cc37484c70c5212442f58b29011e2fd20ccc07d038600cc19d81af1cf60884085c19903ed03864f689f10c2a27ba03ec963006200cc08581c300fa038423f83bd09fa175c06e813a81c3070c01983db0a0204ec06e879f0c263b4c2eb860d04e6176424d81bb09f203840b8830481c30384050854d046903862a581e701c101f60e18033019607ec0c985010276396421781fd070601f4105c5370a9a358a0fec385024a01f64e8807d1379062e02182a68217258c0188033074a279c23f8e7503fa184c76983271eea064c28081ef03d2042c0278970821711fc02180330d8e01a400f810b00e20dfc0cb820b0315065e233854b032e0f720fece7503fa03740f4803303e207ba0fec3a5100a3964021817b004238f20b7c111087e041a0b6c6130c1a099c2b38e7c8197092406540c9884a10bc1bb40a9873e0eb2018c031019208ca018c031067202a4548804700620ce40e381fd019202a45488043074a05b4001847f08ce07ec0c983530213023408440a980620cfc19c86cd102d00c60e380c9074a11f401980310b8605dc0d482f71da6037418e82608063071c0fe80c9008600cc36383a508fa11fc233824704ea099c0f88e7d0336098406e879f1da6183405882f70af2049c0b780a9006201340fd819303de1ed4333803d06ba1b2471286d50de20dcc222822c848f010c14182470ead0a0e0e38043074a11f473e8eb71ebd09860f781e883fb071c1d28479082e00cc148872d03f903260e383411ce9029e05380c881b3005c06c41ed83da0cca017c391005d08fe23c82aa84130a2413041678a761562073c28301cd02662de8674807708246de83d117b900ce01984d9007608fc14d809902ce00ec11f81fb056200ca15cc1c706990a962b485770bf5)))) (q (q (ReplayFast.packedGroup 6 0x9e402f8d2703a6296467640638026006c0198063012226dc043808100fa02840048d66814303540048c7e8103377c65685eb1441018e048801b0026018c03ec0091a15018e03e83c500c6006c0098033099a02040438349007202f40e2834104f202847ba899b099a0f1430280b8817b359c3e68c7e81730adc05e810f0172240c1448e48817b00e403d809902a601e432386410d1a1bbc0dc83dd017a074c1c081c512a2355205ec9190292240c49f828902710286050897d0173071405e8d66814300e41a4897d00f2071431f87391acd02661408ccc810f00246a4408180fa0f14031801b002602e46b38d4918fe0d2421b8c051e1d01f6009801b00ab00cc02a40638026006c019853d00ab00246b7401380aa004c29f807d0c06006c0198063010e00041968a65010202643098ed315f2183473c8267016a159c12a8234813307e401989db04d234940fc81d715fa26d2040c087000229941a480f501023492043c3490a7e180c0198099027a049c0508d25086a021c769860d0bb20382043cd25027a021c08e8c2907260eac41540a18a7e0f3c301803303ae02040508433086a33ac08381c71da6266a04cc34901ea0204692853f0c0600cc63981170196021e49c812b017e30a2040c53f079e13340eb80de80c701f46d2807d0036015400984351a32018c6cc853f099a075c187878080c70f5c031853f0c061334389401380fa02e46a283491aba015401c8013000214c4684401380fa026405c8d5d01a6015400d8d09086a35146a883cf0c06133433f830f0d921c44395845508b22334289836d025e074c0d1833d02fe021c0408c3307e2119c00f80130d623b4207ac1b70872327a06fcb05077d0266069807d00aa180c00d806307ae02646ae84350e261334684409980c6180c019874b0c26037c04c800081bf07144cd40d38a6e015203ec09100f9026635289510e6e24e40a589db05920aec4cd8a0d0526273a03ec07d03c201f402a853d0c06006c01980091a8e032c48780c91272026407b814104e1032608e8117185e0e2c63b40bb88521e2a04cc2b7024e05240a68c771286276c1838131013101f605d801b00aa01f40698009199603dc13880c91c26304c37989eb06fe2292069c03300360154301853d017203dc53280cb0086015c77e806910422ca450340cb8c263dd40a1407d80fa02ec02a801b0066002466580c9182622bc72a81c91042331c13986130ca503261c385ca816309bc4cd407d838e02ec02a853d09b208bc301801b0066002403e812b0162266a03ec34900fa2f3461a837f114a0994376407d80ae28540218bcd1dfa0dfc034848b0b9606a4574807d1aa502ee00d807b048a015426c822f003600cc053c00915b6015c50a80431dfa01a44108d43035201f632987f91eea2d0202ac0a700fa000401980551b5501f60538033003601f405d8cf11b56373c21a80bf18b627ac1bf8c8f1a5502fe08e8ea51c2a03f205dc0a70066006c6d58dcf180a068c62d824d02562bfc4f540a7812201f600d803300fa00246b1405f84f2078c0ef81c50682089c03a825d034e097c02f8ed1082e05e42f9819080fb006c053807c8173002400d407d806601f40048d6914ca03da053c01b0066029c0f0807c814f006c01980a7001235a46688043179a3bf41bf8d5912be1acc3778c3b0d960aba053c03300fb00246a6401b80fa029c00d8d5f015b022c5f540a780fa006c0568603079e029c29f80b9017607640508ba08177022c05340a1899a02847ad40b9811629240018b8c814f02b403e801b01b6000c6648bb3079e180c0198d09024a029a056c07d003600cc109407d803601f404880a9811a2eda03ec09100fa006c01b808d03122eba04cc2891cc101f600d84d9045e000c04680911709012e11e89651be6058200dc07d03f2036c001801b19da372c6d384710096000409082dd076e0e0c62b8e551b79006e03e81f901b6000c04c801b0c060f3c025800114ca2fa467585371a4a029e26681db0496028639985128037026403e81f901b6000c0198dcf14ca006c000409980fa07e406d80031b4a336c0258089811e000203ec1f901b6000c019808d00fa2f541408bfb0072028203ec08d03f2036c00180330112012c03e8039013206245c7409980720f0c21a809901430e1c108831f114902665c38121070e02b203ec08d00fa07745df808f806e2872025c1f901b6000c019801b838a0d0413c87d51eea005c025819f0356178c00d408997b207845ca4055811e373a00dc1d303ee0c8c4a6814f021a049c00d808900aa14dc04c8471014e02841e98184814f349461481b702ad028632c8c99095a265a04ccced171a33ac6358133183102266d38bd1188e03c4649401b8a9602241c380cb071e1b1c1ee86ef0dda1b2c36a8a97003633e467483a7171d02260ee808d10462dd203ec08d048901560b78dce8097071400b8e890fa9005e0198017004e012c19f833904661b3475f404b8066005c0138003007b0114019803101ba184c1398267036a3a9a018c42b085e22d2013c3bd038a0d041d2826f0a0611ec06e84d71cfa39641338054802f000c019802704660494018804b15f20cfc19c86cd029a052c107803d06720cfc03e82e305aa005c081892b06a101f61d289e70c5a005c08282b505fa06842d280411156) (q (ReplayFast.packedGroup 6 0xbcc177802b1259009600d8ed7007a0092033c391008a101c09582c30f72030c11d8467022608da032c0010bd2019201ec01b0c96000c2a485e700ca00f40338127036e21a2033c0ab00363a9c0328ed70112072c3e881ee807b000c2a4801b0bce019476b803d012e00761c88045080e04ac06180c5003a0be2032c1d100d5017e23680828037017c10d805f0102019400d808d15b603cc0018baf03da019c0538d4c8103017c04040838a8e179c38f84448103006c04688f300720b642658b9880cb017c032801b0006151c0468baf00ce33142368d470192183a032c05f11e6006c001808d170a11cc2a3848500c901ae2fe899880bf024400dc05f1ac2351400d8003186635742a083f9008304742f38ea501ca19141cd84128037017c00180811a8a35842a08d5d025601042f3845700d635446648129003631ea040c05f0082351422b8d511ac2000401c8d5d02421142035c473157a138c1bf8721130a389461580c280bf022c02f817517d9017e045809b0006152402f804108ae01aa02fc00300be02040be8da5188e324c2f3851a81032f445f48b6116f22c6404085e7086e113c752405f8006049c02f817d1b4a311c04a884680bf017c5e8406b8006020c04f817d1b4a324c6cc8da70bce045c03584e0813f2f445f48b790bce2882041c38b0f1604a45e88be917d60fc40418b8c8137000c000832d0a92022c00180010bfa027c1ab809b0379027e2f489d9029a24da04dc38b17d62f445328be8812b179c044c08905d239dc4818919016625ba044c90d133224dc05982e31389020e239844880eb0f4c1e58bdc80af00946ae401b822e14d2001c0031dae04ea001c1e90006006c048838f1b5a374462e89690e6e2f3409e812f19e603e4653401b9caa000e344801b03d236b401c8b43168a375c6d68dc3006637741c1853b092203046798043000601d402b80cb142a01a40cf88210352131450387f908ce25040418ed108a605cc0b480d913ed021e7708ec11b6902061868be88037006c0f4406d82560292031c5b906f500c62978608803700c400d8f6302fa2ee400dc09100da018c00d817d01162fa40fd83c902fa1b8c198406d806236b2035c33109963462031c09100c501960e5898e80c700c400d805d12c6018c0be808b171a2fa423981851eca22ac1bf819f156608140a8811701362de2031cda50326336c1eb8737006e10440978c93022e1d6c03c8c470c8e18fc457867d1bee067c79b846d1d45017e23581848063024401840558256207201fced7177100f60e5880a80633b5c4b4402b816626f2013c11b00d900960458be8803b00ac06c401b80360074012808d00cd009600d801d1dae02a200ec0910037357c00d8d5f1dae02b200dcda702fa02b200bc01b00160ef41aa8033004e180c00b8e79003a049402282a3072211dc23d836313e2243c215841f141627e414680250cc21b7c1c4823906d6067200ec00b002e00740228457010d007600580170066009c2fa805f04f1005e00b801d0079005e00e800b1dae28dc00b401d804e002c1de80330062180c29b801d1336018c06e402780163acc00d80331b9e33c421a8027011e00042f18033167e2cf42f9886918b60124203812b007e2072013c00b1d6600cc00d8cf11b9e009c01e8033167a0152013c01b001600cc01380888037019400d8080803b180c00e806b06d61174329408180161364117864b0102021e01981ff05463b5c1ed8198810317cc76b823300fb027c77a82a280cb006c032803c8027002c1de803301ba1e7c3098013019609cc13383db000606d474e403d80163acc01e82431d4d019626c822f00ab002c76b80168037006c301853d006601540328e79001601f450582a51d6602040a5814d104a250c49c890f138e033c04a82bf04fa273a040c6030a7a01f450580330102280c2508a071e461cb41124081806611ec27b82270e5a0e4411c407d877a3a2409b822709ee01aa032c03300ca00c657c816d00610196506800b077a3acc03280dd0686052c0a68943041e243c0678665138e1e6475d874104a101961aa8e59085610944e3890f13ea27e42c681ea803b05b472c842b084a271c48789f501ce27e200dc54b0016015400d8065003901ae215842f06c1019627b82a28063002c1de803300610076005854b00aa006c00e8063842e3a9a00ec03300160ef400e80318f3e0374009800900c9007600580450061006e005803300c600740ff82a300c60ef423d81b3033239bc00d83ab0baa052c0a68825020e25d4035893f123203bc64640658c960f6a031c3bd074a11ec0d9899700ca02c202fc2a30722379c11c405586820714113800b0066152c1de80271d12006e0fe80b08027175c30685d90375002e009801b001601546d38dcb0072017c4db81210012357c19680790c8e1adc167829d016a315c340822b06fe2f34676405f9b9600cc6ea813d0d4e349c6af841107560e4c0708c57053a3a946ff8e4e80ab006c009800b00be0154004806280ab024409e80550e6e00246aa841107020eac2e58393186d018e0488d6680bf0244043400b8026006c0318da71b9632840db8dcb001626dc0198dd501aa349a005cdcb069200e469380331baa045c02f8d5f099a01e4323863f0d1a37dc3518e090d8e002c59a8f3680bf00cc6ea8b331662) (ReplayFast.packedGroup 6 0x14001800b011a00240198bd9070e136402083c1001e010c0d781c300d2221c0cb8c00801f002c046800909b201041e0800500662f641c38039172a084471286f1088a3002005c0250122002c00783870086002400181af038601a4443846713d205fa007c00b000a02345d781af00860f144f2806f00d20dfc007804d00462f6a005c02f00160e1c02e838f0a7202347b28071033e00fc32c801f1749002e017808d000a2ebc1228037000a02345ea8bd300ba0e3c29c83c500123d940388b5d033e2e742668bdb1d4a002c30186470c7e086433e873104523c2c28784a3100100be0178039070e01544f4821080ab00bc0018387069214e4046827f172211042668b82807f000c046827f0d02095a017c539011a00145e9800f06960e145ea8441099a2e72015c02111ee01d47724023855a1b64222401f870e051c5814009801223cc00183870031002604880050012023412040098012004e039800280130244046801300120e3c5e680050aaa2eba004c08d000a003c1a5800300120e142a18b9d09962f542208bd2802700940098005011a0914002808d071e00dc038819f1e1a2e72009c005011a09140078005000600245ed805f17a5003e0028023179d00160018009000a003c019808d0c96004c7548b928027004c0048005001e00cc0468a5b0a1201041a583911d7e056c4c2804d00aa00fa009c64b001e0014004808d0a1201047548009000a003c019808d070a0f0400989c902422e4c70d86410dde11145ff4013800a00240078033011a2fca002c64b1d5200bc0468009008a00145c58b9f006e11b40a984cb04b6016c390811d022e19ec5af8b7700c20592002c02f0a860024046800506960f041c28ebf003e015400984cb0a2a11045c8401396ae2e940098ea4800b192c015802f0012150c0468bc1173e04842f684cb09ba1ff43e4800511722f82015cea9070a150c017800f0066073c1c880711312240410e85fd005625e44c6898b0bce17b4104402f811a00241c8807113ca2e3c0cf80371e1a2e8a015c02f0b85003e00780258012000a007c00f00560094325800f011a2f7c5e2800300ae2fcc1de8ed9010209fc03289651b122d8a032c38511a1015e001805709922f1402d811b02be0fd45b1402b811a2fd2012c00302aa003c0468a51007a003c012808d0006192c0df8bf30056015e7548b8e8057015c5d140258c96028c007c64b008a009426c802b00ca000c76c808d00822f2c1458385024200dc70d86410dde003c5818bfa801f0a2c5d481530c7e37dc323867d07820e145e5814502c62da402680071c720c0c00740658056009426c822f0006023452f803d87222bec028402b8c9600940018065011a019c01e8539070a2c0c015839115f62d92015c02500ca000c046864b00ce00ac75240679db22f045c581211c36191c33e839115f60a8c5af84670cde2e7a032c64b004a023403380650c960094046803d00cf0ef40338d8916bd019e0018a4509b208bc0558051838a0d041c882a300fa01c40ad805104d500960128067011a2ff2033c0250c96000c0468be51d520f041c2828b0a2a2ea2012c64b000600940468be300ce2724090802b1c36020a015c02b0c7d019e0018025011a019c041cea904c5019e012864b011a2f8c1a583850922020c1e283911d7e01c44c2804d104201545fc8905058a2d9c5d38135015e236201fc2c516ce18445d3809d16f90096046864b0006019c0448ea9069614cc2648025007e04840428037050100961a58025136d02265e0803f024200140428be080cf000c754864b00060234033834b0a6613240fc8089004a0262044cebf009a1324049815c80cf019c7548b8a80cf13240ae805b0e42047433d806716bd015e1c28514801f00cc26c8bcb1752003c02b40638b76018a041c53917f9020629c8bf480eb2a2c10f400d822e10dc006406b8e3a38ba032c38504610036266829f001a03ea02dc03710de057202cc1c11589015e5bf803316f901065f2803317c500fe2998608804f10d42f38868804b0e14220401d9e023b5200dc035004d004e32081d48007004c00140179bfe3a92009c55f00661572001c01d0c9600940fd8017003600cc001801d002608341c288a5007b1bb4015c6d502460ab2012ced70039005e009801b0006005c6af4013803a3b5c00d801d1d66006c26c8025045e00cc001801d054611ec75f8ea700b6170c39481b504ce117c0f784f70025009600d801d1d66022c00d8003003a009476b8bdd171a01d40b38ba0804b00cc00b8dd4803b006c00580028037007401f801a803b009400d80031dae00f400e85e70415007600d8ed7008a115c001801d004a00f40fd838503ea1ed41c885470056151c2fe838513dd00f6012801b003a00f40018d5d0bce3b5c5d98ae5072203cc0fa8ebf1d4e2614619805915220474020861118f6357c789870d0ef1010608e85e70bfa243449b899900822a6405b89c4807b150400140258122000c00e801b1dae0e440fa8057007a025a00ec01b0c960074012801b1dae085400d8ed70006007401281a5011a2ed402fc3c1070a017a00ec01b0c96000c2a0801b0722009474780031aba179c6648065003a11b461984e31bea3a92012c091004900ae4838989005627ba01ec54900823a941f8864706ce1f242338e9e8057))) (q (ReplayFast.packedGroup 6 0x39ec08c809d000223dc0e18039043e02640e980130091005e069808d00060014064801180a613340ed803907a601ec4ee838309221eac00889550dae1b6c36e85370d960c3c398865106ba0cf428b807f0b1e11a41f085af0625005621a8f2e802704841384005802600cc00280ab000607e406d8015020e02f41de804705460e44022805106c6016c233800107e2006a00ac00303f2036c0098033015601ec00e80010236005c32583bd008e0e4475f825907b63a3c00a807d11ee038c0e6812d01d6080a00bc01d002600140558021000a005c03a40218196000c0fc80db006601ec0e18043035e00ac73d401d8006004c0028341038a007401080750aaa279473a80e106fe14b4248818d013900860028013003a005e06f80170139007600181f901b602ac0238051002b042402b80170169004e009801d0006001401a801501be0474018804f000201d42aa89e505a203841bf81d303010056023864b0042018404280150141008608e8047099200d4297804f01ca019a00ec013000a039c023810301ee005c07f40138026009c0884013800a00d401380bd0c9602e4049803b016e10d41a5811d003a0252002c00300d601ec002801300e20dfc1c78019004201b40e18e7b110e119c0bf86c90daa36d40428b3b014500861bf8005031d004e03580050026222c40980f101e5004e0d78061014e04cc034400583f2036c0028341024e053c0258013035e015c7224013809600141a08127029e008409f8355002601ec038837f00320714036821f021639ea025c0050682049c0a7802103f2036c1aa815901063914038837f152e1b2436a8db5010a068c048402183f2036c1c7805d00e2018c722400580e601ec000800500320fcc1bf855500e2040c0cf804a800b0004002838f0aaa01c40cf804b00c201a45328066800b02ac002800101020b7403b806d0386010c0d78e7b0042221c77284ed068639d2040c37f00e227940cf804b08dd01de055800500ee07e406d8355002601ec16e806d0386010c0d78e7b09160084443823f1dca11f41368343087e39d427283db037501b60308087011101ae0358002809711c4025406b86aa004c05b8681076e0dfc23889e500b5013e236812300f1012604d86e10149009e0098027005b01b40244027806600b407e8027015a03e43bc866d0c8a3a9407b402d802600b40358049880e01241c88ea70f72261402780c680d700b40368012805b00b404081130026192c04580c5018202340648439022e01aa045c0f101e601a4098809a805b02040898027002602c401686470cfa029c2368ea7033e3c2c05740818026011e7548002804f000c0098391002600cc4f2802701fa040c07b810f02b626143088001011e03ea013c0130c96004c1fa89e5022600ec066802701020d2c023843501160312023c01d023a011c05f40cd87ea030408480f500c2056c19d813f029e1504236810d18be0282013c09b0192009c04c408b819e03ba040c081011a033c042406b86960f3400e40478a823c042f3806a8027011c72a8012808f022c07083cd0696032c02380330cd2004c001802901b2037c0598437022e037440787051e020272045c08b006601ec080807303f5022e019807b13ba000a023c033008e022c06d4047800601ec06b801301ce032c0708029079a02cc06f811701d2032c07380470256121409280cd1261035e03983f30031033632f80d8807701ec1e6803a805302ec06640138066004c01440cf899604a2014c0d301ce037c04e84cb02520362009c00300f60064009807307e5004e4b1807b0026064c06e80d300ea03c4059802908360e3c06783d500ba035c03889850e7a184406f8001011e0362009c9630026040c23880f9076e03da075c5dd01d606ea098c86101210496235846d00e9011e1a081c1008e049202cc12b00b104a62a080e4824b088c11381e5034d048e6fa82a08107015c04181ad019503a600080e90139048677d8562823f076c35c4017802e092a08cc0ff00e6027200ac3d30a5e0052002c00506ad044e002830a822300146ec410f800a2ce2084c005165900060028000820f001459f4105800a292a081c00519dd04060028dbe81ff001469440fd800a374a07dc0051bb503e60028c5881ef00146e640f5800a3742079c0051b9503be0028dd681cf00146d440e1800a366206fc0051b4903760028da681b300146d640d5800a2f42069c005188d033e0028b0c8197001458740c9800a30a2062c00518ad030e0028c5a8183001462a40bf800a317205ec0051b5502e60028dd4816f00146e740b5800a2b22059c005192502c60028c0a815f001463940ad800a328a054c0051949029e0028c6a814b001465040a3800a3272050c0051a49027e0028d20813b001468c409b800a349a04cc0051a59025e0028ba0812b00146954093800a3702048c0051b7902360028c4e811300146734085800a36ea041c005164d02060028dc280eb001466d4069800a33b2033c00519e501960028cb880c30014675405f800a306202dc00519e1015e0028aa880ab00145b04041800a2fba01fc00517d500be0028b8c804700145f4401f800a2922007c00517b9002e0028bec80132fc4002c02500160234004803317ea000c00780050aaa2e52002c005011a00240198bd91caa2fec1428b68801f) (q (ReplayFast.packedGroup 4 0xc0028001005e06bc03880470aaa39ec1bf80d5001e013400c803303860104261888680030014004800d0016001401180070002023c01f4007800a00cc0118041020a007c1a0803d01aa001c02a894d1caa04bc01f86c7001e00543728876801b0014004802300e603540168055019e025a003c005007e0014011811d006a10d400283f91dde055c1bf89e5005d00160138007012a00140138007018639540028027000e030c006802d017900360138007000a030c001800d00b6041c01480d1016e0da4054400d8072001401380070186041c00181af00b200a400081150151001e00b8013001a3954003806500360272003c011006e005c125868d0c8e01e4086864f0d1619b40a984cd03b6004c72a800d0006020c1e98029030e053c097864d00fe001c0428f37014500460098e550006005c00680750022022200dc1ad013d005e0168013800a0304006805f002e034c32580c5011a10d41a58012802f0014060800d00be0d240628435002703241e9811e801b000c0028043035e011c03780170006003402181af00de279402380bb0166028c00880ae801b000c1e9801303b6006c0d7804700b20004370800d0072037a00dc013000606bc0218005008e01bc06980110119004e0768003035e07e406d8005019202d4050804700b2) (ReplayFast.packedGroup 0 0x4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24145 : (runProg 6 (evenMask 217) (s24145,get4 s24145 0) p24145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h22 h38 h52 h68 h70 h80 h85 h108 h112
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u76 := (R u108 (R u80 (R u68 Z609 68) 80) 108)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s24145 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4331 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u8 Z1211 8),Z5858,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u108 Z2145 108),(R Z7172 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3211⟩,⟨⟨(R Z347 u72 72),Z4540,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1396 27),Z6245,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2588 u116 116),Z7340,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3510⟩,⟨⟨Z654,(R (R Z4956 u22 22) u76 76),Z654,Z654⟩,⟨Z1553,(R Z6513 u111 111),Z1553,Z1553⟩,⟨Z2802,(R Z7566 u128 128),Z2802,Z2802⟩,Z3718⟩,⟨⟨Z933,(R Z5462 u22 22),Z933,Z933⟩,⟨Z1819,(R Z7067 u128 128),Z1819,Z1819⟩,⟨(R u121 Z2945 121),(R Z7697 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1250 u72 72),Z5946,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2252 108),Z7213,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3275⟩,⟨⟨(R u65 Z437 65),Z4588,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1467,Z6364,Z1467,Z1467⟩,⟨(R u52 Z2649 52),(R (R Z7372 u104 104) u111 111),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3572⟩,⟨⟨(R u6 Z691 6),Z5123,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u91 Z1592 91),Z6564,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2853,(R (R Z7597 u85 85) u104 104),Z2853,Z2853⟩,Z3813⟩,⟨⟨(R u52 Z1002 52),(R Z5508 u22 22),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1890 101),(R (R Z7099 u85 85) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2979 121),Z7739,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4156⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4446,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1329,Z6130,Z1329,Z1329⟩,⟨(R u101 Z2322 101),(R Z7242 u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3373⟩,⟨⟨(R Z506 u76 76),Z4638,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1507,(R Z6412 u85 85),Z1507,Z1507⟩,⟨(R u52 Z2665 52),(R (R Z7500 u85 85) u128 128),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3617⟩,⟨⟨(R u80 Z755 80),Z5303,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1646 80),(R (R Z6625 u104 104) u128 128),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 Z2870 52),(R Z7642 u128 128),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3854⟩,⟨⟨Z1132,Z5619,Z1132,Z1132⟩,⟨(R u37 Z1959 37),Z7119,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u108 Z3094 108),(R Z7774 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4498,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1372 27),(R Z6166 u128 128),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2529 121),Z7290,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3436⟩,⟨⟨(R Z560 u76 76),Z4700,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1536,(R Z6461 u104 104),Z1536,Z1536⟩,⟨(R (R Z2778 u22 22) u38 38),Z7528,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3661⟩,⟨⟨(R Z905 u22 22),(R Z5420 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1759,(R Z7045 u104 104),Z1759,Z1759⟩,⟨(R u57 Z2915 57),(R Z7664 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4056 u76 76)⟩,⟨⟨Z1181,Z5752,Z1181,Z1181⟩,⟨(R u57 Z2070 57),(R Z7140 u111 111),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z3155,(R Z7840 u110 110),Z3155,Z3155⟩,(R Z4256 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4352 u22 22),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1223 u22 22),Z5869,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u108 Z2159 108),Z7179,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3234⟩,⟨⟨Z352,Z4548,Z352,Z352⟩,⟨(R u27 Z1400 27),Z6256,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2592,(R Z7347 u110 110),Z2592,Z2592⟩,Z3521⟩,⟨⟨Z669,(R Z5043 u76 76),Z669,Z669⟩,⟨(R u27 Z1560 27),Z6534,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2806,(R (R Z7570 u85 85) u104 104),Z2806,Z2806⟩,Z3746⟩,⟨⟨(R u27 Z941 27),(R Z5469 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1840 u4 4) u44 44),Z7085,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u57 Z2950 57),(R Z7709 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4408,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,Z6113,Z1254,Z1254⟩,⟨(R u112 (R u108 Z2260 108) 112),(R (R Z7219 u85 85) u104 104),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,(R Z3290 u48 48)⟩,⟨⟨Z455,Z4604,Z455,Z455⟩,⟨Z1477,(R Z6372 u104 104),Z1477,Z1477⟩,⟨(R u52 Z2653 52),(R Z7385 u110 110),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3589⟩,⟨⟨Z703,Z5144,Z703,Z703⟩,⟨Z1603,(R (R Z6605 u104 104) u110 110),Z1603,Z1603⟩,⟨Z2857,(R (R Z7609 u85 85) u104 104),Z2857,Z2857⟩,Z3818⟩,⟨⟨(R u68 Z1018 68),Z5548,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1894 101),(R Z7105 u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2998,(R Z7745 u104 104),Z2998,Z2998⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4456,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1345,(R Z6138 u104 104),Z1345,Z1345⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z7251 u110 110),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3380⟩,⟨⟨Z510,Z4674,Z510,Z510⟩,⟨Z1516,(R (R Z6420 u85 85) u104 104),Z1516,Z1516⟩,⟨(R u37 Z2703 37),(R Z7504 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3632⟩,⟨⟨(R u112 (R u80 Z807 80) 112),Z5338,(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6668 u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2874,(R Z7647 u111 111),Z2874,Z2874⟩,Z3864⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5657,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1969 37),Z7125,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z3112 57),(R Z7796 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4222⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),Z4506,(R (R (R u68 Z188 68) u72 72) u76 76),(R (R (R u68 Z188 68) u72 72) u76 76)⟩,⟨(R u91 Z1380 91),Z6186,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u52 Z2544 52),Z7311,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3443⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4712,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1541,(R Z6472 u110 110),Z1541,Z1541⟩,⟨Z2788,(R Z7533 u110 110),Z2788,Z2788⟩,Z3668⟩,⟨⟨Z910,(R Z5428 u22 22),Z910,Z910⟩,⟨Z1763,Z7051,Z1763,Z1763⟩,⟨(R u121 Z2932 121),(R Z7676 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4072 u76 76)⟩,⟨⟨Z1193,Z5778,Z1193,Z1193⟩,⟨(R u121 Z2102 121),(R (R Z7146 u104 104) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3173,Z4292⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4360 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1232,Z5882,Z1232,Z1232⟩,⟨Z2188,(R Z7202 u85 85),Z2188,Z2188⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u8 (R u6 Z369 6) 8),Z4560,(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨(R u91 Z1422 91),(R Z6269 u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2600 52),Z7353,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3536⟩,⟨⟨Z677,Z5069,Z677,Z677⟩,⟨(R u27 Z1570 27),(R Z6546 u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2829,(R Z7579 u85 85),Z2829,Z2829⟩,Z3752⟩,⟨⟨(R u91 Z967 91),(R Z5498 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z7090 u111 111),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u57 Z2955 57),(R Z7721 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4132 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4416,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6118 u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R Z2273 u76 76) 108),Z7229,(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,Z3325⟩,⟨⟨Z465,Z4612,Z465,Z465⟩,⟨Z1496,(R Z6382 u111 111),Z1496,Z1496⟩,⟨(R u52 Z2657 52),(R Z7397 u128 128),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3598⟩,⟨⟨Z737,Z5179,Z737,Z737⟩,⟨Z1628,(R (R Z6610 u104 104) u111 111),Z1628,Z1628⟩,⟨Z2861,(R (R Z7632 u85 85) u128 128),Z2861,Z2861⟩,Z3824⟩,⟨⟨(R u68 Z1029 68),Z5578,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1898 101),Z7109,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7756 u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4464,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1354,(R Z6148 u110 110),Z1354,Z1354⟩,⟨Z2398,(R Z7259 u110 110),Z2398,Z2398⟩,Z3390⟩,⟨⟨(R u27 Z522 27),Z4682,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1526 u22 22),(R Z6444 u85 85),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u37 Z2720 37),Z7510,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3639⟩,⟨⟨Z830,Z5379,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6712 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2883,(R Z7652 u104 104),Z2883,Z2883⟩,Z3874⟩,⟨⟨(R Z1147 u70 70),Z5713,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z1973 37),(R Z7129 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3136 121),(R (R (R Z7807 u104 104) u110 110) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4238⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u76 76),Z4516,(R (R (R u68 Z192 68) u72 72) u76 76),(R (R (R u68 Z192 68) u72 72) u76 76)⟩,⟨(R u91 Z1384 91),(R Z6202 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u52 Z2557 52),(R Z7323 u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3449⟩,⟨⟨Z630,Z4720,Z630,Z630⟩,⟨Z1545,Z6484,Z1545,Z1545⟩,⟨Z2793,(R Z7544 u104 104),Z2793,Z2793⟩,Z3691⟩,⟨⟨Z920,(R Z5441 u22 22),Z920,Z920⟩,⟨Z1787,Z7056,Z1787,Z1787⟩,⟨(R u121 Z2936 121),(R (R Z7681 u111 111) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4084 u76 76)⟩,⟨⟨(R Z1197 u85 85),Z5785,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2117,(R (R Z7151 u104 104) u128 128),Z2117,Z2117⟩,Z3181,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4368 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1240,Z5910,Z1240,Z1240⟩,⟨(R u108 Z2200 108),(R Z7207 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3268⟩,⟨⟨(R u1 Z415 1),Z4576,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1429 91),(R Z6349 u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2644 u116 116),Z7359,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3564⟩,⟨⟨Z681,(R Z5098 u22 22),Z681,Z681⟩,⟨(R u91 Z1585 91),Z6560,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2837,(R (R Z7589 u85 85) u104 104),Z2837,Z2837⟩,Z3783⟩,⟨⟨(R u91 Z979 91),(R Z5504 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1883 37),(R Z7095 u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2975 121),(R Z7733 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4142⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4426,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6124,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),Z7235,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3337⟩,⟨⟨Z478,Z4626,Z478,Z478⟩,⟨Z1501,(R Z6402 u85 85),Z1501,Z1501⟩,⟨(R u52 Z2661 52),(R (R Z7493 u85 85) u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3613⟩,⟨⟨(R Z749 u16 16),Z5189,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1635 80),(R Z6620 u104 104),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2865 52),(R Z7637 u110 110),(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3833⟩,⟨⟨(R (R Z1065 u5 5) u22 22),Z5604,(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨(R u101 Z1903 101),Z7115,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7767 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4472,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1358,Z6159,Z1358,Z1358⟩,⟨(R Z2406 u48 48),(R Z7269 u104 104),(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3417⟩,⟨⟨(R u91 Z554 91),Z4690,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1531,Z6454,Z1531,Z1531⟩,⟨Z2753,Z7522,Z2753,Z2753⟩,Z3645⟩,⟨⟨Z883,Z5408,Z883,Z883⟩,⟨(R Z1733 u38 38),Z7041,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7658,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3883⟩,⟨⟨Z1158,Z5748,Z1158,Z1158⟩,⟨(R u101 Z2000 101),Z7135,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z3143 121),(R Z7815 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4246⟩⟩,⟨⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z4532,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u91 Z1391 91),(R Z6211 u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2574,Z7334,Z2574,Z2574⟩,Z3488⟩,⟨⟨(R Z642 u5 5),Z4728,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1549,(R Z6501 u104 104),Z1549,Z1549⟩,⟨Z2798,(R Z7555 u110 110),Z2798,Z2798⟩,Z3708⟩,⟨⟨Z925,(R Z5454 u22 22),Z925,Z925⟩,⟨Z1814,(R Z7060 u104 104),Z1814,Z1814⟩,⟨(R u121 Z2940 121),(R Z7689 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4102 u76 76)⟩,⟨⟨Z1201,Z5834,Z1201,Z1201⟩,⟨Z2135,(R Z7164 u111 111),Z2135,Z2135⟩,(R Z3206 u128 128),(R Z4322 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4336 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u8 Z1218 8),Z5859,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2147 108),Z7176,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3219⟩,⟨⟨(R Z348 u72 72),Z4542,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1397 27),Z6246,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2589 u116 116),(R Z7342 u128 128),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3514⟩,⟨⟨Z665,(R (R Z4962 u22 22) u76 76),Z665,Z665⟩,⟨(R u27 Z1554 27),Z6525,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2803,(R Z7567 u85 85),Z2803,Z2803⟩,Z3724⟩,⟨⟨Z934,(R Z5463 u22 22),Z934,Z934⟩,⟨(R u52 Z1821 52),(R Z7082 u85 85),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2946,(R Z7704 u128 128),Z2946,Z2946⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1251 u72 72),Z6102,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u112 (R u108 Z2254 108) 112),(R Z7214 u128 128),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,Z3277⟩,⟨⟨(R u65 Z441 65),Z4592,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1469,Z6368,Z1469,Z1469⟩,⟨(R u52 Z2650 52),(R Z7374 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3574⟩,⟨⟨(R Z694 u16 16),Z5125,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1596 91),(R Z6569 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2854,(R (R Z7599 u85 85) u110 110),Z2854,Z2854⟩,Z3814⟩,⟨⟨(R u52 Z1004 52),Z5538,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1891 101),(R (R Z7101 u85 85) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2980 121),(R Z7740 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4160⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4448,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1330,Z6134,Z1330,Z1330⟩,⟨(R (R Z2325 u110 110) u111 111),(R Z7247 u128 128),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3375⟩,⟨⟨(R Z507 u76 76),Z4640,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1510,(R Z6413 u85 85),Z1510,Z1510⟩,⟨(R u52 Z2667 52),Z7501,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3618⟩,⟨⟨(R u80 Z758 80),Z5309,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1649 80),(R (R Z6626 u104 104) u128 128),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u52 Z2871 52),Z7643,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3860⟩,⟨⟨Z1134,Z5639,Z1134,Z1134⟩,⟨(R u37 Z1960 37),(R Z7120 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z7775 u104 104) u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4500,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1377 27),Z6178,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2532 121),(R Z7292 u128 128),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3437⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4704,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨Z1537,(R Z6462 u104 104),Z1537,Z1537⟩,⟨(R (R Z2779 u22 22) u38 38),Z7529,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3663⟩,⟨⟨(R Z906 u22 22),(R Z5421 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1760,(R Z7047 u110 110),Z1760,Z1760⟩,⟨(R u57 Z2929 57),(R Z7665 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4064 u22 22) u76 76)⟩,⟨⟨Z1182,Z5774,Z1182,Z1182⟩,⟨Z2086,Z7142,Z2086,Z2086⟩,⟨Z3158,(R (R Z7842 u110 110) u128 128),Z3158,Z3158⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4354 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1228,Z5870,Z1228,Z1228⟩,⟨(R Z2168 u110 110),(R Z7180 u104 104),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3252⟩,⟨⟨(R u8 (R u6 Z356 6) 8),Z4550,(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨(R u27 Z1401 27),(R Z6261 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2593 u116 116),Z7350,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3522⟩,⟨⟨Z670,(R Z5047 u76 76),Z670,Z670⟩,⟨(R u27 Z1564 27),Z6536,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2811,(R (R Z7573 u85 85) u111 111),Z2811,Z2811⟩,Z3747⟩,⟨⟨(R u27 Z945 27),(R Z5470 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1846 108),Z7086,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2952 57),(R Z7710 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4410,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6114,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u112 (R u108 Z2261 108) 112),(R (R Z7221 u85 85) u110 110),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,Z3317⟩,⟨⟨Z459,Z4606,Z459,Z459⟩,⟨Z1483,(R Z6377 u110 110),Z1483,Z1483⟩,⟨(R u52 Z2654 52),(R Z7386 u110 110),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3591⟩,⟨⟨(R u80 Z709 80),Z5146,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1606,(R (R Z6606 u104 104) u110 110),Z1606,Z1606⟩,⟨Z2858,(R (R Z7610 u85 85) u104 104),Z2858,Z2858⟩,Z3820⟩,⟨⟨(R u68 Z1021 68),Z5572,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1895 101),(R (R Z7106 u85 85) u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2999,(R Z7746 u104 104),Z2999,Z2999⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1347,(R Z6140 u104 104),Z1347,Z1347⟩,⟨(R (R Z2351 u38 38) u48 48),Z7254,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3382⟩,⟨⟨(R Z511 u76 76),Z4676,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1519,(R (R Z6425 u85 85) u110 110),Z1519,Z1519⟩,⟨(R u37 Z2710 37),(R Z7506 u110 110),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3633⟩,⟨⟨(R u112 (R u80 Z813 80) 112),Z5339,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6702,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2876 52),Z7649,(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3866⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5659,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1970 37),Z7126,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z3117 57),(R (R (R Z7803 u104 104) u110 110) u111 111),(R u57 Z3117 57),(R u57 Z3117 57)⟩,Z4224⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),Z4508,(R (R (R u68 Z189 68) u72 72) u76 76),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨(R u91 Z1381 91),Z6188,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u52 Z2553 52),(R Z7312 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3445⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z4714,(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1542,(R Z6474 u111 111),Z1542,Z1542⟩,⟨Z2790,(R (R Z7540 u104 104) u110 110),Z2790,Z2790⟩,Z3670⟩,⟨⟨Z911,(R Z5431 u22 22),Z911,Z911⟩,⟨Z1765,(R Z7052 u128 128),Z1765,Z1765⟩,⟨(R u121 Z2933 121),(R (R Z7677 u110 110) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4076 u76 76)⟩,⟨⟨Z1194,Z5780,Z1194,Z1194⟩,⟨(R u121 Z2106 121),(R (R Z7147 u104 104) u111 111),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3174,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4362 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1234,Z5890,Z1234,Z1234⟩,⟨(R Z2193 u44 44),Z7203,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z4566,(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨(R u91 Z1424 91),Z6285,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2604 52),(R Z7354 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3539⟩,⟨⟨Z678,(R Z5089 u22 22),Z678,Z678⟩,⟨(R u27 Z1572 27),(R Z6548 u110 110),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2830,(R (R Z7580 u85 85) u104 104),Z2830,Z2830⟩,Z3754⟩,⟨⟨(R u91 Z970 91),(R Z5499 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),Z7092,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2956 57),(R (R Z7722 u110 110) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4134⟩⟩,⟨⟨⟨Z35,Z4420,Z35,Z35⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6120 u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R Z7230 u104 104),Z2276,Z2276⟩,Z3326⟩,⟨⟨Z471,Z4616,Z471,Z471⟩,⟨(R Z1498 u85 85),Z6393,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u52 Z2658 52),(R Z7489 u85 85),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3601⟩,⟨⟨Z739,Z5186,Z739,Z739⟩,⟨(R Z1629 u16 16),(R (R Z6612 u104 104) u111 111),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2862,Z7633,Z2862,Z2862⟩,Z3825⟩,⟨⟨(R u68 Z1032 68),Z5582,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1899 101),(R Z7110 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7757 u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4466,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1355,(R Z6152 u111 111),Z1355,Z1355⟩,⟨Z2401,Z7263,Z2401,Z2401⟩,Z3397⟩,⟨⟨(R u27 Z528 27),Z4684,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1527,Z6449,Z1527,Z1527⟩,⟨(R u101 Z2729 101),(R Z7514 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3641⟩,⟨⟨(R u1 Z836 1),Z5403,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7037,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2889,(R Z7654 u110 110),Z2889,Z2889⟩,Z3875⟩,⟨⟨Z1148,Z5739,Z1148,Z1148⟩,⟨(R u37 Z1974 37),(R Z7131 u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3137 121),(R (R Z7809 u104 104) u111 111),(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4240⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u76 76),Z4520,(R (R (R u68 Z193 68) u72 72) u76 76),(R (R (R u68 Z193 68) u72 72) u76 76)⟩,⟨(R u91 Z1387 91),(R Z6203 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2560,(R (R Z7324 u85 85) u104 104),Z2560,Z2560⟩,Z3456⟩,⟨⟨Z637,Z4722,Z637,Z637⟩,⟨Z1546,Z6486,Z1546,Z1546⟩,⟨Z2794,(R (R Z7545 u104 104) u128 128),Z2794,Z2794⟩,Z3692⟩,⟨⟨Z921,(R Z5443 u22 22),Z921,Z921⟩,⟨Z1788,Z7057,Z1788,Z1788⟩,⟨(R u121 Z2937 121),Z7685,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4088 u76 76)⟩,⟨⟨(R Z1198 u85 85),Z5807,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2122,(R Z7160 u110 110),Z2122,Z2122⟩,Z3193,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1242,(R Z5922 u104 104),Z1242,Z1242⟩,⟨(R u108 Z2205 108),(R Z7209 u110 110),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3269⟩,⟨⟨(R u1 Z417 1),Z4578,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1446 u76 76),(R Z6350 u85 85),(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R Z2645 u116 116),Z7360,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3566⟩,⟨⟨(R u6 Z688 6),Z5115,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u91 Z1586 91),Z6561,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2839,(R (R Z7592 u85 85) u111 111),Z2839,Z2839⟩,Z3799⟩,⟨⟨(R u91 Z980 91),(R Z5505 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),(R Z7096 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2976 121),(R Z7735 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4428,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,Z6125,Z1307,Z1307⟩,⟨(R u37 Z2294 37),Z7236,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3339⟩,⟨⟨Z480,Z4628,Z480,Z480⟩,⟨Z1503,(R Z6404 u85 85),Z1503,Z1503⟩,⟨(R u52 Z2662 52),(R (R Z7495 u85 85) u110 110),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3614⟩,⟨⟨(R u80 Z751 80),Z5190,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u80 Z1640 80),(R Z6621 u104 104),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u52 Z2866 52),(R Z7638 u111 111),(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3835⟩,⟨⟨(R (R Z1066 u5 5) u22 22),Z5612,(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,⟨(R u101 Z1904 101),Z7116,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7770 u104 104) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4480,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1362 27),Z6160,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u57 Z2490 57),(R Z7270 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3432⟩,⟨⟨(R u91 Z555 91),Z4692,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1533,Z6456,Z1533,Z1533⟩,⟨Z2758,(R Z7523 u104 104),Z2758,Z2758⟩,Z3649⟩,⟨⟨Z892,Z5409,Z892,Z892⟩,⟨(R Z1734 u38 38),Z7042,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7659 u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,Z3891⟩,⟨⟨Z1164,Z5749,Z1164,Z1164⟩,⟨(R (R Z2009 u104 104) u111 111),(R Z7136 u128 128),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨(R u121 Z3144 121),(R (R Z7816 u104 104) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z4248⟩⟩,⟨⟨⟨Z300,Z4534,Z300,Z300⟩,⟨(R u91 Z1393 91),Z6238,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2584,(R Z7335 u104 104),Z2584,Z2584⟩,Z3491⟩,⟨⟨(R Z643 u5 5),Z4732,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1550,(R Z6502 u104 104),Z1550,Z1550⟩,⟨Z2799,(R Z7558 u111 111),Z2799,Z2799⟩,Z3713⟩,⟨⟨Z930,(R Z5458 u22 22),Z930,Z930⟩,⟨Z1815,(R Z7062 u110 110),Z1815,Z1815⟩,⟨(R u121 Z2941 121),(R Z7691 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u8 Z1207 8),Z5853,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2136,(R Z7165 u111 111),Z2136,Z2136⟩,(R (R Z3207 u110 110) u128 128),(R Z4324 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4346 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u8 Z1220 8),Z5863,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2157 108),Z7177,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3220⟩,⟨⟨(R Z349 u72 72),Z4544,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1398 27),Z6248,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2590 u116 116),Z7343,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3517⟩,⟨⟨Z666,(R Z5016 u76 76),Z666,Z666⟩,⟨(R u27 Z1558 27),(R Z6530 u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2804,(R Z7568 u85 85),Z2804,Z2804⟩,Z3742⟩,⟨⟨Z935,(R Z5467 u22 22),Z935,Z935⟩,⟨(R u52 Z1824 52),Z7083,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u57 Z2947 57),(R (R Z7706 u104 104) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4398,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1252 u72 72),Z6104,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u112 (R u108 Z2255 108) 112),(R Z7215 u85 85),(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,Z3279⟩,⟨⟨(R u65 Z443 65),Z4598,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1470,(R Z6369 u104 104),Z1470,Z1470⟩,⟨(R u52 Z2651 52),(R Z7375 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3575⟩,⟨⟨(R u80 Z698 80),Z5127,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1597 91),(R Z6570 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2855,(R (R (R Z7606 u85 85) u104 104) u110 110),Z2855,Z2855⟩,Z3816⟩,⟨⟨(R Z1010 u4 4),Z5545,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1892 101),(R (R Z7102 u85 85) u111 111),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2981 121),(R (R Z7742 u104 104) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4452,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1331,Z6136,Z1331,Z1331⟩,⟨Z2336,Z7248,Z2336,Z2336⟩,Z3376⟩,⟨⟨(R Z508 u76 76),Z4642,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1512,(R (R Z6417 u85 85) u104 104),Z1512,Z1512⟩,⟨(R u52 Z2670 52),Z7502,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3619⟩,⟨⟨(R Z776 u111 111),(R Z5313 u22 22),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1654 u128 128),(R (R Z6628 u104 104) u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u52 Z2872 52),(R Z7644 u104 104),(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3861⟩,⟨⟨Z1136,Z5648,Z1136,Z1136⟩,⟨(R u37 Z1961 37),(R Z7122 u110 110),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z3106 57),(R Z7785 u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4502,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u91 Z1378 91),(R Z6181 u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2537,(R Z7307 u85 85),Z2537,Z2537⟩,Z3439⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4708,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1539,(R Z6464 u104 104),Z1539,Z1539⟩,⟨Z2780,(R Z7530 u128 128),Z2780,Z2780⟩,Z3665⟩,⟨⟨(R Z908 u22 22),(R Z5426 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1761,(R Z7048 u111 111),Z1761,Z1761⟩,⟨(R u121 Z2930 121),(R (R Z7666 u104 104) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4068 u76 76)⟩,⟨⟨Z1183,Z5775,Z1183,Z1183⟩,⟨(R u121 Z2096 121),Z7143,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3160,(R (R Z7848 u111 111) u128 128),Z3160,Z3160⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4356 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1229,Z5871,Z1229,Z1229⟩,⟨Z2170,(R Z7182 u110 110),Z2170,Z2170⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u8 (R u6 Z357 6) 8),Z4552,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨(R u27 Z1404 27),(R Z6262 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2594,Z7351,Z2594,Z2594⟩,Z3524⟩,⟨⟨Z671,(R Z5052 u76 76),Z671,Z671⟩,⟨(R u27 Z1565 27),(R Z6538 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2824,(R Z7575 u85 85),Z2824,Z2824⟩,Z3749⟩,⟨⟨(R u27 Z954 27),(R Z5471 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u68 Z1848 68),(R Z7087 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2953 57),(R (R Z7711 u104 104) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6116,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),Z7227,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3321⟩,⟨⟨Z462,Z4608,Z462,Z462⟩,⟨(R Z1494 u85 85),(R Z6378 u110 110),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2655 52),(R Z7390 u111 111),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3593⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5153,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1621,(R (R Z6608 u104 104) u110 110),Z1621,Z1621⟩,⟨Z2859,(R (R (R Z7611 u85 85) u104 104) u128 128),Z2859,Z2859⟩,Z3822⟩,⟨⟨Z1026,Z5574,Z1026,Z1026⟩,⟨(R u101 Z1896 101),Z7107,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7747 u104 104) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4176⟩⟩,⟨⟨⟨Z88,Z4460,Z88,Z88⟩,⟨Z1350,(R Z6145 u110 110),Z1350,Z1350⟩,⟨(R (R Z2353 u38 38) u48 48),Z7255,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3384⟩,⟨⟨Z512,Z4678,Z512,Z512⟩,⟨(R Z1521 u22 22),(R (R Z6429 u85 85) u111 111),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u37 Z2716 37),(R Z7507 u111 111),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3635⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z5376,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6704,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2877 52),Z7650,(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3868⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5703,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1971 37),(R Z7127 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z3118 57),(R (R Z7805 u104 104) u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4230⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z4512,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u91 Z1382 91),Z6194,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u52 Z2554 52),(R Z7314 u110 110),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3446⟩,⟨⟨Z618,Z4716,Z618,Z618⟩,⟨Z1543,(R Z6476 u111 111),Z1543,Z1543⟩,⟨Z2791,(R (R Z7541 u104 104) u111 111),Z2791,Z2791⟩,Z3689⟩,⟨⟨Z913,(R Z5432 u22 22),Z913,Z913⟩,⟨Z1773,Z7054,Z1773,Z1773⟩,⟨(R u121 Z2934 121),(R Z7679 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4078 u76 76)⟩,⟨⟨(R Z1195 u85 85),Z5783,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2109 121),(R Z7149 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3178,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4364 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1236,Z5898,Z1236,Z1236⟩,⟨(R Z2194 u44 44),Z7205,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3265⟩,⟨⟨Z406,Z4568,Z406,Z406⟩,⟨(R u91 Z1425 91),Z6288,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2641 u116 116),(R Z7356 u110 110),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3545⟩,⟨⟨(R u6 Z679 6),(R Z5090 u22 22),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u91 Z1580 91),(R Z6550 u111 111),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2831,(R (R Z7587 u85 85) u128 128),Z2831,Z2831⟩,Z3756⟩,⟨⟨(R u91 Z971 91),(R Z5502 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z7093,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2973 121),(R (R Z7726 u111 111) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4136⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4422,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6121,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),(R Z7232 u110 110),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3327⟩,⟨⟨Z472,Z4618,Z472,Z472⟩,⟨(R Z1499 u85 85),Z6394,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 Z2659 52),(R Z7490 u85 85),(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3602⟩,⟨⟨(R Z745 u16 16),Z5187,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1630 u16 16),(R Z6617 u104 104),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2863,Z7634,Z2863,Z2863⟩,Z3829⟩,⟨⟨(R Z1037 u116 116),Z5583,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1901 101),(R Z7112 u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7760 u111 111),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4468,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1356,Z6157,Z1356,Z1356⟩,⟨(R Z2403 u48 48),(R (R Z7266 u104 104) u110 110),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3408⟩,⟨⟨(R u27 Z531 27),Z4686,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1528,Z6450,Z1528,Z1528⟩,⟨(R u101 Z2732 101),(R Z7516 u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3642⟩,⟨⟨(R u65 Z866 65),Z5404,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,Z7039,Z1712,Z1712⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z7655 u111 111),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,Z3880⟩,⟨⟨Z1151,Z5743,Z1151,Z1151⟩,⟨(R u101 Z1996 101),(R Z7132 u111 111),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z3138 121),(R (R Z7810 u104 104) u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4242⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4524,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1388 91),(R Z6204 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2566,Z7332,Z2566,Z2566⟩,Z3460⟩,⟨⟨(R Z639 u5 5),Z4724,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1547,(R Z6490 u128 128),Z1547,Z1547⟩,⟨Z2796,(R (R Z7552 u110 110) u111 111),Z2796,Z2796⟩,Z3694⟩,⟨⟨Z922,(R Z5450 u22 22),Z922,Z922⟩,⟨Z1812,Z7058,Z1812,Z1812⟩,⟨(R u121 Z2938 121),(R Z7687 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4098 u76 76)⟩,⟨⟨Z1199,Z5813,Z1199,Z1199⟩,⟨Z2124,(R Z7161 u110 110),Z2124,Z2124⟩,Z3202,(R Z4316 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4374,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1245,(R Z5934 u111 111),Z1245,Z1245⟩,⟨(R Z2222 u111 111),(R Z7210 u111 111),(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3271⟩,⟨⟨Z429,Z4580,Z429,Z429⟩,⟨Z1447,Z6353,Z1447,Z1447⟩,⟨Z2646,(R Z7362 u104 104),Z2646,Z2646⟩,Z3569⟩,⟨⟨(R u6 Z689 6),Z5116,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u91 Z1590 91),Z6562,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2841,(R Z7595 u85 85),Z2841,Z2841⟩,Z3810⟩,⟨⟨(R u91 Z982 91),(R Z5506 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7097 u85 85),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2977 121),(R Z7736 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1324,Z6126,Z1324,Z1324⟩,⟨(R u37 Z2296 37),(R Z7237 u128 128),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3341⟩,⟨⟨Z484,Z4632,Z484,Z484⟩,⟨Z1504,(R Z6405 u85 85),Z1504,Z1504⟩,⟨(R u52 Z2663 52),(R (R Z7496 u85 85) u111 111),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3615⟩,⟨⟨(R u80 Z752 80),Z5192,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1643,(R Z6622 u104 104),Z1643,Z1643⟩,⟨Z2867,Z7640,Z2867,Z2867⟩,Z3837⟩,⟨⟨(R (R Z1067 u5 5) u22 22),Z5613,(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,⟨(R u101 Z1937 101),(R Z7117 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z3052,(R (R Z7771 u104 104) u111 111),Z3052,Z3052⟩,Z4200⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4490,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z1365 27),Z6161,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2516 121),(R (R Z7271 u104 104) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3433⟩,⟨⟨(R u91 Z557 91),Z4696,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1534,Z6457,Z1534,Z1534⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7525 u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3651⟩,⟨⟨Z898,Z5412,Z898,Z898⟩,⟨(R Z1735 u38 38),Z7043,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R Z2910 u104 104) u116 116) u128 128),(R (R Z7661 u104 104) u110 110),(R (R (R Z2910 u104 104) u116 116) u128 128),(R (R (R Z2910 u104 104) u116 116) u128 128)⟩,Z3951⟩,⟨⟨Z1173,Z5750,Z1173,Z1173⟩,⟨(R (R Z2032 u38 38) u48 48),(R Z7137 u104 104),(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,⟨(R u121 Z3149 121),(R (R Z7817 u104 104) u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩,Z4250⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4536,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1394,Z6240,Z1394,Z1394⟩,⟨Z2585,(R Z7337 u110 110),Z2585,Z2585⟩,Z3495⟩,⟨⟨(R Z644 u5 5),(R Z4911 u76 76),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1551,(R Z6504 u104 104),Z1551,Z1551⟩,⟨Z2800,(R (R Z7560 u111 111) u128 128),Z2800,Z2800⟩,Z3715⟩,⟨⟨Z931,(R Z5460 u22 22),Z931,Z931⟩,⟨Z1817,Z7065,Z1817,Z1817⟩,⟨(R u121 Z2942 121),Z7695,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4106 u76 76)⟩,⟨⟨(R u8 Z1209 8),Z5854,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2140 u44 44),Z7170,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R (R Z3208 u110 110) u128 128),(R Z4326 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4348 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u8 Z1221 8),Z5865,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2158 108),Z7178,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3233⟩,⟨⟨(R Z350 u72 72),Z4546,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1399 27),Z6254,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2591 u116 116),(R Z7345 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3519⟩,⟨⟨Z668,(R Z5017 u76 76),Z668,Z668⟩,⟨(R u27 Z1559 27),(R Z6532 u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2805,(R Z7569 u85 85),Z2805,Z2805⟩,Z3743⟩,⟨⟨Z936,(R Z5468 u22 22),Z936,Z936⟩,⟨(R u52 Z1830 52),Z7084,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z2949 57),(R (R Z7707 u104 104) u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4400,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1253 u72 72),Z6106,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2257 108),(R Z7217 u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3282⟩,⟨⟨(R u65 Z447 65),Z4600,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1476,(R Z6370 u104 104),Z1476,Z1476⟩,⟨(R u52 Z2652 52),(R (R Z7376 u104 104) u128 128),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3578⟩,⟨⟨(R u80 Z700 80),Z5136,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1598 91),(R Z6572 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2856,(R (R (R Z7607 u85 85) u104 104) u111 111),Z2856,Z2856⟩,Z3817⟩,⟨⟨Z1016,Z5546,Z1016,Z1016⟩,⟨(R u101 Z1893 101),(R Z7104 u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2982 121),(R (R Z7743 u104 104) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1344,(R Z6137 u104 104),Z1344,Z1344⟩,⟨Z2348,(R Z7249 u104 104),Z2348,Z2348⟩,Z3378⟩,⟨⟨(R Z509 u76 76),Z4644,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1513,(R (R Z6418 u85 85) u104 104),Z1513,Z1513⟩,⟨(R u52 Z2672 52),Z7503,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3620⟩,⟨⟨(R u80 Z806 80),Z5329,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1659,(R Z6665 u110 110),Z1659,Z1659⟩,⟨Z2873,(R Z7646 u110 110),Z2873,Z2873⟩,Z3863⟩,⟨⟨Z1139,Z5649,Z1139,Z1139⟩,⟨(R u37 Z1962 37),(R Z7123 u111 111),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z3110 57),(R Z7789 u111 111),(R u57 Z3110 57),(R u57 Z3110 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4504,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u91 Z1379 91),Z6185,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2541,Z7308,Z2541,Z2541⟩,Z3441⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4710,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1540,(R Z6469 u110 110),Z1540,Z1540⟩,⟨Z2784,(R Z7531 u104 104),Z2784,Z2784⟩,Z3666⟩,⟨⟨(R Z909 u22 22),(R Z5427 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1762,Z7050,Z1762,Z1762⟩,⟨(R u121 Z2931 121),(R (R Z7673 u110 110) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4070 u76 76)⟩,⟨⟨Z1184,Z5776,Z1184,Z1184⟩,⟨(R u121 Z2100 121),(R Z7144 u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3172,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4358 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1231,Z5872,Z1231,Z1231⟩,⟨Z2181,Z7186,Z2181,Z2181⟩,(R Z3259 u128 128)⟩,⟨⟨(R u8 Z363 8),Z4556,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1421 91),(R Z6264 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u52 Z2597 52),(R Z7352 u128 128),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3525⟩,⟨⟨(R u6 Z676 6),(R Z5053 u76 76),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u27 Z1566 27),(R Z6540 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2827,(R (R Z7577 u85 85) u128 128),Z2827,Z2827⟩,Z3750⟩,⟨⟨(R u91 Z964 91),(R Z5495 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z7089 u110 110),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u57 Z2954 57),(R Z7720 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4414,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6117 u85 85),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u112 (R u108 Z2266 108) 112),Z7228,(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,Z3323⟩,⟨⟨Z463,Z4610,Z463,Z463⟩,⟨(R Z1495 u85 85),(R Z6380 u110 110),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2656 52),(R Z7396 u128 128),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3595⟩,⟨⟨Z724,Z5161,Z724,Z724⟩,⟨(R Z1627 u16 16),(R (R Z6609 u104 104) u111 111),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u52 Z2860 52),(R (R Z7621 u85 85) u110 110),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3823⟩,⟨⟨(R u68 Z1027 68),Z5577,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1897 101),Z7108,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7754 u110 110) u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4462,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1351,(R Z6146 u110 110),Z1351,Z1351⟩,⟨(R Z2354 u38 38),(R Z7257 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3388⟩,⟨⟨(R u27 Z518 27),Z4680,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1524 u22 22),(R Z6442 u85 85),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u37 Z2719 37),Z7509,(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3637⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5377,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6710 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2878 52),(R Z7651 u128 128),(R u52 Z2878 52),(R u52 Z2878 52)⟩,Z3873⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z5704,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1972 37),Z7128,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z3132 121),(R (R Z7806 u104 104) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4232⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u76 76),Z4514,(R (R u68 Z191 68) u76 76),(R (R u68 Z191 68) u76 76)⟩,⟨(R u91 Z1383 91),(R Z6201 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u52 Z2555 52),(R Z7319 u128 128),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3447⟩,⟨⟨Z621,Z4718,Z621,Z621⟩,⟨Z1544,Z6482,Z1544,Z1544⟩,⟨Z2792,(R Z7543 u104 104),Z2792,Z2792⟩,Z3690⟩,⟨⟨Z918,(R Z5439 u22 22),Z918,Z918⟩,⟨Z1786,(R Z7055 u85 85),Z1786,Z1786⟩,⟨(R u121 Z2935 121),(R Z7680 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4080 u76 76)⟩,⟨⟨(R Z1196 u85 85),Z5784,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2112,(R Z7150 u104 104),Z2112,Z2112⟩,Z3180,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4366 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1238,(R Z5902 u85 85),Z1238,Z1238⟩,⟨(R u108 Z2198 108),Z7206,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3266⟩,⟨⟨(R u1 Z411 1),Z4572,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1427 91),(R Z6291 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2642 u116 116),(R Z7357 u111 111),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3563⟩,⟨⟨(R u6 Z680 6),(R Z5091 u22 22),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1584 91),Z6558,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2832,(R Z7588 u85 85),Z2832,Z2832⟩,Z3763⟩,⟨⟨(R u91 Z977 91),(R Z5503 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1882 37),(R Z7094 u128 128),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2974 121),(R Z7732 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4140⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4424,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6122,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),(R Z7233 u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3331⟩,⟨⟨Z475,Z4620,Z475,Z475⟩,⟨Z1500,(R Z6400 u128 128),Z1500,Z1500⟩,⟨(R u52 Z2660 52),(R Z7491 u85 85),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3603⟩,⟨⟨(R Z747 u16 16),Z5188,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1631 u16 16),(R Z6618 u104 104),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u52 Z2864 52),(R Z7635 u104 104),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3830⟩,⟨⟨(R (R Z1063 u5 5) u22 22),Z5594,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R u101 Z1902 101),(R Z7113 u111 111),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7761 u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4188⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4470,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1357,Z6158,Z1357,Z1357⟩,⟨(R Z2404 u48 48),(R (R Z7267 u104 104) u111 111),(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3415⟩,⟨⟨(R u91 Z550 91),Z4688,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1530,Z6452,Z1530,Z1530⟩,⟨(R u101 Z2734 101),(R Z7521 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3644⟩,⟨⟨(R Z878 u85 85),Z5405,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1726,(R Z7040 u85 85),Z1726,Z1726⟩,⟨(R (R Z2907 u116 116) u128 128),Z7657,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩,Z3881⟩,⟨⟨Z1152,Z5747,Z1152,Z1152⟩,⟨(R u101 Z1997 101),Z7134,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z3142 121),(R (R (R Z7811 u104 104) u111 111) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z4244⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4530,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1389 91),(R Z6209 u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2573,Z7333,Z2573,Z2573⟩,Z3465⟩,⟨⟨(R Z640 u5 5),Z4726,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1548,(R Z6492 u128 128),Z1548,Z1548⟩,⟨Z2797,(R Z7554 u110 110),Z2797,Z2797⟩,Z3706⟩,⟨⟨Z924,(R Z5452 u22 22),Z924,Z924⟩,⟨Z1813,Z7059,Z1813,Z1813⟩,⟨(R u121 Z2939 121),Z7688,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4100 u76 76)⟩,⟨⟨(R Z1200 u85 85),Z5828,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2134,(R (R Z7162 u110 110) u128 128),Z2134,Z2134⟩,(R (R Z3205 u110 110) u128 128),(R Z4320 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1248 u72 72),Z5942,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u112 (R u108 Z2250 108) 112),Z7212,(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,Z3273⟩,⟨⟨(R u65 Z434 65),Z4584,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1455,Z6362,Z1455,Z1455⟩,⟨(R u52 Z2648 52),(R (R Z7371 u104 104) u110 110),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3570⟩,⟨⟨Z690,Z5117,Z690,Z690⟩,⟨(R u91 Z1591 91),Z6563,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2850,(R (R Z7596 u85 85) u128 128),Z2850,Z2850⟩,Z3811⟩,⟨⟨Z989,(R Z5507 u22 22),Z989,Z989⟩,⟨(R u101 Z1889 101),(R Z7098 u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2978 121),Z7738,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4436,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1325,Z6128,Z1325,Z1325⟩,⟨(R u101 Z2320 101),(R Z7240 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3372⟩,⟨⟨Z491,Z4636,Z491,Z491⟩,⟨Z1506,(R Z6410 u85 85),Z1506,Z1506⟩,⟨(R u52 Z2664 52),(R Z7499 u85 85),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3616⟩,⟨⟨(R u80 Z753 80),(R Z5218 u22 22),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u80 Z1644 80),(R Z6624 u104 104),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2868,Z7641,Z2868,Z2868⟩,Z3840⟩,⟨⟨(R Z1068 u5 5),Z5614,(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨Z1958,Z7118,Z1958,Z1958⟩,⟨(R Z3075 u44 44),(R Z7773 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4496,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1367 27),Z6164,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u121 Z2523 121),(R Z7285 u111 111),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3434⟩,⟨⟨(R u91 Z558 91),Z4698,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1535,Z6460,Z1535,Z1535⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7526 u111 111),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3656⟩,⟨⟨(R Z904 u22 22),Z5414,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1737 u38 38),Z7044,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R (R Z2911 u104 104) u116 116) u128 128),(R (R Z7662 u104 104) u111 111),(R (R (R Z2911 u104 104) u116 116) u128 128),(R (R (R Z2911 u104 104) u116 116) u128 128)⟩,(R Z4052 u76 76)⟩,⟨⟨Z1180,Z5751,Z1180,Z1180⟩,⟨(R u57 Z2067 57),(R Z7139 u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3150 121),(R (R Z7835 u110 110) u111 111),(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z4252⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4538,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1395 27),(R Z6241 u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2586,(R Z7338 u111 111),Z2586,Z2586⟩,Z3496⟩,⟨⟨Z647,(R Z4917 u76 76),Z647,Z647⟩,⟨Z1552,(R Z6509 u110 110),Z1552,Z1552⟩,⟨Z2801,Z7564,Z2801,Z2801⟩,Z3716⟩,⟨⟨Z932,(R Z5461 u22 22),Z932,Z932⟩,⟨Z1818,Z7066,Z1818,Z1818⟩,⟨(R u121 Z2943 121),(R Z7696 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4108 u76 76)⟩,⟨⟨Z1210,Z5857,Z1210,Z1210⟩,⟨(R Z2141 u44 44),(R Z7171 u128 128),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R (R Z3210 u110 110) u128 128),(R Z4328 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24145 ok24145)
