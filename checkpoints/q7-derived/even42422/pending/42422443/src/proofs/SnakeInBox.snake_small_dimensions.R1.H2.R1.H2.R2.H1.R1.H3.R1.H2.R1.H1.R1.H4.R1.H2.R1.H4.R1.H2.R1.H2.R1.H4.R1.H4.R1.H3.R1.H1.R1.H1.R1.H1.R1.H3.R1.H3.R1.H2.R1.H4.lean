import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s22903 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125359358771296) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 1153019921904435236) (lf 26941055082509) (lf 26941055082509)) (node (lf 7852433477) (lf 96767358402586) (lf 7852433477) (lf 7852433477)) (lf 140203773386943)) (node (node (lf 9961593097067773902854) (lf 8265096200508301541416) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 417811) (lf 6936615357632695353352) (lf 417811) (lf 417811)) (node (lf 15504023779) (lf 1071944679627259936) (lf 15504023779) (lf 15504023779)) (lf 3195163)) (node (node (lf 51131384569883) (lf 8855464081656258527296) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 738675003700232204) (lf 33539064504349) (lf 33539064504349)) (node (lf 68727060930605) (lf 140752387571806) (lf 68727060930605) (lf 68727060930605)) (lf 3309929)) (node (node (lf 11208532131) (lf 1466380) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 122053039210508) (lf 70922862469153) (lf 70922862469153)) (lf 8389566565) (lf 95668115193886))) (node (node (node (lf 1335443) (lf 8486258962213521129496) (lf 1335443) (lf 1335443)) (node (lf 61026184060967) (lf 17181335680) (lf 61026184060967) (lf 61026184060967)) (node (lf 8120967193) (lf 1044919782925172762) (lf 8120967193) (lf 8120967193)) (lf 70927023611969)) (node (node (lf 14295474329) (lf 7084360466799689891884) (lf 14295474329) (lf 14295474329)) (node (lf 466983) (lf 720650714417987592) (lf 466983) (lf 466983)) (node (lf 134155989721314) (lf 846766894463025188) (lf 134155989721314) (lf 134155989721314)) (lf 3211569)) (node (node (lf 86441664369572614550765582) (lf 8265105231896812109908) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714830349899516968988) (lf 87967104499724) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 110621361574202983892762670) (lf 8560289146082511536176) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3391859)) (node (node (lf 8412526040113556504708) (lf 16577052686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 6051252710184853962766) (lf 141300197695665) (lf 141300197695665)) (lf 2040055) (lf 117659019165736))) (node (node (node (lf 9597689991) (lf 6641602571436743295004) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 127550328700979) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492372788973043740) (lf 738678305993293856) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224751809)) (node (node (lf 14429642899) (lf 8412724198492798189612) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 130851011411976) (lf 2023575) (lf 2023575)) (node (lf 66527500755045) (lf 9445777891021384646692) (lf 66527500755045) (lf 66527500755045)) (lf 3440961)) (node (node (lf 122606218043535) (lf 9298240002412830916708) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 12616957964) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129722695729) (lf 122052099670084) (lf 62129722695729) (lf 62129722695729)) (lf 3309953)) (node (node (lf 26940786647049) (lf 135800021680154) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503909065) (lf 9530343438) (lf 15503909065) (lf 15503909065)) (lf 8523833435) (lf 139649520484396))) (node (node (node (lf 110512261111941) (lf 9150593952646429409308) (lf 110512261111941) (lf 110512261111941)) (node (lf 106114751783085) (lf 140754065293420) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843297) (lf 8781442900588476366880) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 50029859676187) (lf 8486313017503677579310) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 74774039003144) (lf 16711622809) (lf 16711622809)) (node (lf 136904835899561) (lf 130854501072956) (lf 136904835899561) (lf 136904835899561)) (lf 3178845)) (node (node (lf 10625756967207516209176) (lf 846751500763291656) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 103360267517964) (lf 12953575599) (lf 12953575599)) (node (lf 2056437) (lf 122053039210588) (lf 2056437) (lf 2056437)) (lf 123155503644696)) (node (node (lf 128104984289445) (lf 135800424333344) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449731087) (lf 1044913185855602702) (lf 7449731087) (lf 7449731087)) (lf 141304224719037) (lf 123158187999296)))) (node (node (node (node (lf 286727) (lf 139653010145376) (lf 286727) (lf 286727)) (node (lf 59926672416781) (lf 1466436) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134423) (lf 10335649818) (lf 14430134423) (lf 14430134423)) (lf 9445881518900173848766)) (node (node (lf 10604372102) (lf 9371954888128416448552) (lf 10604372102) (lf 10604372102)) (node (lf 1466515) (lf 6051225685288554807304) (lf 1466515) (lf 1466515)) (node (lf 59930162520101) (lf 11006410788) (lf 59930162520101) (lf 59930162520101)) (lf 3211553)) (node (node (lf 51131384569869) (lf 9298276011418640646208) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 84666958954508) (lf 68723570860061) (lf 68723570860061)) (node (lf 13429788191944845590572) (lf 17180917868) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260781)) (node (node (lf 55528088969251) (lf 12013043724) (lf 55528088969251) (lf 55528088969251)) (node (lf 96718788228420168508112928) (lf 1071984262045827084) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 16712114405) (lf 13423067166))) (node (node (node (lf 4630585349) (lf 9150359763266782461976) (lf 4630585349) (lf 4630585349)) (node (lf 97318524477583) (lf 135801497944112) (lf 97318524477583) (lf 97318524477583)) (node (lf 8255152219) (lf 1044919782925369370) (lf 8255152219) (lf 8255152219)) (lf 70926889525345)) (node (node (lf 810733705035399300) (lf 9371756731943835041836) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1564857) (lf 738665110243147784) (lf 1564857) (lf 1564857)) (node (lf 134155989721252) (lf 8781496945983028166692) (lf 134155989721252) (lf 134155989721252)) (lf 3391797)) (node (node (lf 105014166282395) (lf 9298185950421209350228) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021045) (lf 1153009474127265804) (lf 139100906021045) (lf 139100906021045)) (node (lf 139654084813030) (lf 8781695110963702595632) (lf 139654084813030) (lf 139654084813030)) (lf 3408249)) (node (node (lf 6912548903) (lf 98415820898318) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 90169483231246) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2039929) (lf 136350717116456))) (node (node (node (lf 10134610055) (lf 7084360458003596869660) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688749) (lf 140754065293380) (lf 62125695688749) (lf 62125695688749)) (node (lf 105785658228184424664186958) (lf 103364830920736) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9482770506747171700928)) (node (node (lf 18143619768329) (lf 9371954890327439704108) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362543145) (lf 8191147077034557440008) (lf 4362543145) (lf 4362543145)) (node (lf 66527500754985) (lf 11811717168) (lf 66527500754985) (lf 66527500754985)) (lf 3195205)) (node (node (lf 8191210140627843104918) (lf 9372063014101892137072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808193998979228) (lf 15570108428) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16175194345) (lf 140746079043652) (lf 16175194345) (lf 16175194345)) (lf 1026937269984591883)) (node (node (lf 31339370061833) (lf 12013797408) (lf 31339370061833) (lf 31339370061833)) (node (lf 15436791942) (lf 792711605917188110) (lf 15436791942) (lf 15436791942)) (lf 17114816699) (lf 123156980039726))) (node (node (node (lf 7379454317793297612932) (lf 9298275991627431346204) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607919) (lf 738665108095467528) (lf 132504104607919) (lf 132504104607919)) (node (lf 8657838175) (lf 87967104794656) (lf 8657838175) (lf 8657838175)) (lf 3195149)) (node (node (lf 102815008792731) (lf 8265006135112823734324) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 1044909887320719368) (lf 105016045559963) (lf 105016045559963)) (node (lf 9150666052579048063144) (lf 15570108484) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293533)) (node (node (lf 123708011454623) (lf 74774777200648) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 6174572556) (lf 12819325087) (lf 12819325087)) (node (lf 2056439) (lf 1153049056546455644) (lf 2056439) (lf 2056439)) (lf 92369446043676)) (node (node (lf 101716705222793) (lf 792723702357032996) (lf 101716705222793) (lf 101716705222793)) (node (lf 16175079625) (lf 6051252716781923729434) (lf 16175079625) (lf 16175079625)) (lf 139105000128700) (lf 138551351017536)))) (node (node (node (node (lf 548883) (lf 138554572243056) (lf 548883) (lf 548883)) (node (lf 59927477723149) (lf 15570722920) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120885333) (lf 792718204060696602) (lf 8120885333) (lf 8120885333)) (lf 70927023841393)) (node (node (lf 1204243) (lf 9298185926231953539112) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 693629113969360904) (lf 103916265447589) (lf 103916265447589)) (node (lf 57731139018789) (lf 11006738468) (lf 57731139018789) (lf 57731139018789)) (lf 3326241)) (node (node (lf 12684894365) (lf 1080987069293920352) (lf 12684894365) (lf 12684894365)) (node (lf 35738221912093) (lf 84669643309068) (lf 35738221912093) (lf 35738221912093)) (node (lf 62129856929839) (lf 999895880608284720) (lf 62129856929839) (lf 62129856929839)) (lf 3211631)) (node (node (lf 88255274378863047984037892) (lf 127555362160652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744817) (lf 1153052355081388044) (lf 141300197744817) (lf 141300197744817)) (lf 16980549845) (lf 138549069316126))) (node (node (node (lf 1122437) (lf 8265105198911463276568) (lf 1122437) (lf 1122437)) (node (lf 131403519221903) (lf 103366106054716) (lf 131403519221903) (lf 131403519221903)) (node (lf 68725718605853) (lf 999883786920116250) (lf 68725718605853) (lf 68725718605853)) (lf 70926621089857)) (node (node (lf 954862087519223940) (lf 9150449846254446313516) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1564851) (lf 9445471630853560107016) (lf 1564851) (lf 1564851)) (node (lf 16040927463) (lf 1071946878650187812) (lf 16040927463) (lf 16040927463)) (lf 3473719)) (node (node (lf 105014166282383) (lf 9150666047623862812768) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138589) (lf 90164517175308) (lf 106115557138589) (lf 106115557138589)) (node (lf 1974385) (lf 1071960072789721148) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 15503532199) (lf 1071955127135223822) (lf 15503532199) (lf 15503532199)) (node (lf 9445602263833815416992) (lf 8560027918612425900046) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 141303956185273) (lf 105564659515436))) (node (node (node (lf 1368199) (lf 9297996768450533867548) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 1044957171353976926) (lf 35737416605737) (lf 35737416605737)) (node (lf 105785658223678075989245982) (lf 127554087092256) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162371)) (node (node (lf 10805780631) (lf 9371972904725949218860) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 846751502910849032) (lf 12416622761) (lf 12416622761)) (node (lf 66528037642281) (lf 11812044848) (lf 66528037642281) (lf 66528037642281)) (lf 3342661)) (node (node (lf 35736342749213) (lf 806222407751811080) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 96761587040268) (lf 4362592287) (lf 4362592287)) (node (lf 16175194289) (lf 1153043558988234820) (lf 16175194289) (lf 16175194289)) (lf 1135039055815114819)) (node (node (lf 97318121824421) (lf 98417028661280) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638012041) (lf 846754799835119630) (lf 15638012041) (lf 15638012041)) (lf 68727732019293) (lf 139649654702126))) (node (node (node (lf 122891) (lf 8264916056523206393896) (lf 122891) (lf 122891)) (node (lf 8855301943827497320616) (lf 74771354189832) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 70925010313249) (lf 1153009474127560736) (lf 70925010313249) (lf 70925010313249)) (lf 3326221)) (node (node (lf 102265051635858) (lf 8265006138411358617658) (lf 102265051635858) (lf 102265051635858)) (node (lf 9224227824150620029082) (lf 8560289124092278980616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9150666052578913616040) (lf 14898937948) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3277151)) (node (node (lf 1008894837821505688) (lf 999873892053663752) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 130849266237452) (lf 17114325151) (lf 17114325151)) (node (lf 2056419) (lf 8781695136252470034526) (lf 2056419) (lf 2056419)) (lf 105563585773596)) (node (node (lf 6789194545579406164104) (lf 1112492473059868708) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14295916691) (lf 8560009910810986151962) (lf 14295916691) (lf 14295916691)) (lf 115457138711704186634747966) (lf 15302459492)))) (node (node (node (node (lf 1204357) (lf 139654889193596) (lf 1204357) (lf 1204357)) (node (lf 12617883812) (lf 2023532) (lf 12617883812) (lf 12617883812)) (node (lf 8120885273) (lf 846761399589240858) (lf 8120885273) (lf 8120885273)) (lf 70927023808609)) (node (node (lf 10403111059) (lf 9150666016837537234984) (lf 10403111059) (lf 10403111059)) (node (lf 16443220149) (lf 8781343808202534502408) (lf 16443220149) (lf 16443220149)) (node (lf 107598678076773038304280612) (lf 792723700545093668) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227941)) (node (node (lf 52229017165851) (lf 1117018065336205412) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 10737680396) (lf 68723570810925) (lf 68723570810925)) (node (lf 110621361578709332567834670) (lf 999895880608481328) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3342703)) (node (node (lf 6641602578041397330052) (lf 693632411363393550) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557105825) (lf 6936669404126758780942) (lf 106115557105825) (lf 106115557105825)) (lf 9298276040562678857908) (lf 98967321215016))) (node (node (node (lf 1006706695) (lf 8855464059666025971736) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731410598) (lf 12013240388) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68725718556701) (lf 9445804907121590779930) (lf 68725718556701) (lf 68725718556701)) (lf 116061638510497148122693696)) (node (node (lf 10671562903) (lf 1080973873275338796) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 9127559176) (lf 1564823) (lf 1564823)) (node (lf 16040911015) (lf 1071946878650384420) (lf 16040911015) (lf 16040911015)) (lf 3309885)) (node (node (lf 122606218076311) (lf 9372063005305799114848) (lf 122606218076311) (lf 122606218076311)) (node (lf 103915996946589) (lf 90167201529868) (lf 103915996946589) (lf 103915996946589)) (node (lf 70926084202601) (lf 103361341521980) (lf 70926084202601) (lf 70926084202601)) (lf 3441023)) (node (node (lf 15503581351) (lf 135800021352474) (lf 15503581351) (lf 15503581351)) (node (lf 1459221260487139394) (lf 9530015758) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1121531563521933496) (lf 125355869110316))) (node (node (node (lf 1188972292462395396) (lf 1135017067730141212) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11216124826914795126824) (lf 1153049059969204328) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 140202699579551) (lf 792721499911225376) (lf 140202699579551) (lf 140202699579551)) (lf 3416479)) (node (node (lf 12416458905) (lf 9372026947921477763116) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 8781496930589865377800) (lf 12953526425) (lf 12953526425)) (node (lf 132506789404901) (lf 12617220156) (lf 132506789404901) (lf 132506789404901)) (lf 3260747)) (node (node (lf 10625612834976808796184) (lf 12013600776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341883) (lf 96764271394828) (lf 8523341883) (lf 8523341883)) (node (lf 17248952497) (lf 130849266565188) (lf 17248952497) (lf 17248952497)) (lf 92369177608216)) (node (node (lf 128104984289447) (lf 87968916930592) (lf 128104984289447) (lf 128104984289447)) (node (lf 876635) (lf 999877188910612494) (lf 876635) (lf 876635)) (lf 68727329366109) (lf 105565599039546))) (node (node (node (lf 1206988891270258698) (lf 8265006128515753967656) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1080969475564863656) (lf 74774038544392) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 141302345490593) (lf 1153009474127757344) (lf 141302345490593) (lf 141302345490593)) (lf 3260687)) (node (node (lf 33537319477275) (lf 8855446067257749012544) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026797) (lf 9445777875628221857800) (lf 35738222026797) (lf 35738222026797)) (node (lf 68727060930667) (lf 17180917852) (lf 68727060930667) (lf 68727060930667)) (lf 3457381)) (node (node (lf 1008911880453062808) (lf 1071955126732570632) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738221944865) (lf 7248510988) (lf 35738221944865) (lf 35738221944865)) (node (lf 1859763) (lf 1153052355081388140) (lf 1859763) (lf 1859763)) (lf 131951865233436)) (node (node (lf 8560118009301034123400) (lf 135800692441124) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5704933445) (lf 738675005847797786) (lf 5704933445) (lf 5704933445)) (lf 141304358887647) (lf 123159530176596))))) (node (node (node (node (node (lf 155653) (lf 131956428636256) (lf 155653) (lf 155653)) (node (lf 59926672416805) (lf 12013928496) (lf 59926672416805) (lf 59926672416805)) (node (lf 16376307922) (lf 10335322138) (lf 16376307922) (lf 16376307922)) (lf 9445881521099734106334)) (node (node (lf 9961593105863866925062) (lf 8412724196293774934056) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1482931) (lf 639585918440816648) (lf 1482931) (lf 1482931)) (node (lf 15504007331) (lf 9445804910420125663264) (lf 15504007331) (lf 15504007331)) (lf 3277083)) (node (node (lf 33537319477261) (lf 9150666030031676768320) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 10334978060) (lf 68723570860085) (lf 68723570860085)) (node (lf 13429788193594314408036) (lf 15570141288) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178861)) (node (node (lf 15235063971) (lf 2023436) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241712) (lf 1071978764487606284) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8389566517) (lf 98966650126366))) (node (node (node (lf 89070240841860) (lf 8855193843688383250456) (lf 89070240841860) (lf 89070240841860)) (node (lf 61027123601455) (lf 96761587064880) (lf 61027123601455) (lf 61027123601455)) (node (lf 1549291054145634328) (lf 84669643653146) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 70926889590897)) (node (node (lf 12147957893) (lf 8264952087519248678956) (lf 12147957893) (lf 12147957893)) (node (lf 516135) (lf 90169080578056) (lf 516135) (lf 516135)) (node (lf 127558718603428) (lf 846766896073637924) (lf 127558718603428) (lf 127558718603428)) (lf 3309873)) (node (node (lf 86441664369572064459407374) (lf 9150548947436481200212) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557187757) (lf 1044923081459761164) (lf 106115557187757) (lf 106115557187757)) (node (lf 132507192058031) (lf 999895881548021808) (lf 132507192058031) (lf 132507192058031)) (lf 3424627)) (node (node (lf 8412526040113757855876) (lf 78069889392654) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197695649) (lf 87970459942926) (lf 141300197695649) (lf 141300197695649)) (lf 2089207) (lf 123156577386536))) (node (node (node (lf 10134560903) (lf 6862963500321660567580) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 127555362160708) (lf 1450033) (lf 1450033)) (node (lf 12839492374438441811996) (lf 8560027928508030550048) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224555201)) (node (node (lf 10671546503) (lf 8486511174787770613804) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 140746616209416) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 57731273498665) (lf 1071946878650515492) (lf 57731273498665) (lf 57731273498665)) (lf 3522881)) (node (node (lf 122608365592719) (lf 9372026978707803340900) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 557068) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70926084186161) (lf 127550328897604) (lf 70926084186161) (lf 70926084186161)) (lf 10469531676)) (node (node (lf 57727649128485) (lf 738678303241830432) (lf 57727649128485) (lf 57727649128485)) (node (lf 15436792008) (lf 130851414065166) (lf 15436792008) (lf 15436792008)) (lf 8523833403) (lf 105564793733166))) (node (node (node (lf 756688309476966532) (lf 9298167905236374257692) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 132503030849709) (lf 1153052358504087662) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510338141) (lf 846764697050382368) (lf 6510338141) (lf 6510338141)) (lf 3227913)) (node (node (lf 85232590831888008332066826) (lf 7084387492795500675124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9150449853405299277976) (lf 1071931485487398920) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 132506789159081) (lf 140750105870396) (lf 132506789159081) (lf 132506789159081)) (lf 3195229)) (node (node (lf 123705863954589) (lf 846751504722788360) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 1044938474622779404) (lf 12953575583) (lf 12953575583)) (node (lf 2007267) (lf 1071978764487606364) (lf 2007267) (lf 2007267)) (lf 131951596797976)) (node (node (lf 101716168319113) (lf 12013830180) (lf 101716168319113) (lf 101716168319113)) (node (lf 1843401) (lf 1152999578523107342) (lf 1843401) (lf 1843401)) (lf 140754468946164) (lf 125357211287616)))) (node (node (node (node (lf 548871) (lf 131956697071716) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 1466460) (lf 33538124849165) (lf 33538124849165)) (node (lf 14967038103) (lf 792718201376342042) (lf 14967038103) (lf 14967038103)) (lf 9408965512754617893054)) (node (node (lf 11678113926) (lf 8486529186987256873000) (lf 11678113926) (lf 11678113926)) (node (lf 1482805) (lf 84671522357256) (lf 1482805) (lf 1482805)) (node (lf 55531981545509) (lf 11006607396) (lf 55531981545509) (lf 55531981545509)) (lf 3244321)) (node (node (lf 10805813403) (lf 9372062987713613070400) (lf 10805813403) (lf 10805813403)) (node (lf 35738221977645) (lf 84668569567244) (lf 35738221977645) (lf 35738221977645)) (node (lf 13429788193594314358828) (lf 140753461313646) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3309933)) (node (node (lf 55528357437477) (lf 16576446476) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691421873) (lf 1153049056546455564) (lf 106115691421873) (lf 106115691421873)) (lf 16712114389) (lf 116558836432926))) (node (node (node (lf 2483134469) (lf 7896161310237346398232) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 135801498075184) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241869851) (lf 84669643849754) (lf 6241869851) (lf 6241869851)) (lf 70926889525313)) (node (node (lf 954848893111255172) (lf 7084387488397454164012) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1515687) (lf 738665111853760520) (lf 1515687) (lf 1515687)) (node (lf 1892455) (lf 90166128050212) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 122606352326811) (lf 9150593984532266614870) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399599773) (lf 11006148620) (lf 103916399599773) (lf 103916399599773)) (node (lf 131957436235950) (lf 1071953475720282160) (lf 131957436235950) (lf 131957436235950)) (lf 3449251)) (node (node (lf 11342766243) (lf 135799216242702) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545760) (lf 738668408778031118) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8658034793) (lf 95669054717996))) (node (node (node (lf 11208351879) (lf 9297969746852769595420) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 12013371484) (lf 35737416622121) (lf 35737416622121)) (node (lf 105784551419033653416149022) (lf 10737975328) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9482770506746634698944)) (node (node (lf 1677910025) (lf 8486529189186280128556) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 8560081958509419560968) (lf 4362543129) (lf 4362543129)) (node (lf 66528037642341) (lf 11811913776) (lf 66528037642341) (lf 66528037642341)) (lf 3227973)) (node (node (lf 8191210140627843104910) (lf 9372081028500401651824) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 884748) (lf 1564735) (lf 1564735)) (node (lf 132507192074417) (lf 1044957166320730180) (lf 132507192074417) (lf 132507192074417)) (lf 1080987063388209219)) (node (node (lf 57727649128457) (lf 10738393120) (lf 57727649128457) (lf 57727649128457)) (node (lf 1908937) (lf 8191147080333092323342) (lf 1908937) (lf 1908937)) (lf 139654890217658) (lf 126455514972206))) (node (node (node (lf 900812294652502150) (lf 9372062967922403770396) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 106114751766697) (lf 9126903816) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510338081) (lf 1044923081460056096) (lf 6510338081) (lf 6510338081)) (lf 3244301)) (node (node (lf 837756402579759250) (lf 9298023803242437673012) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 138001394393243) (lf 74774039199752) (lf 138001394393243) (lf 138001394393243)) (node (lf 8855486620552901755048) (lf 884804) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342685)) (node (node (lf 123708011454621) (lf 74772965122056) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 122052099473420) (lf 17114325179) (lf 17114325179)) (node (lf 2023651) (lf 130849266565212) (lf 2023651) (lf 2023651)) (lf 94568469331996)) (node (node (lf 128105521225897) (lf 846766893926080548) (lf 128105521225897) (lf 128105521225897)) (node (lf 16107962568) (lf 87971265249306) (lf 16107962568) (lf 16107962568)) (lf 140754468896956) (lf 139650862661696)))) (node (node (node (node (lf 548899) (lf 139654083887216) (lf 548899) (lf 548899)) (node (lf 103915728511141) (lf 15570231400) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167513) (lf 8781442897289941483546) (lf 5839167513) (lf 5839167513)) (lf 70927023841377)) (node (node (lf 1237139) (lf 9371972902526925963304) (lf 1237139) (lf 1237139)) (node (lf 12685090997) (lf 693629115579973640) (lf 12685090997) (lf 12685090997)) (node (lf 64328745918533) (lf 130852890460196) (lf 64328745918533) (lf 64328745918533)) (lf 3359011)) (node (node (lf 103364831715482) (lf 1117015866312949856) (lf 103364831715482) (lf 103364831715482)) (node (lf 68723839311917) (lf 1071941381091704844) (lf 68723839311917) (lf 68723839311917)) (node (lf 69826572574823) (lf 1044931877553078320) (lf 69826572574823) (lf 69826572574823)) (lf 3260783)) (node (node (lf 88255274414894044227608580) (lf 12013371404) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197744801) (lf 6051225688587089690638) (lf 141300197744801) (lf 141300197744801)) (lf 16443547861) (lf 139648580960286))) (node (node (node (lf 11074084997) (lf 9150548914451132366872) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 1071960077420576828) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057749) (lf 8781650062872800903194) (lf 68725987057749) (lf 68725987057749)) (lf 70926620958785)) (node (node (lf 954862087519273092) (lf 9298023798844391161900) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1466535) (lf 96766150443016) (lf 1466535) (lf 1466535)) (node (lf 131407277777063) (lf 1153011673150816292) (lf 131407277777063) (lf 131407277777063)) (lf 3359035)) (node (node (lf 122606352326799) (lf 9298240000213807661152) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557073053) (lf 90166127788044) (lf 106115557073053) (lf 106115557073053)) (node (lf 62129856946281) (lf 1153024867290349628) (lf 62129856946281) (lf 62129856946281)) (lf 3441021)) (node (node (lf 11745419427) (lf 10335182874) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 738668411462385678) (lf 565315) (lf 565315)) (lf 1153058410315284712) (lf 13423181868))) (node (node (node (lf 1122313) (lf 900825489059872796) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 135804585082974) (lf 62125695672361) (lf 62125695672361)) (node (lf 140202833862871) (lf 10738303008) (lf 140202833862871) (lf 140202833862871)) (lf 3227907)) (node (node (lf 10268893321) (lf 9150620983040286703660) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 8191201120230085984264) (lf 12416622745) (lf 12416622745)) (node (lf 13282160193960349040680) (lf 130853695766576) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162443)) (node (node (lf 53328528777241) (lf 693629112828510216) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523358271) (lf 96763197653004) (lf 8523358271) (lf 8523358271)) (node (lf 17248952553) (lf 127550597431364) (lf 17248952553) (lf 17248952553)) (lf 1135043453861691459)) (node (node (lf 92919941079177) (lf 87968916733984) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 846754801445732366) (lf 745551) (lf 745551)) (lf 70926889492573) (lf 105565196386356))) (node (node (node (lf 221195) (lf 8412490009113151242280) (lf 221195) (lf 221195)) (node (lf 1080961229026328744) (lf 74772964802568) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8657838113) (lf 1044923081460252704) (lf 8657838113) (lf 8657838113)) (lf 3162383)) (node (node (lf 102265185853586) (lf 9298023806540972556346) (lf 102265185853586) (lf 102265185853586)) (node (lf 1126004372998078618) (lf 999873891315466248) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449976939) (lf 15570108508) (lf 7449976939) (lf 7449976939)) (lf 3318163)) (node (node (lf 8265006124671624773784) (lf 1044933528968298504) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 140746078846988) (lf 1581121) (lf 1581121)) (node (lf 2056403) (lf 1071978764487721054) (lf 2056403) (lf 2056403)) (lf 13423050780)) (node (node (lf 8560118009301034123428) (lf 90164517298212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430134419) (lf 720660610022637594) (lf 14430134419) (lf 14430134419)) (lf 115457138711704186634616894) (lf 16107765872)))) (node (node (node (node (lf 1335429) (lf 7084252369413516525592) (lf 1335429) (lf 1335429)) (node (lf 103365905588388) (lf 15972810803) (lf 103365905588388) (lf 103365905588388)) (node (lf 8120967253) (lf 8781496940485470027802) (lf 8120967253) (lf 8120967253)) (lf 70927023808577)) (node (node (lf 10537345171) (lf 9298275998224501112872) (lf 10537345171) (lf 10537345171)) (node (lf 16443154597) (lf 87970057289736) (lf 16443154597) (lf 16443154597)) (node (lf 107598678058756990325784612) (lf 8191147092427720228900) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3309861)) (node (node (lf 52229017165839) (lf 1117019164847833190) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810909) (lf 792721498568917004) (lf 68723570810909) (lf 68723570810909)) (node (lf 110620845065368920025317422) (lf 1044931877553274928) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3482023)) (node (node (lf 8412526040113757855906) (lf 9529876494) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728433) (lf 693632412504244238) (lf 141300197728433) (lf 141300197728433)) (lf 991351) (lf 105564391079976))) (node (node (node (lf 1543577607) (lf 8855473066865280729112) (lf 1543577607) (lf 1543577607)) (node (lf 1071953480082833550) (lf 7986708548) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12839492374438441861204) (lf 90170691190816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304359002361)) (node (node (lf 10268893319) (lf 8265096202707324796972) (lf 10268893319) (lf 10268893319)) (node (lf 2023615) (lf 122054918258696) (lf 2023615) (lf 2023615)) (node (lf 9076870068535266394278) (lf 1153011673151012900) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3350935)) (node (node (lf 105014032031887) (lf 8855473108646722584676) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 1071946878649925644) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129856913457) (lf 1071960072789917756) (lf 62129856913457) (lf 62129856913457)) (lf 3539327)) (node (node (lf 1384489) (lf 84669643513882) (lf 1384489) (lf 1384489)) (node (lf 1459212463387459588) (lf 9530212366) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1153058410315186360) (lf 131952938975276))) (node (node (node (lf 9740061028098481635332) (lf 8412670146501176623132) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11216124835161333678124) (lf 130853897093228) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 139653010940118) (lf 792721501521838112) (lf 139653010940118) (lf 139653010940118)) (lf 3547567)) (node (node (lf 12416393353) (lf 9298276000423524368428) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 74772965261320) (lf 16711688377) (lf 16711688377)) (node (lf 132506789404841) (lf 122058407919676) (lf 132506789404841) (lf 132506789404841)) (lf 3293515)) (node (node (lf 10625756950164884652056) (lf 9127780360) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228243487) (lf 1071953475719790604) (lf 4228243487) (lf 4228243487)) (node (lf 1153054011731804336) (lf 140746079174724) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 98966247473176)) (node (node (lf 128104447402121) (lf 1044923081459916832) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328519692063621130) (lf 1044913185855406094) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 68726792364093) (lf 123157785346106))) (node (node (node (lf 9887652997285959254020) (lf 1026930677478359080) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 434227) (lf 1071931485486940168) (lf 434227) (lf 434227)) (node (lf 17248821409) (lf 1044923081728786464) (lf 17248821409) (lf 17248821409)) (lf 3293455)) (node (node (lf 51129505521691) (lf 9150593972437638709312) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026781) (lf 1071931485487726600) (lf 35738222026781) (lf 35738222026781)) (node (lf 68726792478765) (lf 127558247841886) (lf 68726792478765) (lf 68726792478765)) (lf 3359079)) (node (node (lf 2617548835) (lf 98415820259340) (lf 2617548835) (lf 2617548835)) (node (lf 70922862567473) (lf 130849266434060) (lf 70922862567473) (lf 70922862567473)) (lf 1728691) (lf 138548935098396)) (node (node (lf 8560118009301034107016) (lf 90166127910948) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 51132995625029) (lf 738675007458410522) (lf 51132995625029) (lf 51132995625029)) (lf 141304358887615) (lf 131955623329876))))) (node (node (node (node (node (lf 548869) (lf 136354475212896) (lf 548869) (lf 548869)) (node (lf 33538393350157) (lf 16577331248) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 10335518746) (lf 1761367) (lf 1761367)) (lf 9445881521099734106302)) (node (node (lf 9961593105864873598986) (lf 9150593959243499175976) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1532083) (lf 639585920051429384) (lf 1532083) (lf 1532083)) (node (lf 1876069) (lf 96768029491236) (lf 1876069) (lf 1876069)) (lf 3440927)) (node (node (lf 51129505521677) (lf 9298239982621621616704) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064438813) (lf 792718200033984524) (lf 33539064438813) (lf 33539064438813)) (node (lf 13429734148749317144620) (lf 130857453863016) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195245)) (node (node (lf 1017911383462019235) (lf 135801497583628) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268288241696) (lf 1153043558988234764) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7852564533) (lf 102265185058846))) (node (node (node (lf 872488965) (lf 7822194189957278826520) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 96765009756208) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376104027) (lf 1071941381092048922) (lf 6376104027) (lf 6376104027)) (lf 70926889590881)) (node (node (lf 12147990661) (lf 9150395803058917769260) (lf 12147990661) (lf 12147990661)) (node (lf 93696104730989123072213014) (lf 6493992579054663139336) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1099005867797004452) (lf 8560136017098110894116) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326257)) (node (node (lf 88521357615255) (lf 8412724220483030745172) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187741) (lf 87968178241548) (lf 106115557187741) (lf 106115557187741)) (node (lf 140203907735727) (lf 8781650074967428808752) (lf 140203907735727) (lf 140203907735727)) (lf 3473779)) (node (node (lf 2751782947) (lf 98415820701710) (lf 2751782947) (lf 2751782947)) (node (lf 141300197630113) (lf 6493974567954688507918) (lf 141300197630113) (lf 141300197630113)) (lf 2023655) (lf 125355600674856))) (node (node (node (lf 11208302727) (lf 7084324429206577840156) (lf 11208302727) (lf 11208302727)) (node (lf 26941189365801) (lf 127551335628868) (lf 26941189365801) (lf 26941189365801)) (node (lf 1826911) (lf 738678307067035680) (lf 1826911) (lf 1826911)) (lf 141303419248833)) (node (node (lf 14429708439) (lf 8855446056262632734764) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 792708305771692040) (lf 4362543157) (lf 4362543157)) (node (lf 66528037642343) (lf 1153011673151143972) (lf 66528037642343) (lf 66528037642343)) (lf 3547567)) (node (node (lf 7010483411371519295630) (lf 9150666050922397696102) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401632412) (lf 753676) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13577380161132323209264) (lf 7248511044) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 12885450816)) (node (node (lf 31338833158153) (lf 738678307805233184) (lf 31338833158153) (lf 31338833158153)) (node (lf 14362935430) (lf 140747018862606) (lf 14362935430) (lf 14362935430)) (lf 17114833147) (lf 13423198254))) (node (node (node (lf 900803497552822404) (lf 9371954881531346681884) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783081) (lf 693629111150673928) (lf 106114751783081) (lf 106114751783081)) (node (lf 70925010329693) (lf 846764698124124192) (lf 70925010329693) (lf 70925010329693)) (lf 3326217)) (node (node (lf 85232590957989897477251082) (lf 8264979113515059462196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 1152996279988027400) (lf 1531963) (lf 1531963)) (node (lf 136904835670185) (lf 753732) (lf 136904835670185) (lf 136904835670185)) (lf 3244381)) (node (node (lf 106113677910169) (lf 74771354509320) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 103361341259788) (lf 17114341567) (lf 17114341567)) (node (lf 2007251) (lf 127550597431388) (lf 2007251) (lf 2007251)) (lf 136349643374616)) (node (node (lf 128105521160357) (lf 16577232932) (lf 128105521160357) (lf 128105521160357)) (node (lf 1974473) (lf 1044913186124136462) (lf 1974473) (lf 1974473)) (lf 1153060609606975676) (lf 131954281152576)))) (node (node (node (node (lf 155659) (lf 136354743648356) (lf 155659) (lf 155659)) (node (lf 59927477723173) (lf 14899634270) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108007568553951382) (lf 792718202986954778) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105473)) (node (node (lf 11678236815) (lf 8855464068462118993960) (lf 11678236815) (lf 11678236815)) (node (lf 93091568025198314593337380) (lf 6493947543058389352456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 59930430971973) (lf 122056797306916) (lf 59930430971973) (lf 59930430971973)) (lf 3277089)) (node (node (lf 103914654638235) (lf 9372081002112122585152) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977629) (lf 999883785980035084) (lf 35738221977629) (lf 35738221977629)) (node (lf 1957999) (lf 846773494217146416) (lf 1957999) (lf 1957999)) (lf 3342701)) (node (node (lf 55528894308389) (lf 12013240332) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421857) (lf 130849266565132) (lf 106115691421857) (lf 106115691421857)) (lf 16712114357) (lf 123155906297886))) (node (node (node (lf 4630618117) (lf 8265096191712208519192) (lf 4630618117) (lf 4630618117)) (node (lf 105015240155279) (lf 1071955129416925232) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376087579) (lf 1071941381092245530) (lf 6376087579) (lf 6376087579)) (lf 70926889394241)) (node (node (lf 954862087519273106) (lf 9297996777246626889772) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1515671) (lf 8191093033839028895752) (lf 1515671) (lf 1515671)) (node (lf 13208400238713586335782) (lf 999889283538518052) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3408183)) (node (node (lf 88521357582479) (lf 8855464099248444571744) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021037) (lf 792723697592205324) (lf 139100906021037) (lf 139100906021037)) (node (lf 139654084812974) (lf 103360267583548) (lf 139654084812974) (lf 139654084812974)) (lf 3187075)) (node (node (lf 11745435815) (lf 1044933529370951694) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595480224) (lf 738668410388643854) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 113643749955258445950943288) (lf 98967589650476))) (node (node (node (lf 1171591) (lf 7084387479601361141788) (lf 1171591) (lf 1171591)) (node (lf 62125695688745) (lf 130853897093212) (lf 62125695688745) (lf 62125695688745)) (node (lf 105785658228184424664186910) (lf 10738171936) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 9482770504547611443392)) (node (node (lf 2214797321) (lf 9150611975841031946284) (lf 2214797321) (lf 2214797321)) (node (lf 3825541145) (lf 8781442887394336833544) (lf 3825541145) (lf 3825541145)) (node (lf 62129454227497) (lf 122057602613296) (lf 62129454227497) (lf 62129454227497)) (lf 3260741)) (node (node (lf 8191210140627843072142) (lf 9372081032898448162936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592315) (lf 15972810764) (lf 4362592315) (lf 4362592315)) (node (lf 17248952559) (lf 122053039210564) (lf 17248952559) (lf 17248952559)) (lf 1135030259721961539)) (node (node (lf 57728185999369) (lf 16577200160) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646729) (lf 8560081961807954444302) (lf 1646729) (lf 1646729)) (lf 2072701) (lf 131953073193006))) (node (node (node (lf 900812294652502148) (lf 9372080982320913285148) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132504104607913) (lf 792708304429219848) (lf 132504104607913) (lf 132504104607913)) (node (lf 8657838173) (lf 87968178536480) (lf 8657838173) (lf 8657838173)) (lf 3260685)) (node (node (lf 86871888846994) (lf 9150593965840568942644) (lf 86871888846994) (lf 86871888846994)) (node (lf 855787295844221082) (lf 1071931485487595528) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9150634525732254580904) (lf 15972810820) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162463)) (node (node (lf 123708011454617) (lf 74774777397256) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 127550328700940) (lf 12819226783) (lf 12819226783)) (node (lf 2023635) (lf 140746079174748) (lf 2023635) (lf 2023635)) (lf 95667980976156)) (node (node (lf 128104984289417) (lf 846775147242684452) (lf 128104984289417) (lf 128104984289417)) (node (lf 5704933395) (lf 6936696432321592819738) (lf 5704933395) (lf 5704933395)) (lf 2089087) (lf 14228717652)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138555109113976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11812577444) (lf 16577790056) (lf 11812577444) (lf 11812577444)) (node (lf 8120967255) (lf 846761396904886298) (lf 8120967255) (lf 8120967255)) (lf 70927023841345)) (node (node (lf 1269907) (lf 8855473075661373751336) (lf 1269907) (lf 1269907)) (node (lf 12416622757) (lf 8191047997842755108872) (lf 12416622757) (lf 12416622757)) (node (lf 64328745918501) (lf 140748495257636) (lf 64328745918501) (lf 64328745918501)) (lf 3391779)) (node (node (lf 1302559) (lf 1135030264822464608) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 1153006175592333324) (lf 68723839311901) (lf 68723839311901)) (node (lf 69826438291535) (lf 96764271558704) (lf 69826438291535) (lf 69826438291535)) (lf 3285391)) (node (node (lf 99517145063587) (lf 130853897093132) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557171377) (lf 84671925010446) (lf 106115557171377) (lf 106115557171377)) (lf 16443547829) (lf 94569274638376))) (node (node (node (lf 1351813) (lf 9150593950447406153752) (lf 1351813) (lf 1351813)) (node (lf 131404458745999) (lf 1112519962461585468) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332555767837) (lf 1044919783193903130) (lf 53332555767837) (lf 53332555767837)) (lf 70926084087873)) (node (node (lf 2080579607) (lf 9371810775139363586092) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 103363220307976) (lf 1466519) (lf 1466519)) (node (lf 15638257831) (lf 999889283538714660) (lf 15638257831) (lf 15638257831)) (lf 3391803)) (node (node (lf 122608365609119) (lf 9372026976508780085344) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472877) (lf 999889283538255884) (lf 139101174472877) (lf 139101174472877)) (node (lf 70926084202605) (lf 999902477678247996) (lf 70926084202605) (lf 70926084202605)) (lf 3359103)) (node (node (lf 15503515811) (lf 12013748250) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 96766553096206) (lf 680003) (lf 680003)) (lf 9445854497302812360888) (lf 116559775957036))) (node (node (node (lf 9740061028098481635332) (lf 8265006121918684200988) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446957) (lf 127555362193512) (lf 62126769446957) (lf 62126769446957)) (node (lf 123710025162911) (lf 130852622024736) (lf 123710025162911) (lf 123710025162911)) (lf 3252619)) (node (node (lf 88520954929289) (lf 9371981911925203976236) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 8560136001704948105224) (lf 16711622837) (lf 16711622837)) (node (lf 13282196222757368004648) (lf 140749300564016) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195211)) (node (node (lf 53330676293661) (lf 693629117391912968) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228341807) (lf 999895880608120844) (lf 4228341807) (lf 4228341807)) (node (lf 141303419314353) (lf 1071984262045827140) (lf 141303419314353) (lf 141303419314353)) (lf 1144050653250650179)) (node (node (lf 128104447402149) (lf 87967104655392) (lf 128104447402149) (lf 128104447402149)) (node (lf 876623) (lf 8191201123528620867598) (lf 876623) (lf 876623)) (lf 70926889492541) (lf 13423247412))) (node (node (node (lf 1206980094170578948) (lf 9150359772062875484200) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1080969475564880044) (lf 999873890375270408) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 17248821471) (lf 87968178733088) (lf 17248821471) (lf 17248821471)) (lf 3211535)) (node (node (lf 1286173) (lf 9150593969139103825978) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 8781650052977196253192) (lf 1548349) (lf 1548349)) (node (lf 7449960547) (lf 884828) (lf 7449960547) (lf 7449960547)) (lf 3342687)) (node (node (lf 1008911880453079196) (lf 1112516660436992008) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738356260897) (lf 122052099670028) (lf 35738356260897) (lf 35738356260897)) (node (lf 2056371) (lf 1153049056546488424) (lf 2056371) (lf 2056371)) (lf 123155772080156)) (node (node (lf 8560081976655523119240) (lf 98417297096740) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1744981) (lf 90170288537626) (lf 1744981) (lf 1744981)) (lf 115457101795695841518534718) (lf 16644636792)))) (node (node (node (node (lf 1204359) (lf 900805697581842456) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 15973376110) (lf 1433647) (lf 1433647)) (node (lf 6510256153) (lf 84668569911322) (lf 6510256153) (lf 6510256153)) (lf 70927023743073)) (node (node (lf 12147957907) (lf 9372080988917983051816) (lf 12147957907) (lf 12147957907)) (node (lf 9002857885867424759972) (lf 6493974564656153624584) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 128108474425509) (lf 792723701618835492) (lf 128108474425509) (lf 128108474425509)) (lf 3375401)) (node (node (lf 52228882915343) (lf 1135039060915486832) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570745373) (lf 846764694902669324) (lf 68723570745373) (lf 68723570745373)) (node (lf 110621361578709332567638062) (lf 96764271755312) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3539313)) (node (node (lf 8412490009117514285188) (lf 12013649934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728417) (lf 693632414114856974) (lf 141300197728417) (lf 141300197728417)) (lf 1040503) (lf 13423149096))) (node (node (node (lf 2617319431) (lf 6346391615862070296604) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176731410574) (lf 16576643140) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12839366271999406669852) (lf 6493992592248802672672) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358969537)) (node (node (lf 14429659287) (lf 8412670155297269645356) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 127552476479496) (lf 1368215) (lf 1368215)) (node (lf 1908841) (lf 8560289139485441769508) (lf 1908841) (lf 1908841)) (lf 3375425)) (node (node (lf 122606218076303) (lf 9150621013826612281444) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905906333) (lf 1153011673150554124) (lf 139100905906333) (lf 139100905906333)) (node (lf 70926084202545) (lf 8560289152679581302844) (lf 70926084202545) (lf 70926084202545)) (lf 3211649)) (node (node (lf 22542605918217) (lf 98416626335770) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459221259480481796) (lf 122055320911886) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8523849851) (lf 136350985551916))) (node (node (node (lf 1188972293469052934) (lf 8412724189696705167388) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11216124835161333661736) (lf 135805658841196) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123160269340830) (lf 8560081971703559094304) (lf 123160269340830) (lf 123160269340830)) (lf 3383707)) (node (node (lf 101715631349897) (lf 9372062976718496792620) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 999873890375729160) (lf 12416524441) (lf 12416524441)) (node (lf 136904835915977) (lf 127555966140476) (lf 136904835915977) (lf 136904835915977)) (lf 3342667)) (node (node (lf 10625756967207516225564) (lf 16577003528) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341855) (lf 1153018270220419084) (lf 8523341855) (lf 8523341855)) (node (lf 111830139851395718072385586) (lf 1153052355081388100) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 105563317338136)) (node (node (lf 101716705222821) (lf 1044923082466983968) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449862223) (lf 78072573886478) (lf 7449862223) (lf 7449862223)) (lf 114852675792889672658419772) (lf 13423345728))) (node (node (node (lf 1171471) (lf 1035937876733116456) (lf 1171471) (lf 1171471)) (node (lf 483379) (lf 1152996279987568648) (lf 483379) (lf 483379)) (node (lf 140752589668512) (lf 8781695102167609573408) (lf 140752589668512) (lf 140752589668512)) (lf 3326223)) (node (node (lf 33537051025421) (lf 9298167925027583557696) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 9529573388) (lf 68723839311931) (lf 68723839311931)) (node (lf 68727060930661) (lf 14899052638) (lf 68727060930661) (lf 68727060930661)) (lf 3457383)) (node (node (lf 6644080675) (lf 98417028366348) (lf 6644080675) (lf 6644080675)) (node (lf 70922862567457) (lf 140746079043596) (lf 70922862567457) (lf 70922862567457)) (lf 9224480056518695862450) (lf 139648446742556)) (node (node (lf 1417261) (lf 98417297293348) (lf 1417261) (lf 1417261)) (node (lf 6241820741) (lf 8560027925209495666714) (lf 6241820741) (lf 6241820741)) (lf 141304358756543) (lf 138552693194836))))) (node (node (node (node (node (lf 155655) (lf 138553498501216) (lf 155655) (lf 155655)) (node (lf 59927477755949) (lf 12617932860) (lf 59927477755949) (lf 59927477755949)) (node (lf 14967038163) (lf 127553684439066) (lf 14967038163) (lf 14967038163)) (lf 9445881521099733975230)) (node (node (lf 81605370723245044522893318) (lf 9298167911833444024360) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1466531) (lf 8559928836122088685576) (lf 1466531) (lf 1466531)) (node (lf 59930162520133) (lf 103365099356196) (lf 59930162520133) (lf 59930162520133)) (lf 3178785)) (node (node (lf 51131384602653) (lf 9372026958916594040896) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860077) (lf 846761396367736844) (lf 68723570860077) (lf 68723570860077)) (node (lf 13429788193594314407980) (lf 140753058660456) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244397)) (node (node (lf 1351717) (lf 103366105989132) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288176160) (lf 127550597431308) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16980582645) (lf 105563719991326))) (node (node (node (lf 2483101701) (lf 8264916047727113371672) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 135801497747504) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241869907) (lf 1153006175592677402) (lf 6241869907) (lf 6241869907)) (lf 70926889590849)) (node (node (lf 14295670941) (lf 9297969755648862617644) (lf 14295670941) (lf 14295670941)) (node (lf 1515699) (lf 6936714436824497684488) (lf 1515699) (lf 1515699)) (node (lf 134155788370084) (lf 846766897147379748) (lf 134155788370084) (lf 134155788370084)) (lf 3375413)) (node (node (lf 88521357615247) (lf 9150593983432754987092) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399665325) (lf 1071944679626637324) (lf 103916399665325) (lf 103916399665325)) (node (lf 140203773452463) (lf 1044931877821808688) (lf 140203773452463) (lf 140203773452463)) (lf 3252619)) (node (node (lf 3154452519) (lf 78073312083982) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 720654010268516366) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2023639) (lf 131952670539816))) (node (node (node (lf 1122439) (lf 6862999529118679597084) (lf 1122439) (lf 1122439)) (node (lf 35737416622125) (lf 140749501890628) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825364451359) (lf 96767761055776) (lf 69825364451359) (lf 69825364451359)) (lf 9482770506747171700960)) (node (node (lf 1253401) (lf 9150593961442522431532) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 792708307382304776) (lf 8120639541) (lf 8120639541)) (node (lf 62129454243881) (lf 103365904662576) (lf 62129454243881) (lf 62129454243881)) (lf 3178821)) (node (node (lf 8191075032088930599054) (lf 9298276037806919712880) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298010295745849426076) (lf 14898937868) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141303419363561) (lf 130849266434116) (lf 141303419363561) (lf 141303419363561)) (lf 138551887888451)) (node (node (lf 57727112224777) (lf 10737836064) (lf 57727112224777) (lf 57727112224777)) (node (lf 15436677254) (lf 792711604306575374) (lf 15436677254) (lf 15436677254)) (lf 16980598971) (lf 116559910174766))) (node (node (node (lf 900812293645844612) (lf 9298185919634883772444) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030849705) (lf 720650709317550088) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332690051105) (lf 8781496943784004911136) (lf 53332690051105) (lf 53332690051105)) (lf 3178765)) (node (node (lf 85232590957988797898440714) (lf 9297996781644673400884) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11585104751533025091634) (lf 999873890375925768) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9150666052579048063176) (lf 14898937924) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277149)) (node (node (lf 123705863954585) (lf 98415418048520) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 1071960072789655564) (lf 12819325103) (lf 12819325103)) (node (lf 2007219) (lf 1071984262045827164) (lf 2007219) (lf 2007219)) (lf 86871887822876)) (node (node (lf 128104447385737) (lf 792723697793630244) (lf 128104447385737) (lf 128104447385737)) (node (lf 1974497) (lf 9445777878926756741134) (lf 1974497) (lf 1974497)) (lf 140754468946108) (lf 136352327729216)))) (node (node (node (node (lf 286739) (lf 136355548954736) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 15570108467) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510272597) (lf 8560081968405024210970) (lf 6510272597) (lf 6510272597)) (lf 70927023841401)) (node (node (lf 95668115988614) (lf 9150611973642008690728) (lf 95668115988614) (lf 95668115988614)) (node (lf 11363716799950966136882) (lf 6936669400828223897608) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 59930430971941) (lf 127554355527716) (lf 59930430971941) (lf 59930430971941)) (lf 3293473)) (node (node (lf 12684861595) (lf 1026937276695609428) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311925) (lf 1044919782924828684) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129856929895) (lf 96763197816880) (lf 62129856929895) (lf 62129856929895)) (lf 3162479)) (node (node (lf 88253503491431971867082756) (lf 122057803939852) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691323553) (lf 140746079174668) (lf 106115691323553) (lf 106115691323553)) (lf 16980549861) (lf 131951999451166))) (node (node (node (lf 4630814725) (lf 9150539907251877609496) (lf 4630814725) (lf 4630814725)) (node (lf 131404458762415) (lf 1112519961656279088) (lf 131404458762415) (lf 131404458762415)) (node (lf 51133398294557) (lf 8560289133987883630618) (lf 51133398294557) (lf 51133398294557)) (lf 70926621089889)) (node (node (lf 954862087250788484) (lf 8412580083304722071596) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 2023609) (lf 738665112927502344) (lf 2023609) (lf 2023609)) (node (lf 15638257891) (lf 90167201792036) (lf 15638257891) (lf 15638257891)) (lf 3424567)) (node (node (lf 122606352326807) (lf 9298185957018279116896) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138605) (lf 846766893925957644) (lf 106115557138605) (lf 106115557138605)) (node (lf 1144046262788341934) (lf 1044938474622844988) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3219847)) (node (node (lf 11342766215) (lf 1112516660839645198) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 8191093037137563779086) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 136905641238713) (lf 102266124582956))) (node (node (node (lf 1237127) (lf 900822190524940316) (lf 1237127) (lf 1237127)) (node (lf 62126769446959) (lf 130849870561372) (lf 62126769446959) (lf 62126769446959)) (node (lf 105785658228184424664121374) (lf 122056528871456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9482761497348356702400)) (node (node (lf 3825410057) (lf 9298185928430976794668) (lf 3825410057) (lf 3825410057)) (node (lf 12953526453) (lf 846751501300236296) (lf 12953526453) (lf 12953526453)) (node (lf 66527500738601) (lf 127555160834096) (lf 66527500738601) (lf 66527500738601)) (lf 3293509)) (node (node (lf 1318945) (lf 98415417589768) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 17180917772) (lf 4362592303) (lf 4362592303)) (node (lf 141303419363505) (lf 1071978764487606340) (lf 141303419363505) (lf 141303419363505)) (lf 1080989262411497539)) (node (node (lf 89464347826477860678582308) (lf 87965494042656) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15638012041) (lf 792711606990929934) (lf 15638012041) (lf 15638012041)) (lf 70926889607277) (lf 138550143057966))) (node (node (node (lf 106507) (lf 1026930676807270430) (lf 106507) (lf 106507)) (node (lf 864788446912544936) (lf 846751500762972168) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510321697) (lf 1071944679626932256) (lf 6510321697) (lf 6510321697)) (lf 3293453)) (node (node (lf 102265185861787) (lf 9298167918430513791028) (lf 102265185861787) (lf 102265185861787)) (node (lf 1126004373065261234) (lf 1152996279988224008) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9150666052579047833768) (lf 17180917828) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211615)) (node (node (lf 864779649745649816) (lf 999873890375589896) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 7248314380) (lf 17114325167) (lf 17114325167)) (node (lf 2023603) (lf 1153052355081388124) (lf 2023603) (lf 2023603)) (lf 102265050841116)) (node (node (lf 128105521160329) (lf 846766897885577252) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430150867) (lf 720660608948895770) (lf 14430150867) (lf 14430150867)) (lf 70927023726687) (lf 15034024032)))) (node (node (node (node (lf 1106053) (lf 139654620758136) (lf 1106053) (lf 1106053)) (node (lf 12617908397) (lf 1466476) (lf 12617908397) (lf 12617908397)) (node (lf 6510272537) (lf 846761398515499034) (lf 6510272537) (lf 6510272537)) (lf 70927023808625)) (node (node (lf 1728659) (lf 9150620980841263448104) (lf 1728659) (lf 1728659)) (node (lf 12685058213) (lf 693629116653715464) (lf 12685058213) (lf 12685058213)) (node (lf 59930162274341) (lf 792723698934480932) (lf 59930162274341) (lf 59930162274341)) (lf 3457315)) (node (node (lf 18144022454287) (lf 1035953272043389028) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 738678302235164684) (lf 33538661785629) (lf 33538661785629)) (node (lf 110621361578709332567834702) (lf 1071953475719954480) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3309935)) (node (node (lf 125905692565667) (lf 140749501890572) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557171361) (lf 6493947546356924235790) (lf 106115557171361) (lf 106115557171361)) (lf 16443416757) (lf 95668786282536))) (node (node (node (lf 1105927) (lf 8486529178191163850776) (lf 1105927) (lf 1105927)) (node (lf 855780697969049742) (lf 6174572595) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 68725987057693) (lf 1071941381092376602) (lf 68725987057693) (lf 68725987057693)) (lf 116061638510497148659695712)) (node (node (lf 2080563219) (lf 1035937877001551916) (lf 2080563219) (lf 2080563219)) (node (lf 1564839) (lf 9127362568) (lf 1564839) (lf 1564839)) (node (lf 16040911075) (lf 90167201988644) (lf 16040911075) (lf 16040911075)) (lf 3522875)) (node (node (lf 87421577519247) (lf 9298276029010826690656) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472861) (lf 1044925280483049484) (lf 139101174472861) (lf 139101174472861)) (node (lf 62129856946225) (lf 1044938474623041596) (lf 62129856946225) (lf 62129856946225)) (lf 3383707)) (node (node (lf 11745419399) (lf 98416626008090) (lf 11745419399) (lf 11745419399)) (node (lf 811075) (lf 103363622961166) (lf 811075) (lf 811075)) (lf 1153058410315284664) (lf 123156845821996))) (node (node (node (lf 1188963496369373188) (lf 9298023790048298139676) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62126769446953) (lf 1071984262649856104) (lf 62126769446953) (lf 62126769446953)) (node (lf 140202833862815) (lf 140748226822176) (lf 140202833862815) (lf 140202833862815)) (lf 3318163)) (node (node (lf 10805780617) (lf 9150666019036560490540) (lf 10805780617) (lf 10805780617)) (node (lf 12953526441) (lf 846751503984590856) (lf 12953526441) (lf 12953526441)) (node (lf 13282196226605860028456) (lf 12617023548) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3244363)) (node (node (lf 53330676293657) (lf 9127223304) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341791) (lf 1044931877552914444) (lf 4228341791) (lf 4228341791)) (node (lf 16175145137) (lf 1153049056546455620) (lf 16175145137) (lf 16175145137)) (lf 85772107743256)) (node (node (lf 97318121824393) (lf 98417028857888) (lf 97318121824393) (lf 97318121824393)) (node (lf 745539) (lf 8560136005003482988558) (lf 745539) (lf 745539)) (lf 70926889361469) (lf 131953475846196))) (node (node (node (lf 1206988890263601156) (lf 9371720700947792756776) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1080969475564880040) (lf 1044909887320064008) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15101321377) (lf 1071944679627128864) (lf 15101321377) (lf 15101321377)) (lf 3244303)) (node (node (lf 18143888236557) (lf 9298167921729048674362) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026805) (lf 8781695088973470040072) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255299691) (lf 15972810844) (lf 8255299691) (lf 8255299691)) (lf 3375461)) (node (node (lf 1008911880453079192) (lf 98415418376200) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356162593) (lf 127550328897548) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859795) (lf 9445804950002544263272) (lf 1859795) (lf 1859795)) (lf 125354795368476)) (node (node (lf 8560118005452542083208) (lf 90167939989540) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6241820755) (lf 6493992588950267789338) (lf 6241820755) (lf 6241820755)) (lf 141304358985951) (lf 16913072252)))) (node (node (node (node (lf 1335431) (lf 8412471985918548705304) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 16577839214) (lf 26941189316623) (lf 26941189316623)) (node (lf 8120868889) (lf 999883785980379162) (lf 8120868889) (lf 8120868889)) (lf 70927023743041)) (node (node (lf 10537345157) (lf 6862999537914772619308) (lf 10537345157) (lf 10537345157)) (node (lf 516153) (lf 8560009900915381501960) (lf 516153) (lf 516153)) (node (lf 134705812644005) (lf 8781442902787499622436) (lf 134705812644005) (lf 134705812644005)) (lf 3178801)) (node (node (lf 52231030431759) (lf 1144046260170244208) (lf 52231030431759) (lf 52231030431759)) (node (lf 95509714830349899919622172) (lf 87965493886988) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 110621361578709332299202606) (lf 1071953475720151088) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3359091)) (node (node (lf 8412526037914533249156) (lf 9530433550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115288670369) (lf 8559982882616152113166) (lf 106115288670369) (lf 106115288670369)) (lf 974951) (lf 116559507521576))) (node (node (node (lf 1543626759) (lf 6420241642551826022428) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 122057803939908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12839492374438441861148) (lf 738678304382681120) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224751841)) (node (node (lf 10671546515) (lf 9150539918246993887276) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 9127690248) (lf 2023591) (lf 2023591)) (node (lf 62129454243941) (lf 8781695104366632828964) (lf 62129454243941) (lf 62129454243941)) (lf 3408193)) (node (node (lf 122608365592731) (lf 9150666049822886068324) (lf 122608365592731) (lf 122608365592731)) (node (lf 7084401006900703232156) (lf 11811553292) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70926084186217) (lf 999902478617788476) (lf 70926084186217) (lf 70926084186217)) (lf 3277185)) (node (node (lf 26940786663433) (lf 84670382178330) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910645915652) (lf 127552879132686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8389615675) (lf 138550008840236))) (node (node (node (lf 1188972293469052932) (lf 8855446047466539712540) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318524526761) (lf 140749501890668) (lf 97318524526761) (lf 97318524526761)) (node (lf 139653010940062) (lf 792721502595579936) (lf 139653010940062) (lf 139653010940062)) (lf 3178761)) (node (node (lf 828750302635278472) (lf 9372080991117006307372) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622825) (lf 1044909887320522760) (lf 16711622825) (lf 16711622825)) (node (lf 136904835899593) (lf 12617351228) (lf 136904835899593) (lf 136904835899593)) (lf 3211609)) (node (node (lf 10625756967207516225560) (lf 1112485874110955528) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 103358656905228) (lf 12953575611) (lf 12953575611)) (node (lf 2023669) (lf 1044957166320730204) (lf 2023669) (lf 2023669)) (lf 13423018008)) (node (node (lf 97318121808009) (lf 98417028988960) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989263) (lf 1152999578522910734) (lf 6375989263) (lf 6375989263)) (lf 141304224768189) (lf 116561118134336))) (node (node (node (lf 9961448981879698046982) (lf 1117002670025932840) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 417827) (lf 78074452492296) (lf 417827) (lf 417827)) (node (lf 6913040483) (lf 9445777888822361391136) (lf 6913040483) (lf 6913040483)) (lf 3162395)) (node (node (lf 51129237069837) (lf 9371954901322555981888) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 720660604922314764) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129722662957) (lf 130856782774366) (lf 62129722662957) (lf 62129722662957)) (lf 3211625)) (node (node (lf 10699552943005363372067) (lf 98417296834572) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 35737953509409) (lf 1044957166320730124) (lf 35737953509409) (lf 35737953509409)) (lf 8121131061) (lf 94568603549726)) (node (node (lf 33538393350181) (lf 90167940186148) (lf 33538393350181) (lf 33538393350181)) (node (lf 7852499029) (lf 738675008532152346) (lf 7852499029) (lf 7852499029)) (lf 140204578824415) (lf 138552827412566))))))
set_option maxRecDepth 524288 in
private def p22903 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169c6bf440d8b4e10322b7c56f1c45374e2708dd28e271c4c378c7150de13a9e2d584d69d4b0b0c06c829501513a8e36486608d971b2c39386770dae020407083da9d4308a416147178de61c5a74fc5ef0a393a5606b8e948cab00b410784970ca93a7603886610cea015c04080c7022a05c274cc0431d313a6e1c7822f04ed3a6602282c29d2b3a540554e979c42015c1668d8a9d2b00740314e939b861412332c6bb0cc93a461078c8680db07b4035c06b002e01b2747c5db087d3a36066846f02c1363e152855d1b1e1ab20d1c1e50585066e0d1801b03353a2e025823301153a2609b82c29d0f00b432a4e8582261daa0f7c1ef058538f63258e3d0c991a0639786809bc3008405746e39bc21b8a741c217034539ce09e8e7298c72fb458e8b0701f62d825f6cbed01ee041460b4bed98c603fc5f64e8184122d0273fc1cb00b939f633086698e5e19a273dc38119c539e61048cde9cef395c3f04d339a5a174c69946e78dce1c543664e75883a1102739c0ed003a02226d6c5db0a0d227601281cb00ee36b412e467f804a19fa44dc89b110e186444e4e71808200c403142f1850a0da41784e6f8cd21cbc3308bef819a015a57fcaff020603e40838b0a95ff2fbc084810115fd2fbe59080fd17dd39b63f587e10c321f9a735c471087d39a62ed8cf69ccf0de412d46a58d761a92732c2950331398e1f7857c8e431c842ae4e61803e067272fc01f033139760dc83929cb700b424686549cb311bc21e4e578fca0fa43ee4e55819a0172719c0cd02b5198e3258e330a59017e393866300bb017c000805c9ca70ff46f64e5185720e9a1d0c0b90741393e336868d02c139360d682389c971b2434442ef850a0bba724c2e105851a4635d86909c8f0de40ae4e45842e2112721c3fd1c8311b421d4e1f88f2387a71fc5630ae217a271ec5870bd138ee2e382ee9c730b641d34e3788ca10fa71ac0d700c938ce10e837304b538c6235815c8ce31aec3384e2f818e02a2716c04101151a3638a868c9c571cbc3714e2980820222713c02500ed38962d385a308b5388e15985790975134e26983bc8cff01d433386690e5a1cbc33f866101c6001c02c4e21804a0162341c7150d05387e2fc845e8bbf177c2f0857c9b67070c6d945478a8e12c42944e1d9c2a01da70dc5db04220424283869900f1386638586e887270e4c1d182c29c2f0a2414380229c2b1a642834e138382063a6d8c025039636c2708c0c702ae01a40dd825c8d471bcc3514e0f83de036c0344e0d825a04c4161470b8de61c2a705c2dd01bd3826060840c9bb3168c1b58dd88c0f168c3034e07812a008a176c28505d9381602b86738ce61cb432f4e038072380603b8dff8cd21cbc33080568dbb1b741ed42ed86d20bb22dbc5a10b6d36e62d08db89bfb01646fdc7270cc516ee2d085ba8e0b1cbc3824d978b42365a6fccddd051d37de1708d969beb0ab415481448e6b1cdc39a4df3885a04740714df19bce01da364c72f0d9137be44c86669bdb0ecc6f4c02d1bd201d26dcc4e51b7137ae1d980771bd30eec6f3c6710d761b42359c7370d651aa61b682368cb31964354828e9bb7052c1474dbd86de14aa6c5c1cf054a362c34e4729854a36f4342428f84f60a3a301c5a30b8a180a0a5cddb0e51051e0a382b9029537960ad8de38cd2378639786888d8715c42f1465b8cb61b0a6efcc2916ee03dc63946fd8e361bf238fc5a10b1a0b542da465d8cba1c7c2ae4ddd8d7e376e39886a89bb3172430346ab8cba1aac15246fb8e6e1bea6ebc22b05850a76141829c90533214668820f167d20961088cc686ab0d542f5c5bf05cf09f4173423d8b8a181211dc23b056e08f220dc829083620922f3c5eb0ac2179a6eac5a7017a0fbc2064dd38b421624417482b850a0bb2254c5910bd1128e1528d8b0d79120e2d0882a836b16940da848309750ec6251856309510eb61d882a90759374647f89350c6224e26e7c2a9056e07da6e6c903128e18544a44dcb8b2612826e4c0df026a0b0a1d0c2d902ca037a1c8c3a107220b0a380cda9091a134e36784d30caf195c3804dc79b4e37166d48dc38e0e370639386ca9b7f0b6c2dd46df8d921cbc36f4dbd8e561aba6ddc5a11b730b7c2dd4835891a14fc49f41fb83f60ae4304483389ae1c1439786fe906315842b9840283f7168c20685730c0507d60fa82ab03f520be16f85b8882310444178833081e20d2416c2e10b7520ae17085b88823105441884111059105620a841b105536de0dc8481097536d62c485b288b3031422c8371081a15cc3034db3805608046d8c0771b5f09646d6c6690e5e1a826d5c0890116019c03280c506da0b740d84da98766123401483bc8cab01dc33586550d960ef26d3c48d0a0936963368da38e2a1b9a6d0c3b3092e00bc1de4d9f804e071c02c4d9d8d9e1a6e379869a9b370894041409f8056027c03b4d998bb6142203bc06f00ed365e2c385b6810701c40414d9583da019a6c9c2df03e1364616c83ae9b1f1cc43904d8d8a6e14126c5c7370d5536260ef80669b0f079c0334d858cce360e3968672928b035416148998e5a19fa34cc70b0de619ba04fc1910cd61c9c34c409b8136027c01141b18b4a06c41614897913225142668896913312fc26188989b0306c425d4d7f817a10326bec1eb03b20b0a6bdc04f0791) (q (ReplayFast.packedGroup 6 0x82403c40c3818602e40324fb9805a3e1a7dbcda308853ed62f7844e9c2b385403d4fb38dce11027d8c0d9073e05e27d7c3fd1f5b0eec373843c9e0b035c018838f07320e7c7828e9901263bba7d5c12701113ea60938e28834f009401c87410102388402b835b016a09140d3872a9f4f036c7d2c29301513e8e337867b00ee00040404fa181fe3e7e01680749f3b06e425d4f9b8046385c0d982c29f330b8406f4f97802e007c0d04f95846a3e4e098808c9ef30f3c02387309d0f19343258587105d246e015848f1ef124661d98e86922f0134045487f98d2174c63642f181d20bc243ec91710fe21f4260887a922f246426784c9122d246648d84c312313e462e286069c6f109471b4f8f80563e3610780769f17000403a4f5386e2182a6d5cf531ca5152e2a58daa9f1300947c3c10500e93b2e765865e87b70f6c6d1843a9f0b042c0958e529f0716842744f81841e337a7bfc13301113d4676084251ea13df61d282789ef700947bcc5050d3201da7bbc42b0d613dd60a8825a9ee7360c34f4f71896a0b0a7b7c0291d653db604982c29dfb002402c4d9d9dfa112a0c8cd9d03213dae0148f6987fa396437383ba9ecf199402c4141828202227b2c01d015d3d8e0178497077d3d866d18e588dcb396437086e511323704071800307753ca60668f289ebf112c20283c49ebb08940424f5b9eb60eea392c047078e1c941e24d9b87c2366a7adc6e71db93d662e984710885166e163859a9eaf0af411c4f5589760f227a9c36901e1128e25183829ea3368c1ed4f4f9dba3c847a6c67d0dd53ca601c8f289cb30ff472c4f4b892e1b7a767c3f51d9d36360208ea103ae036c73846df89e63632211c3bb0dbe108a0f7c1db03dd3d262168f4787ba1ab2750c0891d42022a7a2cf0700f53d0e119823505853d060208e5a9e7f104c0ad4f3d8282050c1614ea186da3a8276ec4671db93cee04a80f09e7319843348e3a9e6f0aa40a44f35885a038a799c04900960b0a744c13b1d113cc601c8e6e8d0710ac08b868301c53cbe06d8e989e5b007c0cf4f2b822a0202794c11b08d63c840ad8f278d1a19e2792c65f1b063c82791c05105853c861ef811b01013c7e0408d8500e93c760668e969e3700b42468f199e0e01d278bc465087513ae25884ea9e2b080403b40b38b1a02ca789c03100c93c461fe87229e1f0f7c08e80848b2f02a42cb80aa9e1b04cc7144f0b85a20a72784c02d0402124403b8f079bce0ef2782c0a901563c0e2cb829c9e03035c72d4eff8b5614e426b4efd8d621bba77dc57708193be61ef87409def06ec02c40b385aa16da056c0b3003202b277ac025038e3b5c7518e209de739f403b4dab9b5608c47458131025a38346be839f04ed3bc60938eb88d770d9c35d4eef83ae018a776c64f0c9a3bae2e2860a9dd314ec6d846f9890212ea24cc4990df21b52152c6fd05493b9e044804905853b961f7840c9d770f8475d4ee383960164770cea307753b7e21580e69dbb109421e494581ba2512760c4251d813b6e3688ed98ce201d276bc49107793b560148ed39b823aca2a3c5f90a8d3b4602380649d9f37041dd4ecd8bf2116a765cd8301011a0e341867901013b261fa83ba9d8f174c2a1850a9d8b15dc2534ec389620f0a760c46308793afe2e985430a0d3af674c80629d7700e46cd4eb98216394a75bc1ed04ed3ad60168eb387fa0eea758c18100453abe21580e48e7717d417386b78d6e1cea756c3d9087d1cfe085873e9d5717e43254ea5806a3a92754c8990856038c00886ac9cb700cc72d4e978072015a72dc1df00c5394e04a80ec9c77009403a4e238462022a707c02d077537ce258852a9bdb00e40404de98412389a6e4c0d101b20b0a6d5c23101191d0601c80828e7f025405545c988be0dae2e4836b05dd16b608e85ad000e020239bc4f3044a1472398c4b1078d075e0eb81e905851cbe02680888e5b00e43338d83010505fe0bf86d48e57009474b44d38766134a393c0b91b911c960208daa8e4701bc6f44721840e3a0238dc06f1ca51c561d98e5a8e1f01bc6f6465587661952362c0311c1d16b60398df283f7168c0fd441588421052256c59f09590eee1d983ba877f0ecc1df43b987660ee21dec3b30779166e2cd85ac8be716742f945f58b3a17d22f8c59d0be1039e03980e681cb01cc07240e380e6038a042c07101090a3613d828c80ff01c403f408780e2021a040c071010101d6037807480f301bc03c407b80de01ea35dc2851c751ade36286b68abb1cac2ae46978e561a5a33ec6bb0cf91ac639786b082ff1c6c0bf46f98e361be2379c7310e41194e39886528d6b1cc435a46938e6e1a4a376c6f30e811ae637986b88db71c5439f40158e4e0052356c72d0d59194639686508db31cb438746d78e5a1bb22aec7230ab91b56392855c87b71b641ed46d38dae0f6a358c6d507b51abe36d83da8d5b1b4c1ed42a58d620a9234bc6af05491a5635682a482ff1a5c0bf46938d2605fa329c69502fd005632980148ca3194400a4df78b4237da704c3f31c1108f62d1823c88b3168c22c482d8b4220b26dac5a11b6936fe2d08dbe905f16844174db78b4a36da179c28505e5182e2d1860a8c0b168c30245b98b4216e22dac5a10b6916ce2d085b28c13168c3044d818b4a360225dc5a50975061614381849aff) (ReplayFast.packedGroup 6 0xa460ee8290a10b10b408c80e4868f0a0c1428346a1070a2414280f0a1030ff46f5444f822a17b4227507f827a022283ec1e300c541e604a810f20f141ee04a9079806a0a5c05850778b0a3a9283ac13301190a46148819aa0e70134839872e9dcf38347735073879241c62d380c505853e0e2d28f829f8f0b5c0fb4e9f87ba3a7a0ebc04103ae01847e34ff781a639c2204c10516c903060608408832300bc0c84ea984223fda341c0fb0d0537be0398ea8862f03fc6f74301862e0c0248dc20f123541be0148bee8e6f14dc39b4e1b80de386a6cac3d11b2909ee013827a82970b1c0a545fd88f217f2493c211124d2cbe17a8b2e904b08244124fa780623e9a748c2111d213b5e0178ed68d27009c76b465384fe1a4a2dec27f0ca50d4e1a985bc895b130c2564f99817a3e6270fc12b1c3d3a4e74983bc8c7f18fc6fb4e098b4e3822836c297033541ae40b87eb0c4e2062834c39904f1361e0198d869b13011c1e68d8889d302cc274414d81720532833c361047d419629b851aa0c704940b75061812a4044011501583ce01aa225c42508953d860828f611f71005600a86769c2700d47094409817a102480a4edf8062035c39f427d850209f476f4dbd9b7a14a281cc3d100da155c0f6903907d5417e094838f02e93e966e48fa4a00f00d48034e13852e16146e4892084f709fc13d8e129e97080c7a542e9821a0ba409480ea9c6b00c471a4087822a08740434d898066362282ec6c90e21416e1fe8ec0a0b337ac36386d11b0619940d3505780723a7204ec09d00453b5676a866aa0ab00e47905053816613c2828c03717dd413e212843ea09b041438d504b84121c52792c0391e4a2fba7b3c1cb1ece36a2824c58b0b65411e10c87b2a08b0f7c7af419183220ef2806c11b07be119c212900ca0870254079504187be02027b3cf670da13d1e2ab83ea9c5310947a346bb89e614cc28245f18082388a061c0411c52030c7164359865a1aea146c3590b860b9c35b85f082970a340a5859a98c702540754aff824a3ae22c2c0511d610a3e2c2828e8d672bfc63146a78d661a9a81fc29703413e061b382368b07160c147428d8afe0a3238ec64105b6365a32dc65b0e39321e6438f81168140f605c8144a077161c2d9503982da09e22f9c36f0c1116f630a85bd0be540de1a1903586ce0bca819c3670a593bbe09781351ddd40c62c48482a0270f848094f8d805a3e346f38f629fff0dbc7c84def88563ffc6f780789e73009401c8f3900b11cc61e587308b1b163416a85b8853b0b542c6829ca05f087413b502d9b821b4a061c36d00ca019c06180db035a0b0a815c0f51ca51c4e2c584828bfb17f409a845e8893147c3898448a01b403422546f58cfa1bd2814c3330759409e0828078a04b0964164825a9e2b00ac78a50238382080412e46ab80761aaa33fc06f0cfd408601d8054a03f01340114be587be2f927b9cf7304b13a361bc81071d19196634a85850cb140761f780aea027404c041501b808e019a80cc231122d3b2e7658056a02f035c03550158b2e100c0554e61802e3982809c67b0e2e1472808c01f036a0f1a807c3cd008e0f1a806c6f50cfa0202805c11702ba1a2434386811b06021403f83d3000e038a04cc099024a03b2804c1071c8d401e14b8198a00b01343985003821e39ca800c111073a0d227ffc0ff01c53ff66d280789ff7077c13c4ff982c61cba7fbc5db09e63852256c1a909593fd601a8297033e008414381811d4912b623f84ac9fe70cd42f344f789e613dc24c4ff1885603ec0714fef820e119c2128e8e9ebf109436b8d8308ce3c8408d80371ebd3bd601c8ef49fdb070402c4feb841201da7f3cda9091a3f9a7f4c3bb0dce10ea7f3c6cf0e16140a7f2c3ef018a103276cc43f1db21baa7f1c0ff0e353f86099872e9fbf37041dc4fdd872a077413c4fdb820a3f067e080789e47013c7914fd98aae13c27ebc0fd0b591aae01e86aa9bc300d46f081a09177231c20f88ba9fab00a478e4fd385de03c27e8c18b18893f3e07b8f9e9f9b01341e243ab85b20eaa7e5c2b90552037a700c039004a38027b2c035015e3cb6010819e9bdb3cb40314d0d80623d94031405f80be19aa5f2c11d1bd92ece0dd805c976316442f148ab88ae22861b88608908321045d58bb1091a2eca420c8410922125c5f2484197ba123c5ed431786220c5c18288e2861b0c34180884105ee2112180c30d05f60c04450489f9a06210e1088cdc861b210c44f830d11552cbe102882519a122b645681ff9a1a07fa456c8ad104a2cfa456cb2f16b1229e7e588b3114e0bdc4564fcb9f9622ac18188a09f970bf4187889e9f930e740ba4f19805a01da702c0391c0a020a686c209165d329e24b848f16d916b644c8d8307be16b25b2c02d1e312cbe5978d0d04163272597c2050402329a0ffcb2f16ca07fc59c4fc7817e008a59bcb37092e2e1a7e2c03900fd2cbe1048203040e2cba2cdc57f0b3537ae0168dea9dc716942d18528925700e402c492781fa01e2491c04f078d248601a80a88833024c054441580523b8a208c411082a106420b8413124d1066491841d1255105620f8415083224827b6c035015a02ac1418f6c9f87082429b85069ec33d843364ed39da619aa7e0cda508793efe1fe843a9cb310ac07d8e589f7b0db411c4fbb81ee))) (q (ReplayFast.packedGroup 6 0x37ac24283f509d23d92389c5d501fa385232fc399223d04be09783cd17ad15f62d085a30c991176769807a82e7035c0b9435b8ad61282138c21320d905ce0238e5a825f44640978173074a156423d8271225a156423d83b1074a00b455c8abd091a0ef436686d11b4619c403d80f501fe05e422e90e507b22a2c1fe8f850876118c55d427186b607f413c8275037608742be41738ab205ca05ac3e10072199c3358d831bf6020404180b500ad05ce88c812f0cbe12341d2802d077a1b3c385865708f609c438981fd04f205cc0dd8be1158207f413c81d103ba09d4108822f12ba256455a82c3022244cc0bc471388f600b41de86d10ce20e94713807b01ea03fc08481790e2643948668ee312b22ad4545809505d2384a389c5cd08ba40c4327427188f60e9413881fd02e62ae2138c48d005a0ef436886711c4e2ae20b9c48d005a0ef436886650d8e360c01c80571e36016406380f5037605cc11382708cbf1c4c0fe83a508f609e413a81bb043a2af42bec0391e72388407a865f02ea360c2be4713a1021c4a4d7ce9b1bad1c4e1d2847b06b62ba2097c12f1f8a44640978841123111762e68439086e193c3898924825f156422e812f09e62f0a097c3a5025e123401683bd0d9e1c2c32b845d135e07f413c81bb08f62ecc5e15133817205d25f0c4f3176714cc26b85030b521734327445d805a04bc24683bd0da219943668da3135e08440fe83a50a9e26844ce8a7f176e11ec7ee827904ea2eec0e8822f058602f45de905b03fa03d45d9412fa2322efa05ec12f02ee02f422e4bd78ab244a24d7c715135d2e7e27985331b8d26be88c83a508f626bc5f04a87842642524d7c035135e2a1c4d6802d1ede1b44338807b01ea042407f817917ae2e7c06880d9012a0ba42c282c2975319545d451318bda192a897c06f0d9e1b1c368870b0d5a19c4284843100f544b61078aa2a2571954551512988f60faa893c3cf20354496016912387fa44860848de6a23f084c13c4ea982123aa288ec4810b1e13c288dc0ff1e713f161078ba8975b0ff45d6472b87fa2f4a297c5fb0a5d120627884ef0902129a1adc02d00ee199c6c1866b1bf600e402b80c700b206ec0bb8277044f045410e8fc4816b02d41ad82270e5540be01c86610cea38843a081bb205d44662aa911788f644561e583ea8afb045403f449f9ede2eea24ec49f093a15f2889c1051cd5439e1fe8aee9cd7174c73545178b3a167c28b40c39ce601340188e17018542b614b90aca1ab00b41de8e0f090a4352489c0b312254076704901d08193fd60888ff4a14743e43334f3f808241f40198f0d1ce6428c87345198382017c78a4353895a0d4c28c440f881e3cfa888c0f702b5413e233904e9b4f13cc2998da682ff09fc0bf510f8ba638526d7c183004513de6d78fea89eb13d427b44518bda1142886c2cf0585442e2428918a21308046485107809a0f1c882c91703723ef2881d0f90d8d43fe1fe90fea2030ff421581010bb643fe7d98f6ea1fb1b1c7b750fb89e643e61ee908aa1ef025c20150f59c32142a879c1150e5d43c6044801d01520b3c0b750ef852a02b2876c2070bb6142a0f7c1ef128a01aa875c42d0d621c42874c5db020210fa873c9170e5e04c47068f9b037238241e4507d8066037483e50e5877a370c28450e389e638a2870c3ef1afe02a277ec021124106460148da1092e080c0e086d10322199477e50df81f610ac7b550dd80ae016406381bb1ec93ede7db86cca1b712e41e450d98d923dba86bc6d10cca395286ac3f51ec9434e7b78cf4a1a33dbc69c40f981f20582867c4f30a0d43362798ac0a197067c01080b0a19302c401081a0a18f0ff457550c5852a3d9285bc5e90c913d5e06d90b685730ae47ab50c38d9e1c2c28550c18aee1282621c497091a310a85fc283050e067a85ec289050602ba7f8c0031fe1074e0f181d3058542ee08780f0a17302e416150b7852a2482733c2071ccd42d62798e928dcb0ff421580fb0dc93dc61fe8c4c8d8b0f3c3628f71078d42ce1b382389ccb00cc0f18e64a16303e47234dad840e36b221ece090045075621580fb0879068e0ea81a2a15f1c2c28450ad812a043c4904d9d884a119c6ce508b80e6422a855c497040614127dec72f1f7a245a854c363074d3fbe08384671fde1b8c72350a782060572852c47106fa0572851c0410066385a850c22d011a0d8c13a509f852a066a77bc0371dee398284ec3cb09753d266278c551e922faa84dc02d01fe425c84ccda500f505060248140a12f10ac07f843ea12b0a5c088909387320d227cbc0352126066c7cb81a103a207747fb82871dcd424e1418295211d42460258ea0a11f0134397812d1d4139ce2d285a71a6b01341e44c7798ee03f40848c2c98ef306c07f8d3a97db03d40818bed1ce634d2633cc67021231da846c3ef0805379e03d8de707753fde1168131011d39c6215842515292ece13c8bb302f136361cc83a519c507ae1cf81eb04f11c9606b8e7083af018448b822d04521cbc02080311fee39c470b80db1b1a41c42d283c880c3245c116872f0be201040f681e903ae01841e383c50ade03140d841d783d207b448b822d04521cbc2f880411c2e1c9483883c90b4a06d40eb4edd820a3b72845c42d0d59422614b8de103362ece0638bb2a10f066c7cb82670115) (q (ReplayFast.packedGroup 6 0x77c7808d0d008a010c166445d805a03d403d866b1b820eec1fa8dfb044e179c085803921ba0a2c38f802d00f619bc35c8cdd19e6301c190909b0c6620520d2c9a1044e00d40c381a5039e035c0ef8f01003a01140218921059b0a0c14a8a150586154474d41cf805a27c422e8ae8834b121c121802d00de0ecc01c8e271c0637ac333866b018e0fd46fd80ab00b202441668651034a073c329869c9343089c68389a113d717542e98d36934300b44d080f500f619bc385872b1a09268601680351a0a1cac4d0870703be3b3c74a49a1805a13cc39585350e1a38543388e2713e1089e1cc821302220a5c849833f0b8e295c016910b030e090c1388a13141e34140ef8bb31579069e070812f005a069c113848d077a1b3c3858bc50a7e142c2ea8bb6844f127c5df41a781c2203424f812f005a084c0888297212617345df848d077a1b3c385850b0a7e2f12070c80d093e04bc0fe82111342069c67188430a7e03842a885e7173103866718227154e0e7c1c7802d091a0ef4367870b006a03844f58a33146a2b6406b81df1d790386016848d077a1b3c38586c90d8e01bc1d98f1b19c200e46c184f307c2250c3568e9d0102174c0b480e11d72305a113c02d091a0ef436886650d8e1b3c3858ce3154e360c11389eb15b23fec06b81df02f20fa403549eb9286174c6c48ad0834f26840fe880d025e0e64088829721260cfc2e381a713d6295e2a88275045e178c179859120f527ae24681fd052e044484985cd005a0ef4367870b12861b4433286c71b060e641138ac1006a035c0ef8e5f1cb5069e0888399134207f4406849f025e00b456a83bd0d8e1b446c18665034e15447fd82271579069e016812f093e20344d08ad5077a1b346d186cf0e161b241cc81fd02220a5c19f90930b9a061c0d385030a62197c13a81d106ce09020d3c3d509e6295c6bb8a1b034e27aa57bc4f30a6a140a56ac39903fa044414b833f2126171c01a8485034200845d880b0934308445db802d093e20345df848d077a1b3c38581fd006a04bc1cc8111052e424c19f85cd0b8e0a144a18bc31342154432f8fdd04ea074411785e3058637240498596928713cc2998502920314fc28589010b9a18b43138615125a20d44a184770e3e37641a148af8b9a22bc84986270e3e2332569c3991d212a9e07a8f1a844f00e474b8e21018e06ec0b7822704dd2a1601c8eca901b04bc24f880d175127c656a810915d1203640689ed935e24624f5caf701ae05e423084771ace35c42e983fd084a10ea4d7c497135d20361d8820f042220346528ce3091a14fc01683bd0da2199436489ed13e22d943f8880b01ea0fa42a88a8519523c141f09057154d203601689eb077a1b4433281110732083c0fe83b10fe21f8c5428ad30a6209e46dc880d0c623252569c3b10fe20fa44054a858fc605e440080c701ae3a5c4168ab10c6620324f5c20f135f123464744b3852e2a1200dc021003602c20d3c6610cea069a24fc12f005a127c25981fd041e155c81c89eb135e0e6413c81bb154600e471086610d920ef426ec4ff09b926be108820f19c6179c4d78ca293d7155c10881e10cbe338c2f389ea951314d44f7c5d3102127ae66c89af8ba62b4a274c283050a0cfa259c49f025e12cc2748655210232ea274c557048626bc03684e90732195401689eb0a6a13cc1f089ef15562e742e983bb1b86141a4f7ce270cd240ba4f5d081197113a625e802d0bce2bfc6eb84e9092e2a9c4f789eb176526be32a89af0aae00b45d68111175e1b343688da30ce2389c03d8aab173a03fc2e9846d08762a242128f8515592ebe01683bd077612141fa8b9d1c06031c05683cb096202cc2734bad8796411a5cec3fd155526be2ab81ed07a20fac03580d501ba05b475b8ee3135e159c2db84808967127c097802d03c2155c32f84b319c636245ce8e03018e0f2c5f04b9d805a439c8908aee89d70f2c27544b383c2155c32f849f025e12cc2f38aff0a6a13a45ccc8110ba63362274c53509d12bfe57f90811a752bfe2ea8ad387961fda547c535102112ce2ab84b309b913a62ea881089bb0f2c3f944b395fe07842ab865f005a12cc26e8e03018e12c427444dd805a2b442e983fd08da0eec84d86cd151e368c7c2843b084a2b4a259c55703c2197c2f38e9b005a17545cc80391c4e380c48c8deb0fee19bc33580c7090a0fd435c8dfb09d23e0c86e84b309ba0a2c14a8f6d102a03d4318832097332bfc8928ab8972702547524aff83c20f4480b4a859dfa401a4d4c5351d51127e24f8fc5135102f623b80bc950311dc1f549a9893e2eec540802d0ba626a424b8da121ca1b341ec8da31c8526a62e9802d13520ff423686cd2136368c5c9843b1f0a10945d74a81825e2f1224fc55703c2197c24f8211176d127e2ab81e10cbe127c0368a85150101b61e880d700d92a160169123150926ae01881ed224d26a61dd8da117591cae29a90ce893f04bc2ab81e10cbe2f8c016849f0e560eec36686d11b4619c403d8bd301fe174c236843b173210947c28bd4893f00b424f86d10ce201ec07a80fd021200d44d589a9173a2bfc04a85851d4a04a475c4be3805a338c82983bb0da219c403d810917c5414e1fe8be2a06309c455a4ed384e22eda6ebc53521692f860168df1077a43542429052976702d471344e99232) (ReplayFast.packedGroup 6 0x86427e846118821fdc84d833d065a3cec5f444dd9bf63f52198c283221907ee01683b303f61374198889f09fe01d45b287230cd612141fa8dfb0e0d13fe0828cf2866313740fd821103fa01842ab81e112ea09cc13c822913422d9424284ff1cc23e0c0cd877901120a0c16783311d12044a4d0c0f5020a33640f0855704f20a5c8038021003e24841d0808892eb07840fd821112ea2d94242802d00ea19ac6fd82111faa3b4a4bac1fd020a03d40f08bbb19b21c960168271052e401c2428021077a248436880c70cca3a5a26ec1fb0caa323c2ab872509ba2d92392c1051915089e737807483f708440fe806103f61c94628855703c242841398279046208a44e689c9189231547ee839b0586315c0a08535044e313a392c06118a207ec108806103c207f40168ba3189209c414b9007090a00841de8b650da203d43328921018e3a5a164ca13141e0b2466e4707842642221bac06118a1060e01a829704e2401c01081831b9602c2164c103019a41bc72a8159007600f416483751b151a766f180748be3442c13844af80c22a6a12fc23118a907ee32a8061187504ce06390ac81c31214108903081ab17b4736861b0c422012030c0e1122e038412f806101aa3d02030c0e1045212bc12f80411fee17c40fd806112ea04ca030c0e104be018438341fb83f6038412f85f1095e15640168d0b0d3a22bc683469d841e3252257c0e10e4a097a148c55f0ad2168c85b4261821a05ba12fc0e12032038448b80e1095e0a44114822d04c204cc34e83a508f615642be89a103ba097c77385670af212847cb49a18ab20e9411682290cbe11ec0168fe10e5e3bb409389a105c2163463b807b0cd6370486a469d895e07ec685413381c207ec016869d077a1b44338807b01ea342c1d2847b0ab215f40ba817902663bb417084830ace3b9a130c4af052207ec2ab826103c2197c88b8d6f224a338a4d0ca1f143a3832480c55f0ad6168425384e6895f00b414888af095e038427983b3157a33cc48090fc905f3bb4743882f0ac2182a4bac0e1005a22bc27983b3191e368436389019fc21cbc0938c0721f233ea457c4f3091a14cc74944af8aae445c13081e10aae197c14881fb19c6449467c426181c20f2c5eb8260852303841488917042207f40fd80e1045208b42a58d0b143e28742578ce08523038414889168a170e942ac8274895f12bc773429181c207ec14884f30422083c0fe802d00de0ecc7f0872f024e22bc24683bd0d8e240428583dd211638a4602450b9ce63f846808a0d0a16336a480cc8d21f22fd2457ce7303fa33746478a111a0e142e84784af8ab23f72148c0e1045a08a4108820f03fa07ec6c6855704f207ac0f089e313ca3b9a0fdc0e10522010478080e1052238b410e8fa90be23c340fd802d07660ec425789a10d3a0ef436786d10e1619c403d80f51a0a14fc457850a895f01bc107854b191a2fd4279842f8a6a27aa148c0e1203200b4148842f1202123429f83bd0d9e1c2c257850a920307ec682471382162e4a217c291120200b46eb848d090a14d427980e103f63f84397812712ea084c2178ea90e2630a2217c02d1bae123469e8d3707ba10ba4bace731f2d0a460fd8975052112be2e98cf6852308440fe890101c207ec7f08e730e5e245c0268131025a08a42578a1d19c2423c14886f9079238240888ea4895f038448b821d0e5e049c7f081fb005a01bc1d984f313e212341de84af0d9e174c38b8e9f19e127c667d8c0713d70f748758e9e920307ec48089758a6a14fc682490192ea07ec1d880e1005a27ac34e83bd0d9e1b4438586710a1601ec2ea80f5115e022c046801d002e012c0248131143e28746708fa5058522be2ea8d050c1a33841cc88af120127ae01689af1bad22be13188ae934300b41d984f31bae125c2468cbd17fa428c03b497592ea14d42a54975841e07ec0708fe1122e152c5518c8d191e08742798e9f20ba36a206ac0d51e7d25ce2ea872a90b3084c148454b841e324a0fdc1fb0ba6183407085570a9625cc0f0865f0bce25d41e5872f07d6049c7fc8c7710b125d62ab81e10cbe18342f385d30a6a0f2c48e497381c21834130454b8aae152a383c1fd15a609e2130c3cb04c110be2e9802d00de0ecc27985350e56385438187070d5a370421783ba895f00b41de8dc315ed09862ab83eb08ee39cc397804d1f9a0f1c7fc8131025a059c2068ee5095e15942bd84a71afa3f6405980ac83f7038480c81fb0a6a33da0fdccf712ea0784070855712e618340168dd7090a3e0c13081fb01c225d40f0802d12e6375c24285571f0633c4130cf7f026611dc83a8141002e007c0258e61045a42fc0cf82c304c20b4c0bb49758c1a03842ab89750a9708c483a8f951dc6152c296497592e600b44ba84971bae33da4bac0e1197214d42ab8cb90c1a3f8465a81fb8bde0f2c7e681fb123d152e2a585750c0d25ce108897303c2155c32f8cd892e7083c645472583da1c92406c497091a330234ec497091a32fa329c4b11d86248c2948dbd081a15cc30344ed87be1ab224fc5d30e5511762298528859b129c27642278bde182440941cf8ae6178a0d3c5ef2025069686183bc825f25d44b982c281c3203424f812f01c2069c38a8d07044e27ac48c8485005a268411381a501ea01ec3358dc107760fd422e81cf01ae)))) (q (q (ReplayFast.packedGroup 6 0x284e0da81851df60f22507cdef0dc12836644820f168527c624788ca9147228c438818d118127b6108820f194127ae2488d6489a714cc26949e193062604161456b8ad606124efc5ef1679232e465887309922332257c105095d273608281928e4703dc616470794b629741614261824e09822cac9df13c20b0a2b6c10517d913fe05c814889df15dc25d44e988aa1032166c5a10b4a157c2b582cc894b044414b833e87770a5c01a83ba86eb164c2018577094905ce0c5817306ea00b403b866b1b823b5c6f5801f1b1227b21bac1731bd6007c863802d0ada01da137c26f01fa0424615426f983203fc69c422783ba07441614173844e36240b9837504de007c55f802d00ea19ac6fd801f00722fbc629426f83fa0dd4113817304de007c2748103021231d2274c4ff18c909be00f802d076609bc5b280750e46121433583f51bf61c1c863426f852e00d400f802d01ea09bc27786610d920eee1de83bb090a0fd4864426f954204145754173844e05cc0c581fd06ea089c137801f09d22afc01680750adb19ac6e0801f21a513a600f84e915d6042456b44e9803e165401c8d3921a203fc3638c191b063e1469f83df1e563ae2137c4bd02220e6484a8297030613a419f81d10b8e00d42b68021012e06842c784a10bc6100c2b5847b0a1609bc056456d815202c42c884030bc615b423d850b04df37241b68174844f007c0c58375139a089c25e83b113d6124413749eb803e0ecc4f5872313db0ff465b49eb803e27344f58c44844f089c77a8abe844f00b45578c450072089c4f5c105196d27962668f38939b22bc1ba818b003e2afc00f8ef51921110621584409343011c1e683c4836f3e6c0db82c284830aac12048af808e0f3471a424185520902421c095021603c241ac2e52085202e088839902f120062eb8e368317062c00f87f19bd61c961fe8cf48c7f3cc403a418b83161c6c00f8cf48317062c2cac01f021233d227fc1051a7107ee77181fa8317007c0c583b30c7e33d2257c0f71855076608580a8831713fc0c581d9095d09c60d9900683b300c40fe81ed2072155c1e88d9504f20b241c5839513923a620c5c18b095d064e07f8bea83170dd400f819301ea04445508f3916ca06ec242818b04e231120c9c3750aae007c0ec87250376064a0ecc1fd003e16543f8809518a60e6417484e9143207646be8dc920c51fc600f8c0901fe33d23f1cc7501fe2fca392c1fd003e41a455087251e723f445b245958aae07f400f85948c7f041478843cf879e01a22f8c04700c516568348c528a971b443328bee89ff007c66f44ef805a1c940dd892a895f007c681439b8ada100a1bac01f1781064e79c8abe82a70f84216811d1f69007e1ba8715003e36241cd8153032612bc0818153005a0dd403d866b1b8226bc1de44af8caa32921cdc06102a631421bac01f02a60dd46c4848d076209ba1bac19302a6210a115c03100ce3cbc03541fb8586055413b83650a5905561158154832707ec00f81df032617c20fdc1fb032627b21adc10f1ca50d1e2d58834846311d41f541fb803e064c2ab83d103da0fac03581fb04610b262d285a109dd08c648c89eb0fe5064e0fe801f032612f416481df04610b260c984bd0762007c246826f879a1fc212fc3cd203508c6553818283f718fc88e4193803e362400f820f191e07f42ab83d103da09e41ca839b032606663f985010fed064e6cb911c82ab08bc16141539356007a070c53f1d4d007e0aa802d01c212341de86d10ce2007c7dc8ab881c3038400f8deb07fa2ae2070c153003e055455e81e1157204140708b6482ab007c2574153a256007e01681fb097a36a436886710cca0b240a981551f123c6c38a80f5020607f40c9808d0116005c00f80370096012477b8e21037609bc0cc8363066216541ad4193846233dc0fe8da90d9e1c2c24684bd0a66250c2e68cd9045a08a411883470326202c7ee8db720e5064e133818282ab07ec164815302aa00b40308917115e097a0aac06103fa08440aa825f0116012c02489c9139a312462a85511fba42841614155842207f46d486c70d9e1c2c246806100de0ecc4a1891709e6143411489c9139a312439781551fba3a2479e8f4882ab156462b85d31899054e0fd82c91b521b44332848d097a00b41d881931e361c540fe8153101614cc0aa808b04ea09cc0258fc682ab08c42a541538fe20fa4400815302aa015c3f1803704d2022a0c9c02d03f636a4368867105920dd403d80f5115e1994367869b091a018461d8c55038e388c0c9801d002e00dc1458e2f00b50dd6030820f18750b266d486d10cca12f478d871501ea07f410882c909fe3f541ba8bb689ff36a436886650e2a08441648061174631246d486d10cca00e471081bb0e2a07f478d80f5097a060a1bac18303763952164c65500c230ec7ea8ba883f726844f284ff03f60dd401680770cd637ec6f583f512321214383866d0d1a1954121872f022a0b224f2c9a103f613fc48c84851bd60fd403089e493d713f43fb49e583c200d485f85571f060f2c026872f1f9a13c40628f99218a3a824d0c02d03f637ac4d080cd07fa380c5dd49a180c225d67b88dea89ff195464781fb00c2155c27f89190caa0f2c3d987f3043213f43fb833d065a1dcc07b81051e762fea27fc9190caa0f2c3d987f307d6) (q (ReplayFast.packedGroup 6 0x15d42b382b1054e0a0c14480310d7a076406b83f5015203d408885e3075211044cb87d3130d110603c866d136a282c6d18a210ba611024d6c54d0a9230ec50b89ad12b228844c08de90cde1c2c7638a0a825f0acc15882a7056a04bc2468966935b377c50849a5935a12344d24ddf891a282261dc55114051f4e1bd87d296bb33241048b42877f00b46f883be925324a45b4463d86ca18f41d748298412332a3f1cb5d0ba62d62101c82904062caa257c4af0fc5216e59b8c3b1cdd10d621a885a98af315c5bc82031665328e5068cea97e3328c414486d9bbe21b4587810517e121b64368dde95a30afc848492995a231a2436c0fb01fe2c8a435ca6d16ae071c596486788da118c5c2485d9f36022a42dc86710b610cc42e4865998e3a0466f44cf90ee133c46844378c4a184c435443590ca10d421b892890cb249421c892e90c71864436486190c2218c30788649ceb014486d4cdd99ba2c3c5b1810116ed337673a8cdc833b06040ce4e7581fa04246144e439c8634ba737cb3716d934ce0c58ce8927b24f46998cde927b175c2ea8d44912f084467548718c1e2222264c871099e231a262c4c5112e24fc264893c9a4708442ed8938835f012c04440a3814608141088d2281472d541038b80813b028c04e41ab835e06aa69fc0251a7d39ae2e987f69cbf13e48274e5b885639d484b4e4f88da174c84b4e378ba638da721c18b16c538be0148f071c4d388e7c481051c9d384e08d8cbe835706ac0114e0387fa11b47d64ddd805a04247a24d07866e179a0e1c1c31932341c55541c38386346c0e08ae88387070c0e38ac69bb7125c2478d429887098c48b493b9bb631aa477c8ef05ee23f244acc431bb631ea445c42b21fd132e2bb856308051326263888e898b1314264888d09822252264c4cf099224ea262c4d1098a132c4454ddb9bb631142488c6c9bb712342478c3e851f37741474dd780a6037a0c6c18d191d37360148f669b17071c79c4d3d87be041469e4d7585d2362a2d6c0f70b59239e7e584fe8b5b16b43338fce901b0d8c1d443b7876e05f432843f187e203c22f5c92b0cc21b24349423384663a222cdcd75101a355a1c4c28305a20b0a1c3c36f1dd50d5e1ab85ea853f0e2414f838686330c6418388e28aff15fc6ed859a86170be4189830b11cd252e59c8dcd1296241a6e5c2ab057a037a6dec1c11a0f072c6474b2f965e341a59cc5ed167113ae2a484ea81870f340614db984263f726dbc1b9213936ce739908e8e6f0f8439b4dab812a36aa35ec0310d7936b62c5908c996b031465a4d8b8222384a224c3dd089135fe45585f3011935de2378fc09ae302546d5884c9a7f3cc47c44d3d9ebe40343338f8a9a730f2c7a34d0d87be01c46c186ad00163c82685ce8b1f2a3b9a362c0470d891a0e27983dd20c9000e07f83e1022e37bc3338f870002000c3414d07904a337a682cf851829340e0138fec846f36f411b4cf19d76436433a4ce189e63f0a66cc53b044a36ca56bc3fd020a2b5c7dc4be3841e14d42798be29983174c29f8810997f0f847ae4cbd9dc23a5a0cac1951e1532d622a8ee499530f44652c553225128ce2e98a32994708248844c9384ae1e521a4c7bb0f7e13f43dc433f867e0d242e382f282df035c088816e992300ac03b4c8d8842135a361cdcb0b2615dc20144a78b1e1b0c2534c65803200740334c578402082465b4c5597c208e2627c94b1b9a25364a5894c9673313c6e6894b1671313e30b861f0c222422624c5771afd2536315894c929718c430d894a9673185c30789049297189c4a5457b856a15ec2064b3796722cda620c02d1db60efa61dcceb091e2cc259cc48d09222ce2553cf73010519de5538676983319ac6e08eb4982f3b740828f4f0dd600043388f86816b199c6c18ebb0169301e27985371b592ff62c585b893df150c4f7447988f23aaa2a5cf6f005200e42a54bfb8412409c337866d0e16368c75f83d9222524e603c866f0cda1c2c6d18ead0a11213604a8f5707360c340198e99109a034c75882c2909b025441890ad1fa50e6e2af839a861b15ec2b3840286030c34180884d108e0be4424484d86160bfc42648ff91fe2fec47d861f12712fee30e8635121523fe318862f0c2e23fa5f9c035207d263e4c68463131d02ee05c80bb01112fb630787e897d303544044be38ba638725f0c08b06da02225eac0ff00e91e6e01c9040849f1e9c3cd824f0f2d2f4e02683c683b300c40ec40eb850a0a24093810b01d50766141828901ae07625d6c5670af60a0c144840301610686143828303fa06845d646bd81ae42f2355c6ab0d792f161438289203d2efe50e822513392ede305864697670fdc2ae47d3850a0a0c3e987d906061fa25d7c20f142d2eb64f1820b140d278615982b1054e0ad44f0485790ae0c0c4264ba9819a1d6a0d0c03503412e7605582d3016110f60268fcd202210f24efc9df16690bae04a82eb217528560838a14973314cc70d4b93809a41fa5b2ce290ccd2bfe1fa907892e708444b94af7a1e6056a56cc4850a052b5e3368da308de110a56ac01f156d2b4e04a811295a303dc60e4aaf85b2037a553cdfb20dd2a8629a910e94bb0b940794a5b827a410a48ec5350ba617bc48e8603123d295e04a90ba946b10ac07d8e6a9467176c6714a1f8ba62bda50ac5db0885) (ReplayFast.packedGroup 6 0xb9a4e4cb5f0bb62da22b6cb210bb62c7218cc14f0ad90c4e1898318929b187c4a649bd805a0ef231ec2db0c790d5618383548c87190c68346418b0e190205ac025016926d606c90f0929b14c44a642918b420a424d8c107214926b622a8148934b161c2e285e2933b03fc6a1499788ae376244bcb43112e335a4cacb5d19d5264e824882d015d26467c28c0a91b72ee446d8cc8930f426421f497f81fe30524bdc0251c0925e6684820d192923760e5872a90af13cc4d78e9290a3163c25045b587fa16d217bc85705ee0c3c428412b991e083c1068b62821b0434077c12b01dd23667938e4691af02b487b80a8919300e420a4465884a11947f448c788563b62320c64109c11f2e3e588d71192185c46348d78c3a18bc46e47cb91ae236430c88c48f2b324c3dd46f98f761e5412687aa836b06d437c819e89ef14dc10487cb044a000427b48cd85ba233245fc3730a62095c127441b8836107421088be92ef39940108f568da73f7c369496786c60d8404649519bf20a7a274c0c509d109ae16b826b0751253e79183c8928b3ccc047432f859e0cbc1d4491b9bea42a2105c02b041601da486cd451bb632aa339c6731255237e4d787b891b7089467648a984062fc45a5486590ca2cbc1038b3e84072fc410148a59152229246ac3fd1fd1234e100908091a300b460c8fea919b06b415841a5891a0692465c02d1fd5230e49889330c4e23e245bc807100a189c3f048b5873a11e2005cd8309e61ab40058d9a8787169c2d283c29167018466f48b19d4639fa454c8a91166183c45848a98c36185446d48a591be22d431388dc914710942e98f1690fb0704013872a90ef10941ee83da90eb0bcc1a14873884a13b23e9c5d321ea38da36ec4f30db91b7e10486df0e061c346c186711b3600047f543cf808e0f3a3e8c20918a51f161ef82250bde147a3cdcbe102911da601c8dcc878f014425c83c68e5b176c7b783fd1f6d1cae01c892b0ce6366a2f5c1c70bd51c1e1078e268dbb14cc48d45e5802e0f122dac02d01fe10ac7d645958bb63b62276c07109d9159e3b4877904ae1dc2270c2db0b690db614b803521950ac61b690b8815702ac0578297022507be1ec84631f7d076e0ed8045008607ba0edc06500ce076c4a241a19412037e4c085e50aea280c15982b1054e0ad44bb81a101be1654066875f07c61d842378a4a834305cc016812f0ace0a9c142828301d6292c4de83fd1ede03fc21586d121fe380c7d686710b9a297c230807b074a07f41a0864f04f2068427085b88bcb280c00f89808aff13cc1f086dc8aeb15d45044579897a062a2baca0303ae05cc4c04515879a1e2226dcd850f35133e07b81170ecd1326066876489831d2c35843d587a22a02136cb39189e2432133c5351c3907662488872831b11ec66a412f831a280c4f0812f0412285a0c6c981025e2ebc50b85590aea159c2f18557025e07f4142828313c60634136834113020844503418d8af2159c14184a1033504be097857f07aa07642bc85750ace0ac415382830aae15642b78a5514be18142da891704ce098c25084c90336063426088ca899322dc46a88d307d2186446141f7804a3872097c3d50afe04bc2aa85750ace0a14141891704d2098c0fb85e3068107de2ba8567050a0a0c2f28514825f15fc1ea8c430af2159c25082a70ace0f542ac85b50afe07642b781d705660a0c84381f7031a04bc52c89f1140106364668875114a234c261818c825f0f542bf81d705660a9c141908703ee0ac42ba81d90ab2181409788d1115221dc267818c825f0f542bf81d705660a9c141908703ee159c2ac85b503b215bc26d84f30a6217bc30786190e0e04bc395887d07d21322395c2850506323c4c88a51004e228c70a8a5b08ee21b2383c5670aea178c467457f87aa07642bf85570d7b15bc80746a1843a1a7e3968e268aff0f542bf8ceb02e6264a2bfc3d50aae15fc521801f132115fe26d84f30a6215fc6e38a088aff0f544b38173129d136e0ec8a1c87ab0f5426d89168a2b229c50344db85660ac40ec823889b3119c22543d594060f54807869f09b60acc15881d9047e13640e585150f2d13664bb869f097a076429884d90afe25e4097894f09e61414381870d1b0619c46cd800100ed15fe0e580390f9626545df8db089b326c44a889a512f6110671386990dbd0f564ce81d90ade136425584db07aa1af450b81d90a62287411283e109e6146c38886690e0a11044bf8f4b13110f564ac82b103b215bc2a982b30a620a9c15a83d50e0e298c4ca8e270cde1c2c2bf87d08d3f1a7c2a98a108d3f1f140ec83cb0ab50f5611283d504b63aec33a867b0cd21c1438b8e2713261cdc4cb86150e550f5601c82b105660a9c15a86a10d3e1c146c18ebb01061c1c53183d50fa33afc52647c583b20ac4159823f0a2a1f12271c2150f55136e0ec82b3054e136c271900f03f114565df8a0289c7076426d81bb0a621f4c0f384e312f228b44ca8e270cde1a8c5df825889c7280c29881d909b6138c2a983c7006e06ec15982b1047e14523e5c22507c22a9a28ac2b10aea18145df87cb0fa21454553899c8fa70acc153900f03e1136e26d856e8d7b00cc85f457f89e62872163c2c70afd07662a88a03135a15342a88a1703b2278451089c917f6282a220cfeb192200b44fa41d9942e))) (q (ReplayFast.packedGroup 6 0x5c4da444989561122129c24904a619cc3a0447f8a3e13d4358851d0a36170423f84988a3f16742cf851e916722cc5374895831629da081ccc7104a040c62f4479912a11e249bc71b01fe304a49ac22d1f25249e61a849117fd248609a82f29217071c86b4909950a045c60242b9a20a0f220dbc2b9009a39cc11c82ab03720f2470481b68d0319a43408ff11f0d241e2f78448879f397c1e74241848206da393cdcb0e4d08a602689170e5e08a409b8a128cfb084433e401b80362fca47fc1bb09650f3e2128d0c86d70a5c1b5435b879e0d6a47ec537180e089438686a51ccd23ee2ed84971ec623ec36783d9215d23ee7d98f6291b3041c23388d886bf0d7c1b1904291b3046c46c8e1291ef30344258d1891eb386c1ec867c91e7085c20d40638066074c03148f1a25e3d8a102c2051cf123be80e83c891db082401f8076871b0e341a1836902dd23ae1128b4c91d3370c87647218e422cbc5a545859cea38242c2415382a63c3a01fc66f007e199a461c82d016636ec6da8dec917f16ac247893e9177179c17585e29137089467b4895873a331a0f3c03303cd221e1fe886081fb221c69680fd1839221e084897e87e70fcc5db488580523c92007c20f001e0c5a438c5331d5100fe35187171b0600fa425cfd70cce249a424c02d023608141bc810300ee19b43468e30879f36ac0a690ac83cf079c1e747cd89e628023d6c3fd182d001633a80050d610fce32783650c8d03c61f980f0888f009455b400b80161cdc2238cbe813336ac04c46f98c9e290c32646f59c124384058467d82123ff4528463982363fba295c0cd1c0113de2798b648643095c19044ad884a14aa225c6f50895003e007809e86bb352c2478cac854b045c85841a98066079c06b83ce807f082429b84f3044a0f8436f84f71b361cdc65f90250a3606a4256803f06ba0a922bfccbf0cfa15fa18ec31d062218e226dc4db1c4d175e2eb87ac8417082c6d2880082a71bd40a9441b88361be23d7c8ff110e1ebc319862112911ebe44388ff120e1864481424f849e1f3445f87ae8f9b1f9412587cc904f3644633419b9b6a066a2d3c5a714210af615982bc801701c400540ab806a02aa40bc2c512a1204e306893c8f8b14f43e2457f80e215fa15ec2bd15a11f9e44a893a8f5f09343e147ad82123b623cbc01912411be645d88268c1f24c430789328c6b212431a862b0c62205231ac7e70c461fa20cdc71f1b76066a182c6290c69035673680d517d218cc40b42458df20c143d382450f990c1612982490f2d0bfe47a82ff11d90c0e3df87ad06061eba17dc7e5177e204217cc2f905f60c4418287d885f71ebc17d87b085f31dbc3b582f90ee1183e30789348c3723ac30d86310c3e205a30dc80f0c36204a424c811101e189c3f242ef878e0bba2fdc64b0c9e17ec72446358c5e18d448448479186211c49b863111f9211e31586290c4623ea17bc2f7108e212c17e884890d341ac5058bed0fcd20360b8880d02f1218e44d88711109116622c83c890c300b46f3443790c210dc43188688e2700d404a85850e25239606a906a861f0c3c47788f6861f2394187830311e1239647282fd11d123ae3f287e70c2e1faa453c5912119221e47f8dd11262186c47c43138616229c18988eb05fe23ca136cb3904da252c4a6862312150c2e1b9830b114d0dae04a80351ae202c2177d0711e460f1211bc36b20660bba028c051046d21e644388789d030dc47c848899ede3a8c6814887910e18544444a5d8cd637ec49549b19daa389a1bec5d713620df408a8a5d063d39ee7c28a8a8cff03fc215867e9ccb033458c4e638072367a3cdc79b0111396e2158f6889b319b46d1868d0cce1b5c082811b07be136476e4e538062381a728c379214d2ece15583a689b3103c26c4419852607ca068c035052e04440688418871f08bc1c7827487ff0ffc5d9484d9dbe042c75c81291099385607f8e5a945b049c5164471870211c40ae4d77838e446a295c1051aed08de11b852a9c0b071c64e4c3b80523d6a569c035015e2b4c61d4e0381fe2a2a6fac209156537c60ba8179119a09d24a2c1b71289060e10981829bbf12cc6634ddb852e04444904dcd9f0a30826c8c105020634ea62acc550115341608480ff1a0a336a6c2c6690d920eec684c0f51f3d341e21590e88033006479643f787fe0fdc3794c9597f23e146564c938222337a648cfa71d312f261fe8bc896033e145804c4f9f0a2fda400c109100117ae01485ea98872aa42478ae08aab15547be49999ca6304213ec27d133130ee8778f6c877312341dc409981321c4a60cc93d1a912fc60eb8bba977f185440940f986f203e25d7c3791cf52b660398f76871708bc139827707160862553c209188d0ee61fe83b88e0b1c1456c4a63831631a252fc18b1895296e2e9863694b300940148b1e94ab10ac3694a5182123a3a521c527070d28b60858c62944304741ef80ff1e3d28763e88f189423164c7314a0b8c2a186c40a4335866a085a504cdbd1a42072c0e38c9a8b070b142c1453b9412359468e853b1ad528265048d1b0a66347a504c5370a82359a503c2ad1ca1280e15782bb07510a76088829c94033d8c6e190aa93e3154c2f349e3855e0aec1d349e18922125c693416d82da36422c1c30f0b050d3615682bd03f10b9e2df834d05fa) (q (ReplayFast.packedGroup 6 0x33c45348ca9167a277c29e89a102e2403a0b7c01300da04d425e83e1167e332c457816f19920f841fe8cd106eb0ecc01584f3041e125c478416f992e2a944f489e707fa41647b74135826a22bc395816f0a2104d64578135199232146678ef5156504d60fa8b4516aa21ac5ab8b2d16a229b41fe846309223dbc3678657026a11ec77f8cd4826b220c1ba888080db004c03688af026a1b6c3a28cf111a62a8a3a2c02d191621f401346db844a0f8436d802b04021a7c42b46db955200944f94135968a04d41fe8cf10e9e29a209ac745166101b60368013034204d436d8cc919963e147f18c008db70f840388b450b3b2d4453683b31ede1b1c7c28b0508561ab42798b58826b11dc1e88e250062035c0ed813508be0d940bb406d80261b6c457872b00da05be0b7887d1e122af20b7c201044a0f8466c869f15bd01b60b7806d1552167438d472b968a1cac40bc74510fa0ff43a7c46914f11cae59883fd0e551d1643e8a708e572cc464788c914d11b6e00988af0db61cac3a28f850e9e3f8c5468ef5181d1d3e5628d131aee302a3a2cd0f1a363bd4563472b9932325c384c71b01fe313a36dcb57165a2d442f58a6c8a2301b455144499e2a199c6c1897f1b3505c6202844882df3264555806d804a1caa013cac715d625b44b588ec8027090c0d0802702de12f428886db0316155c0368c8919ce118c0b88ceb084a00ac12183e100e213cc107870717c619f434f866f0cce363410e869b1c5209dc00987450376027c0c78495102d05c62ab850d15c234e41e5847b02e22b9475c85ef0a6a22ac48f46db82de12f428ec18b19c914460b7849f88ee34e20b8c02b15c22b9470184f3041e2a820b7c16f0a22127c0b98ce90a3a118c457817119d6118c279820f091e14cc35d8f7b0e122b9436d85ab0bde296a0b8c3b107c2143423d83a50ab205c450081fd04ee087434f8ae1188614cc496451d9a9a13cc107848f0a663dec4578adc893f05cc644416f88ee0ec4288874f02e600ac23b8f8507c205bc6a98c2109e6083c07f807b0cde199c3858def093e04546ab88af074a2b7c0bb80c71c0105be23b844507c222fc28e8e2510660e64088816f101605d4063882d022a2ecc57089f715c920ce45788328a3b00ac7c284450a6233ac75484f3041e123c35d8f7b0e1a19c403d80ff0a3a252c70148bf88ee11142ac88af10660444405894d018e07f47008ab6906700ac6828d8b15c221c4567474f87c2323c0b98caf09e614cc4578aa900ee386c37fc111194119362e988bf091e40ec4a045118a1e144403086dd1a8514460b98d448a1f32dc0308caa89af35240308d6c84cb19341c3864e82e311ec1d28a011ef90496407903b1021009e12181a1168a2cac457874f004e2d2c3a784f307c201c409281710aae0f2c5eb826507660ff47b784970da61b3c212870b143e2e12132c50d16d624745b9417196fe2db473789d2824b29c424b89da804f0f8403884bd076220cc5c08a7916de10942318039004e071c1d983fd1ede2cdc3698fad1fd21b3c36880f50cae199402d80c709ae049423d8b8f0e3e14e42d5893e824b29e40e384bd16de2cdc7b786cf0cae135c01380390da2199402d80c701ea0ff41d886ff1016220c492817120be3ec40bc892d19be3c0c09281b104ca143c288831b11c1135e298855909ae16ac5c74833897a0f8403884f3194e14cc4ed81c7106627741d983fd0da610945a349dd96d62dcc231847b0ab224b24edca7114ea274e1d983fd13a51d3e1f080711f0a11dc69c86ff16da2e1c7378b0f07660ff42798a548dff0ec41f080710e9e29e45b78b110072009c0e383b307fa2cdc2158a110da6198437f805b018e202c66f81011f5a108426b850f09a91d3e1f0807109e6329c29989db0072009c0e3883315b215643a7892d13ba198437f8c8d00b52b665b98b1507660ff452a48338a6616ac41949db94e20ecc4ed4a118d9227745088f6f16dd277636483e100e213cc4ed8ad91ede2c224edca7114ca0ff424b8a54906720cc50f49d3884a1b4a4b4c42b084a2c0459a49658bb6385402b447f84323df2200c3f9080211fa42bcac512ca25a44768ae08dbf1f9c36f802b10ae27744ed8c7b11da317242bc7e70dbe00ac4e78f0918be083c42b49cf93a6273c63688ed18b101de012817320ae32bc334807713da0e644058175176f031c08a8bb3804a2a124fbc539117d1c7e38f904901591b7e61e86df188927ce4fb89f3192e23b4657472b9b7a1caa5b2ca4111da354a59cc18b18d52b4683383611765215e299802f10ad19de01c8676834f2d445b78b6b034e2dca528c0df131119de33b8eba948709b41898ce29427046c08b8b0c942329e46d08a708f9b31246c044698a6e1f320d3c22509e6069a0a9c46902a5282e4578a6a9403373c41749b5a09a347a4bfc0371c6925468088e52906b045441a494d874a3df42be8df0929726e40b7494983fa0eea49ec10f030524ee5bf83b916e9248e71b8ce28dcf1b9c1dc46739b820ee21b5c10f06d505be1218575006205ba10fc21f1b1d05be1cc816f0222035c09a86731ddd1d0608b91108a9f153c7be4673803a32421fbc3f70d29170660b8cfe8b3f228c692459d81fe39ea005cd830015116e1e0845a8a3f0f04766451d9a0a34b227ac4b11d86248c20644998112) (ReplayFast.packedGroup 6 0x132c6c04071800a2c6200ac0fb022e283c0ea4013821e36aa005c035144e302c663809501a20ba483b4005800a002c2008013002a33c455f4015801633440028015005f01f40b9401580162d2a009c00b029e01f40098187000a0ecc0388b45005a006c017803903623aec13f8281002900be0058401157d006e03e81731a39002e0a7807d002600141d9802f07c201c427984010036002c1fe80b5005a066c7a88e290212199c3638feb1ede0684663895f1c06069e068809505d21c4a0cdc02d199a33c40cd40b5800a100400d800b07fa13cc1d9802f07c201c405a842508c638a435783db0d8e1c5c2e685d30bb60ee47b78a7d14de29dc536847b0aa60e748988736816b29d46788b54801700145a2802d001602d2013cb45005a009a05acb45005a00bc1f080b5044a082434f819b92e225bc47640b5805e3332005cccb1fd619bc33387170015006e200800509e6053c03e8013076601c40308b4507fa006c2ab81e10cbe02d42318e2910ee1b1c2ed8f6f116502d60028061005e2d1a00dc07d029e00140308b45080213cc009802f07c201c4269842516fe24ec24685330d9e1c2c50f8503170a176c1888cda800b33ac002801b115e0f8455b8cc9044a082434f40058036001427988af005e0f840388b4516d629c45a8842508c600e475d8537034e19d423d85530981006e002814f00fa004c457802f07c207842ab865f0036066c1338025016a179c24f842508c619f45448ce2893f336c4d48d5084cf00bc56e91190a21066e00d814f00fa004c00281e10aae197c27988af07c22b6c01280b51a5a352460c821104cd02d61d2855504ee07f4350401b829e01f4009800503c2155c32f8b4516be176c1e58bd716e6179c547400589e622bc0178ce50036001455b80b5199100161f0807116d629c45a88b6d084a3aec00288dc8037053c03e801303360e64109831102222a1c14b84a50b8e178c2c8858f00350c46109849e8337066c672802f06221094231867d19ad14465728acf100238644b9431189e6352c5cc8cda83373394279814f00fa004c01783e100e214345b58b6d084a118c29983110426127c5b9819b0ba617bc2d586370e7a1ac43a986030ea9127e12181a1022204d2188c533005e2dac231842509e60f8403889c916be0c445b985e70bde16ac31b873d0d621d343a383e90ea10c4621284f308f60e942ac88f90e9638a438186e10a0e0c4421f4401829e01f400981a9029e01f40098033005e14341e680471342403c12f87cd00c906c601683b3044a0f840388ebb11ba1a7c12986750cf61b2438b83bd0802383a02bc4f320c900be0a7807d0362127c0168057044a00bc45783e10a223aec34f867503fa36141024511805a2afc4ad895711d9127e0a7807d0362015c1128243115e0f8455b89950d3d02d601288dd148a2d9202bc07d029e06c445780b502e6127c1fe802d005e383c3688665156600e438d8deb00ae388407a810903fa031c0dd8dde893f01f40a781b1016a22bc01785110af2332a224c0c711fd02d6457814f00fa00bc0d8844919ca12f40c3849f144a288c56280b5004a2f544c846d391b61a7a005c3e100150d6e087835a8d9703447fa46bd80562f8a106c20d11f51ab601988c28bd720b438f41ff848607fa2cec2430e410af615582bc86fb041c1be453d89e62d3204cc10b0131144622481731a3605cc5598f8500720ecc1f08071181a34742798da90d963c6a224cce51992061c7c2844915be29045228c21004a02d45ea444988ee2adc012844919ae21c467544499f0a084c1cc8a87022212942e3892102e906c60178449168a06c429e8b42836306a428686bd036111265a283e100e21124288849f0b39144659f8f8516862d2c5a283e100e213cc269842b1605134e1fe83b30da61ab424686c71ede2252224c1a1005e06c60d48047006614346c483cd1342403c12f907d1502102c0d885fd0ab50dd64128e2682e31094231867c82df042c0ba413588f615644a6406d879a011c4a8402f802600bc09a806c82a71b443388a1d188d04d61f08135005605bc4e7817102a6317c0edc7d1210105c64ea89d918ea23b462d416f826a12f40b7817107c2054c6254171831631b20b7c4bd14c504d661f89c51386311401688ed003e30f2094c0b70ca101b60098b18805f004c017806d025205bc09a817118d631746788a9e82e3336454e8ef518b105be59c8c4b1dea2a6a094c013005e04a4036413598e631a47848c5a82530f8436f87e7025204d46358c7b02a70ff41ba4135805614340b98c6d041e1aec386867100f603fc1e68047006241845f5412982e631a2036cc3f02e61b7a017c013162e2c8c58f802f0bd6299a017cb23163e1244017900f09562c7c591803104be2c940dd84d28027004c036813502de05c4288812907fa33c4457815308d22afa0a9c12919e22a8a094c22507c204a464482010d3e2ada094c22507a232a42248cad13f227d4659815317f200c475c812903b51446288802b0db621f401382011e3219bc3858f4b0e2e32a46b0900f1ada12ac3e246db8a2200ac51b8a3b11da3512288ccab13f627fc01688ed196d05c609a8b4502e2144440b453d99e229aa288cb45044a32a44338b4307fa11a45c084251342403c20284ab171e14f44834171844a2cd4598842508c6))))) (q (q (q (ReplayFast.packedGroup 6 0x198459986c91d9241e2140c52b152109fe67a8273801e2d146728f7904cf082438a8cf2818300c480789a10b4a12e40608dab058501960328c1e84bf176c56b4249908a246c41e42419a0e1b8c1524231822e1e3407a837306661914805877f04921e3a115c33d06721e442c18782844b202414687da83d3085c2ce87b083bf21a44cb88b683071364813415588e639da079c6a91f0203ca040c2090a5501965868c31209630ba021c1171605003e0078b3f001e2d140078003169a020400780df07fa08942a8804300ca05545c0811b1b120f344d083b1166e0fac4878cb510dd0556018815480cb060c112804300620ff46c483cd1342011c4d783b1121e37540324183844a010c2a881ed030505562a883cd13420f0c12f83eb0816114c0f481550a59060e1fe846f0306179c5a483b90d9a368c50a8cc119c5060e5a4822b01ea17ac11881df030508c61d88347169d08ae1dc86cd1b460ff47ac8b4e844b2d14101c54b14d507ee29f8931207624ca0f6c47503c30f341f541038a7e1932040c00f168501c60018b4c801f003c0388d1d001e01c48268d1480e301f40b9800f19d5010e0218070805f2a5c69f8c2a801f003c040802f0206413468d88290e29040e7bc800313690206007802d005e02048268ac70072033483786610316380436480f51292040a040c0810caa3262040c54b07fa3e34552402f805e003a022c3fd1f19003e022803f03c207b40fd811701ee343c237842b004e031c1e680471ef200c40348d130376003c64b8995010107ee6c48551079a011c1f5846103f6031c789400f891e003a0fdc11701ee009c02b820f195507b60228c0283c3011460181b1156d020618b80811f81074e07b80cd004a1a743a041b181ee062e012863e810302441fa80aa80af379403c404580ae00fc0c58d891a1e362451380310aea0254237810506d6331c412867d204e0f4c212866f0cce19b468886b91b061a341be8cd508ea17e4766845f018a045409f815b0102074c0638037079a01a2021c55103be0f446c39015008a010c06d81fa831700fc02b85751992339403883b10aa211bc082818b021e28343b587790eee13f43bd832d14ad062e08280710aa227b481386670cda368c10c83b106921edc3dd87b90bce0f3c23a835c80e315441e881ed059a0e2c115405799ca34fc55b403f800633b2013c1170d021a243a040159b4a409a002c7071cfa398a001c003002a001458c8c531396271c476802d1895005600281e10007005467a801504ce015c23783fd0406302401f8027002a000c1b58cde8007015c1fe846f002a099c1128003000a143403e82f506f223640388b8104761f243e18475075900fe133846f00ae0ff41018027002a08941f0803f03162c444dd89bf17fe2b5c7dc8105188208043378fc10b02122c807871707b210a4213855d09561ccc290851b0c2217720c5c0030a1a01f411d800304ce089400a803f19be043c4548215107e04145a5403f84ce089400180050a1a01f417a8379043607fc01f4071820e1c3a01fc7b115a21eaa013c01500e22afa00ac2670a6e08941f08027002a2d1410482730481005602b826709e60f8423783fd002a00fc581853709e608941f0802d041209cc28b89b311d900fe1338027000600fc1b581b0807f08c4133402780ae01c4001802700ae13cc133807107c211bc1fe8015007e29944a9895504fd00fe0388267007e015c1fe846f000601f411283b30a1a025408782eb031603b408a823b0afe1db43e487c7086211d45d887ce831701c401f805707fa11a403e800506b601c4534818b155909fe01688ec84cf000c59f80031996413402b418b820a11bc08d8e13182e062c33c868d081d062e1f0811b0896384a02bc18b00e2099c6758b45044a0f8429b820904e6015c255900f156d09ce38887190e2e19a43528fa31eea01e2133cb4300e2062c55b8ceb041208941f090270cde1c5c120c0570956403a118c2250006143403e823b042e16743d5403f91fa29bc4b08963041200fc8134203822e07547a68cbe836301f4112850d010708ec45484e280e306c41018083000a0f841128cf100e22d12101c005036207860018c468363020c01c906f0cc21b24334802907c203345428117022a152c33b8003000a00a45a28f9f1c4e03d40fe810313320eec10140839686000c00283e10362020c62c41b180060f840668d3f12f60894665418b800633220b0c5530461020e11280718fa21a7a001c08300062ae4001808300e206c48268ab6810706c40668071004a0f840418f1d150a198408a8669205601d2041c0251a7e0334484406b819a11bc711402b820a24a2001c0531b12000a009c6990d75000e038807d048209cc03881b107c209fc082846f04ce155c0f683d100d6031c001802b1f0e199c3368d830d1a05841b98277043a020c01b80311b29000e13f8267000601c403e818b195d000e1e881ed00d6155c1648c65048615d403881b100fa14342798003006208ac06981e10432004c5fa427f80e201f428e427383162ada133c07100fa34ca120c07100fa05cc67586dd19110786139827906c209020d8c07100fa001405ac173189501c605a8071168a152c5a1419b8b92410a05aca6b1b1202d44d58a6a816b2d0c5358b37076200c45a283fd0a1a0f34807825f121e) (q (ReplayFast.packedGroup 6 0x1ae4346807f06f2020408a813f02720574230846f1c4a2934362806c8103000c82182e51cd20c7a03fc0031a7641346984069971a2dec5b3846f0bb6081c083806900fe110a034c10706f21ba437586b90d220c7c41a900880cf0004017800f0006019c102882700d202046b581831ae50206001818b00f219b43468da31c8e046c6b18a1507fa353a034c00300d234ea033cb8d00ce2dea03fc3fd16e1019e5b386391705010e001802f16990006000802f00ce000c013800f008601fc23780810106074c2da8ae2810711bc0018c3715322fec0668f2918721d8423a8c32810311bc0018b8d162629ec08b80cd1e520b34040876080ff000c03f4043800200c40214081970611d45c84043879a3b42013c02701f6041458940278e462dea000c00100ce00bc007800300fa010c7e5903d004e11bc03fcb7b15da07a42954027800601fc0138c371626020454c407f81420212021c00100ce00bc007800301a6020c03f80ed022e009c23787891ad62dec0f48d4707a21c546b34027822e03d422280c704861e34013847506e60c94199864302da402c3c2877f0f220d2c1b285bf06aa010c3c940ed985a2c4c8268c24804f1e343c3847507022e4461c80271add01fe00080d300ce0bd4017800f000601f40a2834b06e20d8c1b4807f08e611bc6b58b7b03d235bc6a38715079a05846b3408380ce00bc007800301060284616846f0109028608b84cf0ece03ec5bd4085986e30b4589810517f61dd423a8c388107019c17a802f001e000c03e814506960dc41b1836900fe11cc2378b7b185a03dc3be828d0edd01fe222807f070206c4112407f8fb21fac2e1873a80871adc2fa4001800600bc0c580670086031c04180f50142056c0008003005e062c033804300fa051c007878d0f1603b423e40018d0e360c3448669010a01fc1ef80011866358c5ea8b8281db000c076877f03d2091c1fe878704623092076c33306560cf43c387850f2208ac35382e68107000c0178067008601f40a3800f0ece090c03e823b01da1e02033c067215a043c017800f048601f410a88a901061dac076c8eb020a226a033c10f012a00bc0078243000601f40338fcb1b9608fc07980ed02720e84705824f19ee11bc1f383e50ee6041447587c881e701f4017800f0486019c7e58dcb047e043c001814d01e641e41fa815111d6170444d415180061e043b6811b02a2358c5c1806b15e903ce1218215115203cc3bf406781a602540878fa7006201f4841802f001e090c0ff839b047636ac1b58e99058608540d5806707ca09120ffc031021e0254017800f048641e40588a57064e0ca4454876b048622a403e80830f6a1efc21c889a83d335ac1048b7a836311544d0418b88d611bc6b140f3823633fa021c117023630ca017c00f048601f4017804301e60eb42fc84750316246c22f418b84860eb423a85f90a9a278c1af8ecd1c720e9c15582cf05b6191c453824315a607fc10d841a81e7003c017804301222ebc07941338486167472240f3848607a2048c54d08ea02441f540c188e611bc57740a382261acc3b84043801e00bc0608cdb06f2090c051804301e6152c0358b6a81e714ac5ba40c18086003c066802f08d6046c44290550cea19e4334868d02be0de466f8de916bd010e017804319be003c0608af315c2212453c40c1805e337c00783cd0b3a030423780f3170241346a640f3823641143439008818335845bc8d4508d6046c7288de31e31010e017800f008603cc0608133204e136466d825f15b904ce53a863914dd03ce1218825040e29ba060cab9008700bc007804304e501a681384d919b5010e4d08f79079a10142ce8043204e34f43358ce70ce633ea021cb470c722d02017c00f0086062c03480c1036204cc237802f03a603ca099c10508de090c09989950a962afa0d8c10508de090c1048133036207562a4831083632fec104846f209a0a040d88adf15ca15042a68475100504ce04a810f01da1dac08a82150266015a060c18b00d2041402180c103aa2b843d68af283ab152c7948d4c81e7413457040c1831601a40828043001e082403c84d9018203cc60f854b152903ce23781d30b6a2b72060c0690316003c082820900f21364121807d008611bc087877508fa15343bc854101e62bc42a58d4a80d3010c034818a812315342fc84750a3e14a2034c2031685019610a876a8087062c237800f201e26840238f79079a0f0c1e384b70182010c032840700d20b242da8cea80d30414018846f0486082403c866d1b460d1c08b8027062e0754063809107ea01a40558419015d0d1e082820900f219bc3518bfb209a308461385410a9a17e423a8663136e177a164d04d184507b62a681ec80cb2684202818b079a010c69e807d01823de4007814700ca045c28a40438316030402182c8859b03ec51a86e308e1010e23783cd13421fbc22a80430f110b2603e80c1028e284c28a427f8dca2db2060c095021e420c7d380c08317003c13f82c9059a2bac5bc84af03150b361668b450412232c38a866b1bf63f545498ae90b5a15245738311879612c4761845d07d50b26121807d01e60b246b28aeb16f235147848039196e2bfc20a42c985920b365b4808115b50b26164820911961c5433584dd15d103ce04a854907960f1c0798df2859329cc0148fd50322) (ReplayFast.packedGroup 6 0x2adc00280870132118c6734099800a000412181a1100601dc656800f19b634144f28d2280ef009401c800100fa0f7c2128a210cfa026437f80768133090c0d08035001e161404c8c14810f000412181a10a1e350401a800f0b0a34b404c884b183901e656e846315b501b6000855108c211ec0368adf1aa6352c6a18d570072009421285d3144219f476c8c211a5e03d404a839905d617ac17486070c3501b6000847b08c21544675806d07c614fc3f9406d8002090c0d08d49149235445728425000a19f4659800f19c5016e55b805119d10166403903b1009003e1cc821301a2003a027cb43003701b402d801b009e00e4000807900b203b43308f851a062ffc7f18cb680b302143688f6f137a121402c81bb039613ac6b24059810a1b44014803900b23ce433080f50cd203847134079800211dc03e8173005208247f580b51bd638bc700866b07ea12140638dfb125606ec2758f6500ce1634479404f803601b402d807d02e600040278f8518223f8c68e404f80fa05cc0008655009e1c2464c404f80f21b446d48f6f03aa346a00dc07d00da016c0b9802900a6006c02780ed0cc224ac0438dbc81db19a43648e271ede315a05ac0530caa1da41048c8f016a38ba027c04f010a1b4486940858ce2342404240e183fa0eec1024085805219c43328e2712563a5c0fe84490409013e01480010ed208247f58deb1c5e380484086670cd60fd424280c71b0637ec49581bb09d6357c01a873f17ca30a200dc07d00da016c0b980530036013c64e8ef5010e349a027c01b00fa05cc01483b30caa326c64c83fd1ede420423184250d8e3fa427d84ec803700040d0807d02e6013c515801b0e3603fc0848c11034e337a027c1a100f21b446d48f6f137a346c68c8a29090a15241e5873109620f7c275882909ea013c273869f03ca15940d1821d0a5e16da03cc029007219c43328e2706ea3e7c74b805903fa03d4224405b969601e4036802900a6000402d82430ed2064464783cb010a12140508b33077a13d41fe89690d9a368c2a380831679016e03c806d0072014c000805b08ee038403483cb010a151c5a984a719aa1f8c236891481c300a459b83b1077a1b4433280f700522cdc1de86cf0cae11dc2a883eb005e02442ff80e107fa03b45c5846d0ba624945d8892e81db2d3c236853f125903865998b7716fa071c070405b80f201b4029800100b601a4043c3cb010a028427a405b80f201b4014805300022cdc1d883bd0d9a1b446d18665020e0ff402d81f510d62d5423188a3031a220a02dc3fd00520ef43668da30002154402d8b7f010e11ec076405b8aa20ff401483bd0d9a368c02d80ed166a040c5c2405b80020ff401483bd0da2199401c847b074a021c59a81c700b6031c0bc880b01ea083466d408787fa0ef436383b3010d041e01c8b331b3e2dda07bcb2d1b3e2d5a03cc079169503be23d83a50c96113c0ba407980da01e40ea83cb1d861014000854907860f1c258857b09ea0fbc07783fd0fd903be5ba809907be2c2c5f2842d023a19e437884510a5101e603680790ed22d2203cc06d000201f40d0807901de2cfa079c5cd0bb611e2077c4770aa20fac01780910bda17fc05e823701de36a407986cf0dda2d145a78b4108da14fc18e872c81df2ddc5c58e4308da1cb407a80ef19b903ce0148b451466069429f8b4e817b11dc2a88e250732084c05e800e80f32cfc00081a1005200e45a48da900f21b3436881fd1b4619940798551071e11ec1d2854f0a1615f40dd81dd03a23a1c293805b129e031c838817680f336a43668da300f203ce5a283fd168e03b64518b4e80f336a43668da30d8e360c24680010aa200a401c847b00f22d1c6d486c7091a00a41d98b4507fa021e231842510e63fa427c892c80f32d1c00083a507be01e432785cd21ca07bc5a24079800216246e9848304ee021c0bb406d80fe2afc036807900fe44aa05ac485010902862b28ec4810b0f2c1e384b10a9213ac6c984e68107174c720407980f22afc03c806d0106082438a8abd0002018403e8046810700040308ab280f301e403640818a920f5203cc079000201f40b98063109a2cbc137872510c101e600081a90002018406b8063109a2cbc10b808108ee07b4356841b07ea218407a8078810300040308deb07fa099c47b8cc680ff22bc000406381ae00d408880d1052e376c5d680ad11ae00741cd8591071a018a03cc977101901b6505800080d315441e581d517ae194a033c02902220a5c1b6879707ea031c65e4051804a37a40e58a5c808720946ee8cc6800300040218c4a808f152425880510e61010e0238001008631341fe81531c1d011e021807d000202d2021c001163100be22d8528801f09d413c822f044d0006021800f005e00040238205000614ac5604047800200bc007800300ce01a403680471ad630dc23781170d021a241524047801e000c017800100ce01a4102806d06f200c408986b3048601f403c866f0cda1a8c346807f08de30b408b83cd008e09240ac8e110436031c0f3853a80ff000c1528c2d0bb62b5c612406d9a76306c23785b51a6101a60018b8d16f62c4c5b3846f0481019e000802f001e000c033809500d20814413806d1ad6337c23790270cde19b435c868d06fa391c6bc811508ea066a036c00300d2081403c866f0cda))) (q (ReplayFast.packedGroup 6 0x14347168be1047206e4807407f8796441a03ec5530b6213c203cc001177501de6e2807680db13cc0364077891a250a038c4f304223662036c5351d3d01a64918cda80cf04242ca4013841e123c009807a80b701bc1d9902d1edd01462378e32807f11bc01f404f819a146201fc0cd1f1219b43468af680733a347258f6e805700246fe400b95f22b2c5fd8ae8800b24a40158192800722f44608433119d000601f807f000a00e403e8003001605cc04185cd00fa000c005800102e600b432a804f11960824825866f0cd642046f589191ace1ae46fd8aed19720fd424283cb1d2e24ac01a80c7083a06ec39f80671eca179c69d8c7713e20a2c23d83211221013e32a81a1145e014468f8c9f012a42046ba8824800b00e401f80050016000c6b5800100fa05cc69588af01022bea002c069000a00fc0008061005a002c001804f115e3e1403b865500a2232c104904b123219ac6f590811ace12146fd83f515da32e42a9892b1d2e06ec063841d083e244c7b24051926e347a027c03f000200b40058003115e195402788cb0412199c3358deb2102360c6fd83f515da32e474b8035018e1cfc6b18be51859013e00080610caa00b40058003159a347c64f8f6f07fa420403681fd104a0a5c800403f801601c201cc00b007d0016034800b0006078402780791ab22b8c0028d1700a235541e580251fd619b46d1866b1bf6199c6c182090006002c6a38039000238044958d03018e32c40428d4f1f0a309472789651aba016c698408588c63be41268910800b000c0058d47000207845718d391aaa00146588a871a62176c10888071c02108420b841d102a1ffc6d687fc80f30784005800300fa05cc03c808395f635ac695808180723dbc444808480f30fac03bc07d0006002c0b983cb00f201dc84040799a3e412c6b340778412334a027c00100d20784005800316e22e345bd83fd009e2d6c53d80390ed200a47b7888917121b1c36686d116760f2c6d186651d2e031c03b8b831f0a2c4c21580831722020402dc39d02220a5c02d864e80ef0ecc231842509da235427c8910809f002c0018b71171a2dec03480011a720fac5c483cd077229ec36386cd0dae368c02780791722174c236807680f317f41d2864f0c9616342fb8f85162601e4040d10116cd01e61d2811110e9013e005800316f62dc40008b83009e0f7c231842520b603d4077406d8016000c36686d11b4619c47f5859f19a901a600084770006002c03e800100d20fa423d806d00fe013c03c8d1719d6353c571820907be1b4a03cc00b000602041fe807915f634ac7b78deb040202163688085198501e61fe8deb00f21fda040c0030016286c6b58aed1a3e293c6b18d6f04120f7c7178e010fee136c6f5869f0926121c06780cb0b9e047c1fc821e80db002c000800300fa22bc02781731a8e33ac7358d5c80d301a40018001001611dc23d83e300da345c6a38d5913de3572036c07f0006002c027802d00da2bec6b58d731a560ff41ef8deb04a61fca036c06d07fa06646f5406d8016000c03687f280f3174c1048cd480db347c2a18d6e80d30004001800b00fa11dc23d846107c622bc02781731a8e35646a78d5d15c610942e98039004a3b64510867d01ea309469888431d720e640b381df0166016e056858b1b5a179446b404f96f62dc453d8b8d17062e441fe8029009d0166215810121fd013e2e98464803715940e7400f88da231a005c01b19d6006c0278059001e002c2a4805a8017006c0278059001e0004005847700d201b42a38079010e19b46d180011f0a300c7278cee80f32b1457282090a8611b42e988c511ea24cc567833d065a217c0868e0280db01a4027801b00b2003c000800b08ee020403680870cda368c04c800100a201e204cc00119aa393c4c8408796ba389a040c0690036013c02c800f00162adc5ae80011c3e01d43368da30cd637ec7008081181603cc70a4081804a00e40008e1f1c0201446108e1512ca173445a8d2e80eb00945ea8de9181501a600d8ce480b7016c664400f80b200040058477009e006c048800f15c2356c6a2802508da3e1461180ff08561dd42eb8c92801f00040348001001602442a884771c4a0164027801b001e01b401c8025010207f410780750cd637ec71081bb20d2225a03ac2430342111403a8bd51a0a02f464a408180da00e40008e271c0219ac33680c71bf6368c03c8f851016021c29f8080810f0094613896519c501b656f806d15c9003e000824303422b6c26b8d430a7e16ac00281251956003c60c405980360164675408188da200a02cc001001602040f6847700363394677846d0ba633a42d5805880f3355c7278dcc80ef14fc499406d88da0342005c04f0036000403e800b008f01a4023400b99d233ac036807f156e000401c8051004a00140d08d111a1e288464b842508c6302c33e810b001501b603f80010aa201b477180b500f22b7c6a98d4b1a86355c01c8025084a118c51085d30bae01dc61088071a5e083c421832d0f6d01e66758079000a021c04c846308da354203ccadb15ca01e4068c5d30b5607ea05ac07f00da00042a88243029e000c30683a5016a354c6a58d43084a118c33e88030fc20a7c32d8544816b00041d2855100fe01b405a8ae11a9a351401c802507be2884611810b1d722edc0bc40b59dc6) (q (ReplayFast.packedGroup 6 0x386c70e866f0cd6174c38586a30d3637ec282811700b63d2c13d902303820964111818b0182063c0048055019a37a433786a30a6e408c0e0866b1bf6009402a82cb0412096411184f30d3609ec08b8e1d0ba6386c1c286c101961a5a060c025058a0304067865881830b14147838480b702d408f8537024a0824279800b1bd219bc3858505028e016c243815080b7015c092800b018201ac02d40c1824a02d40058de90cce047c279810b084e015c10485371c3619bc44c814d0d46045c3358dfb004a3874076810506ee0dfc060824b01d616f406786970d0a048400381290d6a0d5c0738122825304140284121884e0ed4012806f00aa19440ab83ed1fb5030610485371bd219bc35184f30e16141438b80251c3a176477480c10dee126c1fd870e81831bec39a80c0822f08840df82588217047c02b8125001602d410484f30a6e37a43378667029a1c2c282866d0d1a19ac6fd87170d46009470e85d10bb219742ae86d50de61bdc39c86fd0182088c110817f01da0094037810501d6227412e849b03920ecc34a80c9007604a40ac40eb849603aa076c05700b7016c08140eb86fe1a54067c0c92041030629b84f304b60d4c12c405b800203ca02bc0b5023e0494279800b07ba109402d8150801703b455c8a6b02ba002c06080cf00ae043c10b81df0f6901965f0885c80af002c04a80cf00ca2e74058828300ad019655c8a6b02ba002c4ae801515360414060806480af002c067895d00ae04ec09b8ab914d6057400a8a9b020a02540608e890096022c7cd8065806a019202bc09501120234631801700920a141b38b9d1289005608b80eb024e042c24c8d0a8017257455c800b1ce229ac70180c102ba2aec5598abf1516005455a80571536118c55f8ab914d6030408c8ac30ba6426c55b4119822211ec3ba405797f6119c08c8fbb095a1a0418b80570cce1bbc44c800d210a0a34209844c802b2afc0058abb157239c453580c10bb6048454d8467002904865358ab91c062afc17a818d1582057410b895900162aec0608f951a163a2c41582ad03d2080456185e702421f4c0fd8aa3090a427a100cabf031a2b040ae821700162aec55c8a6b0182153423d8463118907a606c8abf02ba2acc53580c1019e15042a18abd158616c423d841a831b29ac55c80c100de2adc016818d00f506ae373905a833310940f4418d8766002c0ae866f0cce1c2c8718ac9180e336a067ca6b01820fd406740c182ba37d455f400b94d6057455f8df500160f2c0058161157e000454d815d156e00b40608cd5158e041403d866d1b460662060c0011536002c55f81ab0a9208045fd854300022a6c060818d1221080655f8ab7119619ac6e0802d1d662bba0d5c00115362afc0d58bfb158506661fe8f58831b2adc78c866f0d46000454d8abf02ba2b1c2a183811bd6246432a88b91cae09741fa848503320eb419981bb06d9002e0c6809100162adc38a8abe80172afc0008a9b02ba002a017c09107d601340458089005e149c22c4199957e000454d8ab117f62aaa0c6c18d02ba2aca0c6cac1157e2af40c6866f0e16369c55b418d957e232c55b40838aae0fac73990190e5e3f3404184e90ae607420bac10908c616520aeca6b15aa2afa090cac304162aea08bc127011a06bc8598a2c819f37ac55b4015820a005421f403d9ede2dca000c20304023f8401e818d021a3e140ae8001024a03fc0838860807b3e1401e8fe102e900f61008fe1029e111409280ff040e045c6f486670cd619b444c8dc11b4606647b78e4f023600f406883cb02c100f66f4866b1b823dbc0c58dfb041215040e58e7f1b62227433f8e21019e032c1a78121007a1ca208bcfe1042622bc08b42139fc2049410382090402083607f8886840f3f840c88201024a03fc1fe81910e1e0492101cfe1024a3f840b98fe102a108067f08078805b00b422341ff9b7a38120fdc2d707120c4a0f7c5870bc507b624784911ab507a62318fae83cf3dbc00f86d119aa19c46f441e1809a1cbc7e68be1018a26b20efc3fd156d07567ca8d0b1d16074e1cb81111b92073c23d8178839f0e5c0888dc90526098405680851062022c5d89036828718140a181ce811f40d41798369011d07467a9860b039f0dbc04641b9809a0ae20d8c86309c221e20d5c08115d906a64588da8802300a42378010834f159486041a5821e02b2008cf6f07fa033436884230cca1014837803707890036008800d21c5068e2468da90a8223a2083c209020d066e15f856a81c700441eb80e2800300045e44199800209f20c9c0011081048e000812282430004090419180022f720c6c001179d062e00089a6830700045cd417580022e520aec001172d054e0008bcc82a300045dc414d8002266a0a3c001133d05160008baa827f00045d2413980022e9a092c00115f9047e0008bc2823b00045e8411b80022f7a08bc001150504360008bc6820f00045da410380022e8a07bc001179503ce0008bbc81df00045ec40ed800229fa070c00117cd03460008bda817b00045d040b580022f0204cc0011345006614d8018810f1ea412887bc80a33e24336868d00a1021600e8017015102060408ccb157200045f840838ab201345f0872f057a0f2c7e680c5081a41c41c88d7d0aca15cc2d882790c92120410985e881032ae403c80410486) (ReplayFast.packedGroup 6 0x68400082bd1c120f0420680230aca15cc2bb81d10942061471e82270b661ebc2628b8a81df002401382af0486068415e81d2804f03bc01340458012090c528804481df002400183cb03c234e2013c00900061cbc08a80f7001203c4064802703ae002c0778077168a174c5a740ef8192009c0788b7301de2da2078c00901e60504739804d048603c45288ea10e5e04540648027057a000c23a839101ee2d0c00481d700162e7c03b81fd0b9a09e416f864e81ef2c8c587827f16ed009e004800303ae002c5898b2716f610ac0138f6b16e103ce5a380090006111439780eb009a1e6c0628fcd07960af480c8d7b0976158c2dc824314a2245c73982b109960f8c20840f18012156400181d700162d140788b151652437c5b940f18012155c5a2800303ae002c2e980f101de2c3c436888b16d903c60048551168a000c0eb800b16262c9c013888b16e103be00485d303ae002c03b8b4281db00242a8855903ae002c6808b8316ea174c03b8b6a81d70ab479b40e7908e0c14073862d0c4a240a073c305120a18cc4a340e19a5a007c5b040d1844e0a543cb40cb8526069205bc0771699020e05b80831042133441b40b79076208c2618838810712fc263881e80070024001805b009203240268083079602dc2bd856f079102de004804900b6000c0648083079639cc2ac80b7057a0e4406583e3105d033e17b831506360c2447140cb8012013448b804900b6000c064808301960f2415e8e73072202dc1618db70ae2132c2ac827907c600240e8855904ca38f432582d505c20cf405640b588c6109405a40cb8012012400182bd1ce60e4402d80830796245c2ac80b7081a15cc0e883e3105e38f43258279067a0d64078408380120af47e68bd30af6103404184ee8007000c064d0190011000e00480030aae016c02482bd0196103406440cb801215dc25d83e517a5032600483e51f99000e001805b013211f469c40999de20022024c009009204dc0444045857a0b0c00dce730011000e12181a100121cbc0048003019604dc05b82bd1ce60b0c11380091b72179c02d812708fa075c7398047016e182415e8095052a00d44c98ad3016206d470383a101d209e413681971a02338c262830f08d631fa001c0090196049c09b805b057a075c0058047019e11f41d880990192011400d8435021e086467189790005006e45d801b0ac610347aa404598f232ec0228d48819f002406880950196049c09b80b700b6182415e847d08e60ec473982290586008c07080e9021e02942f38219019e36ec6df8278819f08643d785990c1e1f2c16b81b1190e033c26882fe81c317ac3d7839507560cc405640d18012049c02d80d108fa0ec43f38c4d08da24b2068c0d10a7214fc64040d198fa14d463d40cf913e04ac5a540cb801204dc15e805b1dca002426584bb1a6903265c58c7f1ad210246ab40c198a203045bb870f1a8503060288b6d18762dfa05ec72f001102de004822d0276023205ac025130d027e48689af13d632da04cc59b013207b46624099935e123c65940798ec61d7412b875880e32cbc4328b4a80d7400c004406398a62a9c58c405b9726002202bd07f0011011e0268008808b242c349402d84121102004c00900f100ae1e6800a801304940a8817300b601ac083802d008a002c00489b10271002602d806b005a0114004800b00ae04340a281c1008e064c0154045915e04e402280bc805b016c0358107005a420409c402d80d6041c0168063001626c40a8402d915e016c0358107001600b403883fd019605c408e407180e204246f5811c80e301ec335866d1b82368c7b78ec1019501ae0c8805787fa015c6f54067915e002a02dd04d02a1015e08380b48057083c0128f8f013e00ac3354055939a1c6a01dc5870b71002601d800b024a002402b805b016a01540c5400980ae03cc0008103023e002c004803b024a00947c3866d1b4619ac6fd810500ce02d402b805b00aa21c425e814501320474028806b1caa2fbc1a881bb039a032449e8e4f0305019e0058125016a015c02d810d00ab36a400f86d101ee19c40008f89027d00ee02d8057016a049402a80010076297c09f403b80b60494082803b0e36043201dc125016a00ec00f80d08077049402d80b500ae00ec02a805b024a02d400f80b7023611d488a405580aa03da01dc0b5024a00ec0838055803e054201dc11f016a14d42e984f3001607dc0924009823e02d409286bd00b602d402b8009092e049400f80f70002102409f400980ae02d40058125004a047c0658f870cde1c2c04c800900e2122404c80cb004a3e1c3368da30cd637ec082846f00a239545f7806b00ce28541a881bd038a00ec21483f68013002c092805700b6032c05a811f00d60494279820f004a032c7c3866f0e16015434d800905460a840de817b070637e40c74009824a032c082800906a2014205bc0b719aa155c07040b78ab2154c0a940558bb212542844009804a3e1c336868d0cd637ec337869b020a083c060800900aa07141c186c10d7e1a5c237815b016e033c2e884291db1033e0378f870cce0edc082820f019e0ffc7ed40cf841e01bc1eb84270ca205f40c486f30bb224e2065c0ef000204e2004c00901920714162818e81931aac1c140c185960324251405b823e02d42798125001600946f482090a6e)))) (q (q (ReplayFast.packedGroup 6 0x2f40238189003606840d280d1006a07540318dc9032620ac0868003033e0e4c1898e3f10a2378441884a8833f064c2f383028303060404b402f812e00bc0c0c52302ff0f9403b402f808e015c000802f07c60782051c0470312025c0d080a300b605fa051c0470312025c0d080a302ff00d40db40a382fe060415580470312025c0df81b9017a006c084802900a606840008727009a12141de86d10ce2067c05184cb1062169a0cfc193021a047c089882b05f1028e0848029052e401c05681fd01ea01ec051404d806a01340cf82970219062e45085f3011905c60848c8f1b4205420adc115017904fe1e581708147028c0a980a7027e2e7c061c0c30015024e0d8819080e30d141a18297003d018e0c580010b0a0a540ad401d803a024c0ee4003800601c200ac00300c5002600480030029073e0e7800883c3078400441b9800606e40044143828600220f9c003066900be017800880ff000c03f800883e3000c62a800883a7074c00441d583aa00220f6c0031d05023e047800880eb000c03a40438006010a0dbc003036e00220f5c003220a00220f4c0031405077e685800883bb1e6c00441d7800628220e8c00313c1073600189948393000c50341c580060d320b6c00302d9070e001853a837f000c72641bd800622a20dac003065d06c64b38008835f000c31e41a59f5600220cec1af0011065e00181c28327000c6634191800638e20c7c00319a906361198008817702ec004418b978a00220c4cbe1001105060a08008830b3f3400441839e860022061c0c3001105fe0018fbd001105f6773800882f73a240044173863200220b8d0050011059e001902882c73e54004415d9d1600220adce0d001105660018d2a82af000c2ad415380062d620a8c0031a4d05360018c5e828f000c62e41458006348209fc00316a104f60018d288277000c60741398006261209bc003145504d60018a288263000c68f412d80062d4a095c00318c1049e0018238824b000c5fb412380062c12090c2350011047e00183a6823b000c1d7411b80060ea208bc0031a35043600182168217000c10d410980063322083c00303e5040e00181f881e7000c0f8404180820022078c00303e903be0018c9c81db000c64f40e3800630f2046c08d0011022604480088117022c00440e1827a002206fc127001103460968008819304c400440b780062d52053c00316b502960018b1a8147000c5ab407797a60022039c003188d01b60888fc880d3000c1d68baf014501360048003009901960018dbd03fe349a030c003115901560328008809b06747308c548097002402581ad011500fe0018a04804f0b0415d8148803f0854001c01f0006002412181a1057a013400d80d91dcd000e004803f003e013412181a1057a39cc6d981d3000608642ab81ea8007002400f8001009a00fc0368243034236cc1cf8055004e01845068e73057a075c00580250006074c07e85e7043220ac03d866d1b461dac7fc806906260a74053841a80d301a4070406d8012007c12181a11b660e7c73980c9009a000415e855908f620bc0e9847e807f002400f80c9009a090c0d08001057a00d400d8ee7055a077414a803f036a011c477403f8012090c0d082bd009a006c773839f05c616bc46b80091ff234e200fc02700aa007c6728c4b0012000c013800503ae00fc005405599d633d4001802700aa002412180df00e601b41cf8db280e70024000824301be075c0058027004a000c4e08c31009a066415e826f03a636ca036c009004e03fc21580010486037c0eb800b004a013415e806d14a63dbc1fe8faf21fe3b9c6e486c710c211840e9889902ee337c08a83071d5d01b600481d70016009c0128198808b2264071908a804f2d2c0048027009a01142ab85590192000400181d7001614f40368b7317222c545c28b8b0766440c6d4406d812e009c064853d043a013402285570002000c0368b6d161e0ecc039406d8012025c10e80c903ae002c05280770ba62dec03687110d9236a45b44077801201dc0528027012e032429e821d009a011429881d7001603bc08880b680ef00240528243004e06846d98097019214f410e804d008a14c40eb800b01a203b407780771fce2dc203bc00903ae002c03b806d141a1c44382885881df371c2838b710e061b6403640ed801203441218027034236cc0268045012e098c134800101921564304800303ae002c41580ed06020b5405b85e7114902de05b889681db2d7c03b8b6681a30024013804d008a090c0d08db3012e098c2e685d516820a4c84940a5804e0134022800101d901ce0398b89085e2dfa04bc9170011013649a8008808b0024013824303420af40268ee705820112026c009009a03bc04b8009000620ac06880890116009c1cf80c9000203cc0b180a5006a086413c82df105e03c2079c009000620ac068808b004e0e7c06482430342000401a821904f204d42f582d101e3179c2f98a4281a3009c0f580350431025e004800301de20ac04482af055a009c06482430342000415e80f108f6059c0b18d7f07c6179c2e580f303d6086475280d1012e1272079c009004e0324000843c81e303bc013839f055e0ab400480270192090c0d08001057a34e407883c90976158c2b88e3f099607443258dc90b661042078c0091a720fac01380c90486) (q (ReplayFast.packedGroup 6 0x118c2378a3f00022742058c98d131e11bc000897c809f0c343f68017802e01040188e16802f0a1c1448017006a011c0114017861a0a9c15a8283051202c46eb80af002e022408a804f07fa262409489d0809f06844c689fd009e275a058c2a70566035c02d81a1000204442bd80b1131a27f40e0851908261e82058c001054e0acc06b81a107fa262451f89f51462118c10581c10f4611ec523405b861a0acc153828301622eb40568017006a00c4063808901ae059407d805b07fa292c4c6865513f9016e0d0812f0ff6016c3cf40b1861a0a9c15a8283051202b40588dd7006103ee0d089890a3227d207cc04b00a5032e01980cb002902fe0df80d0807f030400ac0bf019d000e07c80030412005401f81a101dd00561048012800703e40e68003037a07f407d8cf502063dbc82686d1002a19c47d08a1900123022081c04101c607c40d6827081f7073407c8cf501f633f4000904d002903ee07c81cd084a03ec7b0801481f7006c50b81d5000503e60218b4a80ab0104060805480cb10ac37280fb022a3dac02080888087260c4c08b4501de000c0de81cd005207f407c83bb0d9a368c14b803507fa040c37a8b47084a118c21d8501030a010c1e584ab00ca2d22081c1cd0006000403580151cb22c0a07cc1cd000603d4088810f168a005472d8b0281e70b846eb40f1827e320a049c04902ba0b0a041c5a10b4609b4530406988de11ac5ba405b84ae1f7a01cc05b0071016617082d5015d00e600081130d6601a401c80590056213a02cc04105da022201cc0010d66016406680930106004c01c8b5f161203e43448e2b1a0e33aa041c0cd02261acc0968b0b16c20de407c868b1bf602845bb83cb103a020c429409380b2033400081130d6611bc0968b6106f2024a02cc00116422c745f58b1f00b215b45924083839203c2034c0690002072404180f10362047c16b82cf0002044c359806181e600d403040f3815a02a446b85930032018608680610ed5020e0008041006206240c8811f05ae033a034c00100d201045a28089010604545af8b1d0dca2c1a041c00102261acc0798083168903ce000812317d60de409940838082022408a800116861b9458c40698002044c359808300d204b45b08b2106f2033440d4069800201a458c40838002044c1728b450282375c1698069163a2fac58f808300b101a6009800102261acc034846f007221541bc8b5e81e30b646eb409380021d5c0498770807300e47b5842b160d01a623a806881df00ac06e40ed85560aa409340e38082022a06ec0410062022404580db81a22334005405380a6040a06bc05301e5034e02980f080173b4400540d1a036002a067c5f10015032e06e800a818b034c00540c181b6002a05fc1e3001502de1e8800a8157035c00540318062002a019c03300150106020800a80d3053c03440a7935e249a052cdb10025028e0d48012803b025400e40a180a23952041c5cd019d01fe0d1801280cb014438040638c76269202bc13f00fd01460e580128087011c1e4403b8e1e328a017c2d70239004e02381090052014c01780a3015600ec031805700ca0f2c07883b100860f0402884c50b1a3e646d680ad010603d4066814d01c604ac00980a480a302ac031803b008e015c03283cb017a04540a3811701ee21b4028406583c20faa031c03b0156028c01780470312025c05e8053008603140a4807f018a103405085770ae615947f28405022a03c47ce8063098a16347cc85b905b6032c05681930bd20bc4085831280c704241d9814702a204f40a28117135e13cc1fe83dd0e923672021c0a3037100ee02381a50002028c0178109076600ec03f813d02e205440a28043027500ee0178109097a0194031803a80cb12f402381a50002028c017805302120ecc03281c703ae065c1dc80ed024a010e87d86c6807700bc08484bd0762014c07880ab017a034402380010146025c014887b077a1b3c32b803b008616a426a84ab079210342b285730b6616e47a9847b0746192a021c891111a12f4262888f1f3a188c1f1857107e6063a01dc109005202ac25e80a300a600bc07883b1111a0ef4367865710f6011c05e80d10002062404b801b03420e1c44983e3110618740c7803b098a3974132403b897a070c08481a10b5200ec26a82ab0a26074c0ac8043014d02ae0bf81eb014700bc00f802f008e1cc408483b1037a237c08483b100a603c40a880ef00ca0762031c9af03a203ba017c047005e1cc403f402f8156012402980a3005e02fc1f18185081a069c77280bd0036025c0d0818d00c600d414a80b720f2382c0f640bf817a028c00d8097034202ac0c6804900c60604029802f02ba011c05f8035012a0a546d780b7155e382c17085fb0df221441e481ed1dca41e205bc0bd0146006c04b81a10156063414a8095006a018c084802f022a42b405480af000603d41fa88610182054c09681ab016d02fe0c780bd0146006c04b81a10156063402480630302014c0178047031200d404a8295132602fc55787af1f22039a05fc0bd0146006c04b81a10156063414a8095006a42b4054810d000603a40cf40ab80c6028c0c08053005e02f40238189012e006c0d081dd01d6239c06281c5017e0bbc05583c907c62ff429381b7031e04743d741b78df2191c0e4833703e612ca031c0a302ba) (ReplayFast.packedGroup 6 0xfa013c04f000e053c013400d808206240064025809e001c0a78025004f00ac013400d81260032013c041011206240718035002e036c068839b037e41e40488026804b01640128057006d00960038f890cd637ec0128129022a41440444059800e413400380031e3219ac6fd80571caa01446794053802e02fa027c005000e2d3c0028cf9000a4134677404d96d2028c5bc403f8f46095c401403780262da46a18d45001f08242a080a70149003602080b103e1001e01f8007000a002c6774007807e019c01f847b009e002c084837300b200dc0648007001a014c0dd805104ae0944007847b02f203640058109002e00042a98ca50afa093c3dd8dc903be06cc00f8eed09be013202ecd4b08c6350a029c47b02f2031c012805d00063bca006c03f08f60dcc0038179018e013c71d805300bd001e1b9803f0016013c23d8037022a0164084800101ea044471d82050cce226467380071846337c6a28eaf05fa02d2003c03f0002002c1b9847b00b2013c01b811501ea04440848e3b0cde1c2c333889919ce003460e8d2d085a3cd407282fd000e33840308d46801b00fc000800b06e611ec02c804f0222339c0128425001a05d460a400d807e0004005837308f6013c01b811501ea044408482051c76199c673866d1b4619ac6fd8025062e001c006806112ca34c2030c03f0016013c07a8e3b0cd637ec0848111040a153408687bb04ae388201bc059004a042403681770112081405c80c7006e37fc03d405981be05ba029c04f007e002c0848743004a01bc000837303760144128856700f615342a98ceb0cce35546a590e31a85013e01f800b168500fe6258b19189a076c039402f856e0aa40294019810204c2002c0030009003e4ce8c20801301443ce4005801e018c30681b1036a001400580191fe600bc0048323108600fc2d085a3147a262c4dc80ff086d00fe1cb81b1002e05f4025819d02ca007c05686cb006a164c46b4009836a046c0f4826b05b2002405c8060805f0ccc0864019836205ac0b4816d010a0222007c0050016042400080170c1a003c01f837b005e0f9c04c804f19be020c5b78d451846075408880ff031600643bd404f801604242a1800b0002005c30688110c6a0bec40985a103aa062a017c063000a003c00080170c1a00bc2d1818b03aa043201fc00f01661f843f486290fca0f943ee401985f618ac30887ea801f001400b860d001e16846cb82a90556073c2f3400f800a1834007800100fe0f9c06a400f8c1a000403f861a800b018c086801900c60164035803f010e032c002801307020552002c04f163229645f58c6910fe001400740cb8026150c0658381009e31b2065c7e90c521f84059c3e30fb9021e306833d0676021c6fb80ad106207ba043c60d00b2021c06a83e70c35021e19d833d0282005c2d185c50286178c0ae86010b22163c161801f015a0b741b6403f8282005c306804101c602240c480cb010e168c22b80dd07ca039c01f823c810f183406580e30282005c0438869007f00c407d801f007e060a043c60d019600c404388e5016609b2065c031002e168406580bf816e0372059c0410312038c1f480be810f00c4306833d0676021c059801701f60f8c06e40fb8abe15a42f140b3802e18343d78157016e389406e40878b0e37dc46b405980b2183423e80d5005e161c6fb80b31b2e0cf419682ad015a02140ee83f1080501c601181b303e1016600e860d08fa062c6ec807f010e295c038801f067200d407d8607106202bc05d84ff1bae023402c852501cd03ee1b881210119021e02080e30312021a03fcfff1d020232017c02f0fd61fa430987e0805f00bc40c862d101100be30a8621100d0066306806302ce00bc03f82d9036206d405680fb11ae02a42c98019003d03ee0318035003d032e2dd82e105be033a043c60d08fa062c7ff86070a4a15841f5808701cd02e607e8b69161204045af4087816e16ca031c0630f82021c3d8861f0c421eec07d87b6810f018c3e080870c1a01fc16d87b30f7a185c30c87bb07d21eda031c0630f760f943d9406381721ec4318862b0f7a018c3df40b9810e06bc3de87b30c5e0f8c3db4087802e1834000800b021202e43e085a31bb2062c0b181df1f221efc409839706821ec416882d50c4e021a05cc00b000217b406587b70172187423687bb1a8215242f78d468197032c3dd80fb87d21eca065c6110c2e187c3df87bd0e3a1ec205cc7b70f82186431086130f7a1ec432087be816306cc70340ab8172375a053c21d012d01fe0d8811c805f06c401740338062033a005c14f001600a4033400b80fe33d405580b1001601040d28003041a00cc05340b187fa053c00180b081570ff400183be80ff01fc0098066806700cc06580410312005c05580cf0096006c0be407f80fe0ff40a7806700520824058400b816e002a058cdeb005101fe0a780670052015c03380131bd219ac6e08da919e5002e01880ab0015010e12c8e21043a00dc0454029809e2c645a58047034a00a402b807f00862e7a03fc4f307662ddc5bf8b0f22063dba014cb4500ae2d3402381a5003600a400b8b47033201fc588810103aa337a03fc017169201fc0ea8b40809f00040278b1880b701ac01c404f8002004c3e88974802f013c00b805b01ea0c3405883e30ff102c6058870f1472))) (q (q (ReplayFast.packedGroup 5 0xf2015c00503cd005e00b9070804f001c3f04025800a31c2011c00702bd00860028d5c803f0014613401d800a355a00dc00518fd0066003825a802b001c12e400d800a2dca004c02916d1000e00180090fe233aa004c009000e2de45b780291702119c0668f6f017a1b3408a868d02bd00265b7802916f2016c0328b10800f001c0a7804f0012003400d8379021200c4020801f002a008c00e80390122413400c401f821204d409b81390422449200ac021001a00c4004801f0066005401280a8802b0034010801f0066038c0d98007029e002400d8041011206240188017022603a4024817b07120054057810b106212a418540258b2e065200fc031018a015200dc0090326013c0068041011200c40718007029e006c2a6810d003e0074038401f829e111401c80e102e60814742401b801a005c0048373009e0a44077400d8012013c003801306f2006c00f804b029e003402b80d301f200bc15782d105ba2b4c4188cdf000612a43618348803f0024086401b800e053c027800900260de40068025021a007a006c0130a62154c66f801b1bd219ac6e08027040a014400640279a5e3dbc69b401b96be39940518b62801b004c6f4866f0cd61a8c6fd80428013001c004800d0026009c0698dbd003614c41d887a510b6027c7c481050cde19ac3518dfb0086027c42d8ca307fa00ea00dc00d0012009c069801a804f009c00284bd000e003400482f5009e012c06b85b105260b7401582c7175100ae00680090096035c16e84c9000d009e004800d009e154c00dc01b00250096009825104aa1e9a00fc7950025006e001801f0f290036004804f001a154c02980b70b4a2402006c0410112062401880e30012013c003814f001a006c0878027019e009404d4027808202240c480e3009606fc0158106801b038c00b8293001a009c019804b020d009e02080890312038c04e802589fe06cc04881f08037006c02081890062038c004801706e6235c060800d003e0cfa006c0310082381c0cd800c803700c42af829900360254087804900aa02a200dc299009e17842b0804100120dcc047801f068100260028297030e0bd4003814f004a009c732801b0faa1d7c05d80f31bae1fd416e80090295006e0028007029e00940138e6500260a5c0c382f5009e0dcc00d84bd0aa600d405d80f31bae079401b814b0f32095c3eb403780261ea412b880e806b001425e875b00f2052c27287648037001c0a78025004e39940278047011606240448115003642b407b80510eb203e40df802b812203aa00dc0470112009c00d808b0026001c012804f002e053c46680ab01da1534048806907c6) (ReplayFast.packedGroup 3 0xa400640158036002c00e4005827e00440238003001200c4002800b034a02f4010800d00ea007c08a84f307ba199c07f8044800b00240018b19004a00140378de9076613da008c003002a1a243348de90d1637ec364801100123dbc0508b6c8023000c00a86890cd237a434787170d9200241e5813f00ee00bc04b84ab0022058410e8b710d062daa00ac00908de03340ad80228013015c00a8b770012033402640158026015c001800f19e5001e00184f30a6e0f2c03b84b5030a154c6f4802d03ee19bc24285cd0d46005400c81bb043a01f4046801706e20d8c32580071cad001600280f080630014680402f800a)) (q (ReplayFast.packedGroup 2 0x3704002800700560092002c0091ede31ba000c00b0796000465280048017003c008800b0012000c58c88d118d5002e0078011001a011c00480030002002c0d28d4b00ba2db461084250cfa03fc08c8d2e801f004400680090006014400780291632000423d8b6b08c61e8c01382d701f100360018015001e) (ReplayFast.packedGroup 0 0x30c009800900060044005813f00022c646f482090cd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22903 : (runProg 6 (evenMask 217) (s22903,get4 s22903 0) p22903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h74 h85 h99 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22903 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4883 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,Z6398,Z1107,Z1107⟩,⟨(R u44 Z2131 44),(R (R Z7320 u21 21) u85 85),(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z3257⟩,⟨⟨(R Z322 u8 8),Z5383,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6737,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2516 121),(R Z7486 u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3443⟩,⟨⟨Z681,Z5739,Z681,Z681⟩,⟨Z1506,(R Z6918 u70 70),Z1506,Z1506⟩,⟨Z2768,(R (R Z7626 u21 21) u85 85),Z2768,Z2768⟩,Z3799⟩,⟨⟨(R u65 Z859 65),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,(R (R Z7028 u70 70) u118 118),Z1626,Z1626⟩,(R u57 Z2951 57),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4947,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,(R (R Z6446 u21 21) u85 85),Z1155,Z1155⟩,⟨(R u44 Z2242 44),(R Z7358 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3274⟩,⟨⟨(R u74 Z498 74),Z5432,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1364 27),(R Z6790 u118 118),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2588 u98 98) u118 118),(R Z7512 u98 98),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,Z3546⟩,⟨⟨Z749,Z5789,Z749,Z749⟩,⟨Z1526,(R (R Z6940 u70 70) u110 110),Z1526,Z1526⟩,⟨Z2832,Z7678,Z2832,Z2832⟩,Z3835⟩,⟨⟨Z934,(R (R Z6120 u21 21) u85 85),Z934,Z934⟩,⟨Z1650,Z7068,Z1650,Z1650⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4791 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5089,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1200 u85 85),(R Z6553 u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2354 u38 38),(R Z7405 u110 110),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3303⟩,⟨⟨(R u91 Z554 91),Z5488,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2649,Z7563,Z2649,Z2649⟩,Z3616⟩,⟨⟨Z768,Z5858,Z768,Z768⟩,⟨Z1548,(R (R (R Z6960 u21 21) u70 70) u85 85),Z1548,Z1548⟩,⟨Z2872,(R (R Z7754 u98 98) u110 110),Z2872,Z2872⟩,Z3891⟩,⟨⟨Z1001,(R Z6284 u118 118),Z1001,Z1001⟩,⟨(R u99 Z1799 99),(R (R (R Z7104 u21 21) u85 85) u118 118),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u57 Z3117 57),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,Z5175,Z183,Z183⟩,⟨Z1229,(R Z6708 u118 118),Z1229,Z1229⟩,⟨Z2435,Z7432,Z2435,Z2435⟩,Z3352⟩,⟨⟨Z622,Z5516,Z622,Z622⟩,⟨(R u91 Z1430 91),(R (R Z6845 u98 98) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2688,(R (R Z7586 u21 21) u85 85),Z2688,Z2688⟩,Z3742⟩,⟨⟨(R Z803 u8 8),Z5985,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),(R (R Z6986 u70 70) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2931 121),(R (R Z7834 u110 110) u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z1028,(R Z6340 u118 118),Z1028,Z1028⟩,⟨(R u37 Z1974 37),(R Z7159 u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3197,(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4888 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1111,(R (R (R Z6410 u21 21) u85 85) u98 98),Z1111,Z1111⟩,⟨(R u99 Z2211 99),(R (R (R Z7329 u21 21) u85 85) u118 118),(R u99 Z2211 99),(R u99 Z2211 99)⟩,Z3262⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5402,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6765,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2548,(R (R (R Z7491 u21 21) u85 85) u98 98),Z2548,Z2548⟩,Z3470⟩,⟨⟨Z691,Z5750,Z691,Z691⟩,⟨Z1510,(R (R Z6922 u70 70) u98 98),Z1510,Z1510⟩,⟨(R Z2778 u38 38),(R (R (R Z7631 u21 21) u85 85) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3814⟩,⟨⟨Z887,(R (R Z6062 u70 70) u98 98),Z887,Z887⟩,⟨Z1632,(R Z7032 u70 70),Z1632,Z1632⟩,(R u121 Z2974 121),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4963,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1180,(R Z6472 u110 110),Z1180,Z1180⟩,⟨(R u37 Z2284 37),(R Z7384 u110 110),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3278⟩,⟨⟨(R u74 Z506 74),Z5442,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1379 91),(R Z6796 u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2593 u98 98) u118 118),Z7520,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3564⟩,⟨⟨Z753,Z5805,Z753,Z753⟩,⟨Z1533,(R Z6945 u70 70),Z1533,Z1533⟩,⟨(R (R Z2853 u103 103) u117 117),Z7683,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,Z3859⟩,⟨⟨(R u27 Z945 27),(R Z6146 u110 110),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,(R (R Z7082 u21 21) u85 85),Z1654,Z1654⟩,Z3052,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5116,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1205,(R Z6568 u98 98),Z1205,Z1205⟩,⟨Z2403,(R (R Z7412 u21 21) u85 85),Z2403,Z2403⟩,Z3312⟩,⟨⟨Z570,Z5493,Z570,Z570⟩,⟨(R u27 Z1399 27),Z6824,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2656,(R (R (R Z7568 u21 21) u85 85) u98 98),Z2656,Z2656⟩,Z3633⟩,⟨⟨Z773,Z5870,Z773,Z773⟩,⟨Z1552,(R (R (R Z6967 u21 21) u70 70) u85 85),Z1552,Z1552⟩,⟨(R u104 Z2891 104),(R (R Z7758 u98 98) u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z4597⟩,⟨⟨Z1006,(R (R Z6298 u21 21) u85 85),Z1006,Z1006⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z7112 u110 110),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,(R u121 Z3144 121),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5190,Z191,Z191⟩,⟨Z1236,(R Z6717 u70 70),Z1236,Z1236⟩,⟨(R u44 Z2441 44),(R (R Z7447 u98 98) u110 110),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3373⟩,⟨⟨Z647,Z5601,Z647,Z647⟩,⟨Z1476,(R Z6870 u110 110),Z1476,Z1476⟩,⟨Z2695,(R (R (R Z7593 u21 21) u85 85) u98 98),Z2695,Z2695⟩,Z3747⟩,⟨⟨Z813,(R Z5991 u98 98),Z813,Z813⟩,⟨(R u91 Z1591 91),(R (R (R Z6995 u70 70) u98 98) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2935 121),(R Z7839 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z1032,Z6355,Z1032,Z1032⟩,⟨(R u104 Z2054 104),Z7293,(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R (R Z3209 u110 110) u118 118),(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4899 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R (R Z6434 u21 21) u85 85),Z1115,Z1115⟩,⟨(R u44 Z2226 44),(R Z7340 u118 118),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3266⟩,⟨⟨Z406,Z5406,Z406,Z406⟩,⟨Z1344,(R Z6769 u98 98),Z1344,Z1344⟩,⟨Z2557,(R (R (R Z7498 u21 21) u85 85) u118 118),Z2557,Z2557⟩,Z3475⟩,⟨⟨(R u74 Z709 74),(R Z5770 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1514,(R (R Z6929 u70 70) u118 118),Z1514,Z1514⟩,⟨Z2810,(R Z7647 u98 98),Z2810,Z2810⟩,Z3820⟩,⟨⟨Z906,(R Z6086 u70 70),Z906,Z906⟩,⟨Z1641,(R Z7036 u70 70),Z1641,Z1641⟩,(R u121 Z2978 121),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5029,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1184,(R Z6494 u98 98),Z1184,Z1184⟩,⟨Z2339,(R Z7389 u118 118),Z2339,Z2339⟩,Z3282⟩,⟨⟨(R u74 Z510 74),Z5461,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1383 91),Z6805,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u99 Z2626 99),(R Z7529 u98 98),(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3577⟩,⟨⟨Z758,Z5847,Z758,Z758⟩,⟨Z1538,(R (R Z6949 u70 70) u98 98),Z1538,Z1538⟩,⟨Z2859,(R Z7695 u98 98),Z2859,Z2859⟩,Z3875⟩,⟨⟨(R u91 Z971 91),Z6162,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1658,Z7091,Z1658,Z1658⟩,Z3096,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5136,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1212,Z6674,Z1212,Z1212⟩,⟨Z2408,(R (R Z7419 u21 21) u85 85),Z2408,Z2408⟩,Z3317⟩,⟨⟨(R u74 Z592 74),Z5498,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1422 91),(R Z6833 u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2665,(R (R (R Z7575 u21 21) u85 85) u118 118),Z2665,Z2665⟩,Z3641⟩,⟨⟨Z780,Z5958,Z780,Z780⟩,⟨(R u27 Z1559 27),(R (R Z6972 u70 70) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u104 Z2895 104),(R Z7762 u98 98),(R u104 Z2895 104),(R u104 Z2895 104)⟩,Z4715⟩,⟨⟨Z1016,(R Z6310 u98 98),Z1016,Z1016⟩,⟨(R u104 Z1863 104),(R Z7118 u98 98),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z3166,(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5320,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1249,(R (R Z6721 u70 70) u98 98),Z1249,Z1249⟩,⟨Z2451,(R Z7452 u98 98),Z2451,Z2451⟩,Z3380⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5656,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1496,Z6874,Z1496,Z1496⟩,⟨Z2699,(R (R (R Z7618 u21 21) u85 85) u110 110),Z2699,Z2699⟩,Z3754⟩,⟨⟨(R Z825 u72 72),Z6011,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),(R (R Z6999 u70 70) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2939 121),Z7844,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1036,Z6360,Z1036,Z1036⟩,⟨(R u121 Z2100 121),Z7303,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3233,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4903 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z6440 u21 21) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u44 Z2233 44),(R Z7350 u118 118),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3270⟩,⟨⟨(R u65 Z443 65),Z5412,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u74 Z1352 74),Z6777,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2563,(R Z7506 u110 110),Z2563,Z2563⟩,Z3491⟩,⟨⟨Z728,(R Z5776 u36 36),Z728,Z728⟩,⟨Z1518,(R (R (R Z6933 u21 21) u70 70) u85 85),Z1518,Z1518⟩,⟨Z2828,(R Z7673 u110 110),Z2828,Z2828⟩,Z3825⟩,⟨⟨Z930,Z6105,Z930,Z930⟩,⟨Z1646,Z7057,Z1646,Z1646⟩,Z2998,(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5043,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u85 85),(R (R Z6546 u98 98) u110 110),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2348,Z7397,Z2348,Z2348⟩,Z3288⟩,⟨⟨(R u91 Z544 91),(R Z5469 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),(R (R (R Z6812 u21 21) u85 85) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u99 Z2639 99),(R Z7555 u110 110),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3603⟩,⟨⟨Z763,Z5851,Z763,Z763⟩,⟨Z1543,(R (R Z6956 u70 70) u118 118),Z1543,Z1543⟩,⟨Z2864,(R (R Z7720 u110 110) u118 118),Z2864,Z2864⟩,Z3883⟩,⟨⟨(R u91 Z980 91),(R Z6256 u98 98),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z7097 u21 21) u85 85) u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z3102 u108 108),(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5155 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1224 u8 8),Z6698,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2427,(R Z7424 u98 98),Z2427,Z2427⟩,Z3331⟩,⟨⟨(R u74 Z603 74),Z5505,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1426 91),Z6837,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2674,(R (R (R Z7582 u21 21) u85 85) u110 110),Z2674,Z2674⟩,Z3666⟩,⟨⟨(R Z798 u8 8),(R (R Z5978 u21 21) u85 85),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1566 27),(R (R Z6979 u70 70) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u104 Z2905 104),(R (R Z7766 u98 98) u118 118),(R u104 Z2905 104),(R u104 Z2905 104)⟩,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z1022,(R Z6327 u110 110),Z1022,Z1022⟩,⟨(R u37 Z1885 37),(R Z7132 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3175,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5366,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1253 u72 72),(R (R Z6728 u70 70) u118 118),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2471,(R Z7478 u110 110),Z2471,Z2471⟩,Z3386⟩,⟨⟨Z674,Z5734,Z674,Z674⟩,⟨Z1502,Z6880,Z1502,Z1502⟩,⟨Z2755,(R (R (R Z7622 u21 21) u85 85) u110 110),Z2755,Z2755⟩,Z3780⟩,⟨⟨(R Z829 u72 72),Z6022,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1620,(R (R (R Z7024 u70 70) u110 110) u118 118),Z1620,Z1620⟩,⟨(R u121 Z2943 121),(R Z7852 u118 118),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z1040,(R Z6364 u98 98),Z1040,Z1040⟩,⟨(R u44 Z2119 44),(R Z7310 u98 98),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3245,(R (R Z4869 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4885 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R (R Z6402 u21 21) u85 85),Z1108,Z1108⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z7322 u21 21) u85 85) u98 98),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,Z3258⟩,⟨⟨(R Z323 u8 8),Z5397,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6738 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2529 121),Z7488,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3446⟩,⟨⟨Z685,Z5747,Z685,Z685⟩,⟨Z1507,(R (R (R Z6919 u21 21) u70 70) u85 85),Z1507,Z1507⟩,⟨(R Z2774 u38 38),(R (R (R Z7627 u21 21) u85 85) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3810⟩,⟨⟨(R u65 Z866 65),(R (R (R Z6052 u21 21) u70 70) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1628,(R Z7029 u70 70),Z1628,Z1628⟩,(R u57 Z2953 57),(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4948,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1157,(R Z6453 u98 98),Z1157,Z1157⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7359 u98 98) u118 118),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3275⟩,⟨⟨(R u74 Z499 74),Z5436,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1371 27),(R (R Z6793 u21 21) u85 85),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2590 u98 98) u118 118),(R Z7516 u110 110),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,Z3550⟩,⟨⟨Z750,Z5793,Z750,Z750⟩,⟨Z1528,(R Z6942 u70 70),Z1528,Z1528⟩,⟨Z2839,(R Z7679 u118 118),Z2839,Z2839⟩,Z3837⟩,⟨⟨Z935,(R Z6129 u98 98),Z935,Z935⟩,⟨Z1651,(R (R Z7069 u21 21) u85 85),Z1651,Z1651⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5090,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,(R Z6554 u98 98),Z1201,Z1201⟩,⟨(R Z2355 u38 38),Z7407,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3306⟩,⟨⟨(R u91 Z555 91),Z5489,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),(R (R Z6817 u21 21) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2651,(R Z7564 u118 118),Z2651,Z2651⟩,Z3619⟩,⟨⟨Z770,Z5859,Z770,Z770⟩,⟨Z1549,(R (R (R (R Z6961 u21 21) u70 70) u85 85) u98 98),Z1549,Z1549⟩,⟨Z2874,(R (R Z7755 u98 98) u110 110),Z2874,Z2874⟩,(R (R Z3979 u8 8) u72 72)⟩,⟨⟨Z1002,Z6293,Z1002,Z1002⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R Z7105 u21 21) u85 85),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,(R u57 Z3118 57),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5176,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1231,Z6710,Z1231,Z1231⟩,⟨(R u44 Z2436 44),(R Z7438 u110 110),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3353⟩,⟨⟨Z640,Z5587,Z640,Z640⟩,⟨Z1446,(R Z6846 u98 98),Z1446,Z1446⟩,⟨Z2692,(R (R Z7587 u21 21) u85 85),Z2692,Z2692⟩,Z3743⟩,⟨⟨Z807,Z5987,Z807,Z807⟩,⟨(R u91 Z1585 91),(R Z6988 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2932 121),(R Z7835 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z1029,(R (R Z6350 u21 21) u85 85),Z1029,Z1029⟩,⟨(R u104 (R u102 Z2048 102) 104),(R Z7162 u110 110),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,(R (R Z3205 u110 110) u118 118),(R (R Z4853 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4890 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1112,(R (R (R Z6426 u21 21) u85 85) u110 110),Z1112,Z1112⟩,⟨(R u99 Z2214 99),(R Z7333 u98 98),(R u99 Z2214 99),(R u99 Z2214 99)⟩,Z3263⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5403,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1307,(R (R Z6766 u21 21) u85 85),Z1307,Z1307⟩,⟨Z2551,(R (R (R Z7495 u21 21) u85 85) u110 110),Z2551,Z2551⟩,Z3471⟩,⟨⟨(R u74 Z698 74),Z5751,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1511,(R (R Z6926 u70 70) u110 110),Z1511,Z1511⟩,⟨(R Z2779 u38 38),(R (R Z7632 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3816⟩,⟨⟨Z896,(R (R Z6064 u70 70) u98 98),Z896,Z896⟩,⟨Z1634,(R Z7033 u70 70),Z1634,Z1634⟩,(R u121 Z2975 121),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5021,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,(R Z6484 u118 118),Z1181,Z1181⟩,⟨(R u37 Z2285 37),(R (R Z7385 u110 110) u118 118),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3279⟩,⟨⟨(R u74 Z507 74),Z5443,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1380 91),(R Z6800 u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2594,(R (R Z7525 u98 98) u110 110),Z2594,Z2594⟩,Z3572⟩,⟨⟨Z754,Z5820,Z754,Z754⟩,⟨Z1534,(R (R (R Z6946 u21 21) u70 70) u85 85),Z1534,Z1534⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z7685 u118 118),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,Z3861⟩,⟨⟨(R u91 Z964 91),(R Z6148 u110 110),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1655,(R Z7085 u98 98),Z1655,Z1655⟩,(R u44 Z3069 44),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5125,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,(R (R Z6662 u110 110) u118 118),Z1206,Z1206⟩,⟨Z2404,(R (R (R Z7413 u21 21) u85 85) u98 98),Z2404,Z2404⟩,Z3314⟩,⟨⟨(R u44 Z574 44),Z5494,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1400 27),Z6825,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2658,(R (R (R Z7572 u21 21) u85 85) u110 110),Z2658,Z2658⟩,Z3635⟩,⟨⟨Z774,Z5871,Z774,Z774⟩,⟨Z1553,(R (R (R (R Z6968 u21 21) u70 70) u85 85) u118 118),Z1553,Z1553⟩,⟨Z2892,(R Z7759 u98 98),Z2892,Z2892⟩,Z4659⟩,⟨⟨Z1008,(R (R Z6299 u21 21) u85 85),Z1008,Z1008⟩,⟨(R u104 (R u99 Z1850 99) 104),Z7113,(R u104 (R u99 Z1850 99) 104),(R u104 (R u99 Z1850 99) 104)⟩,(R (R Z3155 u109 109) u117 117),(R (R Z4821 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5191,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1238,(R (R (R Z6718 u21 21) u70 70) u85 85),Z1238,Z1238⟩,⟨(R u44 Z2442 44),(R Z7449 u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3375⟩,⟨⟨(R Z665 u69 69),Z5606,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1483,(R (R Z6871 u110 110) u118 118),Z1483,Z1483⟩,⟨Z2696,(R (R (R (R Z7594 u21 21) u85 85) u98 98) u118 118),Z2696,Z2696⟩,Z3749⟩,⟨⟨Z819,(R Z6005 u110 110),Z819,Z819⟩,⟨(R u91 Z1592 91),(R (R Z6996 u70 70) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2936 121),(R (R Z7840 u110 110) u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z1033,Z6357,Z1033,Z1033⟩,⟨(R u104 (R (R Z2062 u72 72) u103 103) 104),(R (R Z7294 u21 21) u85 85),(R u104 (R (R Z2062 u72 72) u103 103) 104),(R u104 (R (R Z2062 u72 72) u103 103) 104)⟩,(R (R Z3210 u110 110) u118 118),(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4900 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1132,(R (R Z6435 u21 21) u85 85),Z1132,Z1132⟩,⟨(R u44 Z2227 44),Z7341,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3267⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5407,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1345 74),(R Z6773 u110 110),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2558,(R (R Z7499 u21 21) u85 85),Z2558,Z2558⟩,Z3477⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z5771 u36 36),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1515,(R Z6930 u70 70),Z1515,Z1515⟩,⟨Z2811,(R Z7648 u98 98),Z2811,Z2811⟩,Z3822⟩,⟨⟨Z909,(R (R Z6090 u70 70) u118 118),Z909,Z909⟩,⟨Z1642,Z7054,Z1642,Z1642⟩,(R u121 Z2980 121),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5033,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z6526,Z1193,Z1193⟩,⟨Z2341,Z7390,Z2341,Z2341⟩,Z3283⟩,⟨⟨(R u74 Z511 74),Z5462,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1384 91),(R (R Z6806 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2627,(R Z7530 u98 98),Z2627,Z2627⟩,Z3589⟩,⟨⟨Z759,Z5848,Z759,Z759⟩,⟨Z1540,(R (R Z6953 u70 70) u110 110),Z1540,Z1540⟩,⟨Z2860,(R Z7696 u98 98),Z2860,Z2860⟩,Z3876⟩,⟨⟨(R u91 Z973 91),(R (R Z6241 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7092 u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z3099 u108 108),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5138 u36 36),Z141,Z141⟩,⟨Z1214,(R Z6680 u118 118),Z1214,Z1214⟩,⟨Z2414,(R (R (R Z7420 u21 21) u85 85) u118 118),Z2414,Z2414⟩,Z3321⟩,⟨⟨(R u74 Z593 74),Z5500,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1423 91),Z6834,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2670 u36 36),(R (R Z7576 u21 21) u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3661⟩,⟨⟨Z790,Z5965,Z790,Z790⟩,⟨(R u27 Z1560 27),(R (R Z6976 u70 70) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u104 Z2902 104),(R (R Z7763 u98 98) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z4723⟩,⟨⟨Z1018,(R Z6311 u98 98),Z1018,Z1018⟩,⟨(R u37 Z1879 37),(R Z7122 u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3172,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5321,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1250 u72 72),(R (R Z6725 u70 70) u110 110),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2454 44),(R Z7475 u110 110),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3382⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5661,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1499 u85 85),(R Z6875 u118 118),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2703 37),(R (R (R Z7619 u21 21) u85 85) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3756⟩,⟨⟨Z826,Z6014,Z826,Z826⟩,⟨Z1606,(R (R Z7000 u70 70) u98 98),Z1606,Z1606⟩,⟨(R u121 Z2940 121),(R Z7846 u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z1037,(R Z6361 u98 98),Z1037,Z1037⟩,⟨(R u121 Z2106 121),(R Z7304 u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3234,(R (R (R Z4864 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4910,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1147 u70 70) u118 118),(R (R Z6441 u21 21) u85 85),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u44 Z2235 44),Z7351,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3271⟩,⟨⟨(R u74 Z486 74),Z5415,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u74 Z1353 74),(R (R Z6780 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2565,Z7507,Z2565,Z2565⟩,Z3495⟩,⟨⟨Z733,(R Z5780 u36 36),Z733,Z733⟩,⟨Z1519,(R Z6934 u70 70),Z1519,Z1519⟩,⟨Z2829,(R Z7674 u110 110),Z2829,Z2829⟩,Z3830⟩,⟨⟨Z931,(R (R Z6117 u21 21) u85 85),Z931,Z931⟩,⟨Z1647,(R Z7058 u98 98),Z1647,Z1647⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5047,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u85 85),(R (R Z6547 u98 98) u110 110),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2350 u38 38),(R (R Z7398 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3291⟩,⟨⟨(R u91 Z546 91),Z5474,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1389 91),(R (R Z6813 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2642,(R Z7556 u110 110),Z2642,Z2642⟩,Z3613⟩,⟨⟨Z764,Z5853,Z764,Z764⟩,⟨Z1544,(R Z6957 u70 70),Z1544,Z1544⟩,⟨Z2866,(R Z7721 u110 110),Z2866,Z2866⟩,Z3886⟩,⟨⟨Z989,(R Z6281 u118 118),Z989,Z989⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z7101 u21 21) u85 85) u110 110),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R Z3103 u108 108),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5159,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1225 u8 8),(R Z6702 u118 118),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z7428 u110 110),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3339⟩,⟨⟨(R u74 Z605 74),Z5506,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1427 91),(R (R Z6842 u98 98) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2680,(R (R Z7583 u21 21) u85 85),Z2680,Z2680⟩,Z3668⟩,⟨⟨(R Z799 u8 8),(R (R Z5979 u21 21) u85 85),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1570 27),(R Z6980 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2907 u118 118),(R (R Z7767 u98 98) u118 118),(R Z2907 u118 118),(R Z2907 u118 118)⟩,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z1025,Z6333,Z1025,Z1025⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7133 u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z3178,(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5376 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6729 u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u104 Z2481 104),(R Z7483 u118 118),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3388⟩,⟨⟨Z675,Z5735,Z675,Z675⟩,⟨Z1503,(R Z6881 u118 118),Z1503,Z1503⟩,⟨Z2762,(R (R Z7623 u21 21) u85 85),Z2762,Z2762⟩,Z3784⟩,⟨⟨(R u1 Z833 1),(R Z6030 u70 70),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1621,(R (R Z7025 u70 70) u110 110),Z1621,Z1621⟩,(R u121 Z2944 121),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1041,(R Z6377 u110 110),Z1041,Z1041⟩,⟨Z2122,(R Z7314 u110 110),Z2122,Z2122⟩,Z3246,(R (R Z4872 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4886 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1109,(R (R Z6404 u21 21) u85 85),Z1109,Z1109⟩,⟨Z2170,(R (R (R Z7326 u21 21) u85 85) u110 110),Z2170,Z2170⟩,Z3259⟩,⟨⟨(R Z324 u8 8),Z5400,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6742 u110 110),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2541,(R (R Z7489 u21 21) u85 85),Z2541,Z2541⟩,Z3463⟩,⟨⟨Z686,Z5748,Z686,Z686⟩,⟨Z1508,(R Z6920 u70 70),Z1508,Z1508⟩,⟨(R Z2776 u38 38),(R (R Z7628 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3811⟩,⟨⟨(R Z878 u85 85),(R Z6056 u70 70),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1629,(R Z7030 u70 70),Z1629,Z1629⟩,(R u57 Z2955 57),(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4957,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,(R Z6455 u98 98),Z1158,Z1158⟩,⟨(R u37 Z2278 37),(R Z7360 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3276⟩,⟨⟨(R u74 Z502 74),Z5440,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u27 Z1377 27),Z6794,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2591 u98 98),Z7518,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3551⟩,⟨⟨Z751,Z5796,Z751,Z751⟩,⟨Z1529,(R (R Z6943 u70 70) u118 118),Z1529,Z1529⟩,⟨Z2841,Z7680,Z2841,Z2841⟩,Z3839⟩,⟨⟨(R u27 Z938 27),(R Z6130 u98 98),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1652,Z7070,Z1652,Z1652⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5091,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1202,(R Z6555 u98 98),Z1202,Z1202⟩,⟨Z2382,(R Z7408 u118 118),Z2382,Z2382⟩,Z3310⟩,⟨⟨(R u91 Z557 91),Z5490,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),(R Z6819 u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2652,(R Z7565 u118 118),Z2652,Z2652⟩,Z3620⟩,⟨⟨Z771,Z5863,Z771,Z771⟩,⟨Z1550,(R (R (R (R Z6965 u21 21) u70 70) u85 85) u110 110),Z1550,Z1550⟩,⟨(R Z2884 u40 40),(R (R (R Z7756 u98 98) u110 110) u118 118),(R Z2884 u40 40),(R Z2884 u40 40)⟩,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z1003,Z6295,Z1003,Z1003⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R Z7106 u21 21) u85 85),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,(R u121 Z3132 121),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5177,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1232,(R Z6715 u70 70),Z1232,Z1232⟩,⟨Z2438,(R Z7441 u118 118),Z2438,Z2438⟩,Z3359⟩,⟨⟨Z642,Z5591,Z642,Z642⟩,⟨Z1447,(R Z6847 u98 98),Z1447,Z1447⟩,⟨Z2693,(R (R (R (R Z7591 u21 21) u85 85) u98 98) u110 110),Z2693,Z2693⟩,Z3745⟩,⟨⟨Z809,(R Z5989 u98 98),Z809,Z809⟩,⟨(R u91 Z1586 91),(R (R Z6989 u70 70) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2933 121),(R (R Z7837 u110 110) u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z1030,(R (R Z6352 u21 21) u85 85),Z1030,Z1030⟩,⟨(R u104 (R u102 Z2049 102) 104),(R Z7167 u118 118),(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,(R Z3206 u118 118),(R (R Z4855 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4891 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1113,(R (R Z6430 u21 21) u85 85),Z1113,Z1113⟩,⟨(R Z2219 u108 108),(R Z7337 u110 110),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3264⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5404,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1329,Z6767,Z1329,Z1329⟩,⟨Z2553,(R (R Z7496 u21 21) u85 85),Z2553,Z2553⟩,Z3472⟩,⟨⟨Z700,Z5752,Z700,Z700⟩,⟨Z1512,(R Z6927 u70 70),Z1512,Z1512⟩,⟨Z2806,(R Z7640 u118 118),Z2806,Z2806⟩,Z3817⟩,⟨⟨Z898,(R (R Z6078 u70 70) u110 110),Z898,Z898⟩,⟨Z1635,(R (R Z7034 u70 70) u118 118),Z1635,Z1635⟩,(R u121 Z2976 121),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5022,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,Z6486,Z1182,Z1182⟩,⟨(R u37 Z2291 37),(R Z7386 u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3280⟩,⟨⟨(R u74 Z508 74),Z5452,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1381 91),Z6801,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2618 u35 35),(R Z7526 u98 98),(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3574⟩,⟨⟨Z755,Z5839,Z755,Z755⟩,⟨Z1535,(R Z6947 u70 70),Z1535,Z1535⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R Z7691 u98 98) u110 110),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,Z3866⟩,⟨⟨(R u91 Z967 91),Z6154,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1656,(R Z7089 u110 110),Z1656,Z1656⟩,Z3074,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z5127,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1208,(R Z6666 u110 110),Z1208,Z1208⟩,⟨Z2405,(R (R (R Z7417 u21 21) u85 85) u110 110),Z2405,Z2405⟩,Z3315⟩,⟨⟨(R u44 Z583 44),Z5496,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1402 27),Z6827,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2660,(R (R Z7573 u21 21) u85 85),Z2660,Z2660⟩,Z3637⟩,⟨⟨Z775,Z5872,Z775,Z775⟩,⟨(R u27 Z1554 27),(R (R (R Z6969 u21 21) u70 70) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u104 Z2893 104),(R (R Z7760 u98 98) u118 118),(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z4667⟩,⟨⟨Z1009,(R (R Z6300 u21 21) u85 85),Z1009,Z1009⟩,⟨(R u104 (R u99 Z1851 99) 104),Z7114,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,Z3158,(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5192,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1245,(R Z6719 u70 70),Z1245,Z1245⟩,⟨(R u44 Z2447 44),(R (R Z7450 u98 98) u118 118),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3376⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5635,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1494 u85 85),(R Z6872 u110 110),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2697,(R (R (R Z7595 u21 21) u85 85) u98 98),Z2697,Z2697⟩,Z3750⟩,⟨⟨Z822,(R Z6007 u110 110),Z822,Z822⟩,⟨(R u91 Z1596 91),(R (R Z6997 u70 70) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2937 121),(R (R Z7841 u110 110) u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z1034,Z6358,Z1034,Z1034⟩,⟨(R u57 Z2074 57),Z7296,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3211,(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4901 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R Z6436 u21 21) u85 85),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u44 Z2229 44),(R Z7343 u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3268⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5408,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1347 74),Z6774,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2559,(R (R Z7500 u21 21) u85 85),Z2559,Z2559⟩,Z3479⟩,⟨⟨Z724,(R Z5772 u36 36),Z724,Z724⟩,⟨Z1516,(R Z6931 u70 70),Z1516,Z1516⟩,⟨Z2823,(R (R Z7649 u98 98) u118 118),Z2823,Z2823⟩,Z3823⟩,⟨⟨Z911,(R Z6094 u70 70),Z911,Z911⟩,⟨Z1643,(R (R Z7055 u21 21) u85 85),Z1643,Z1643⟩,(R u121 Z2981 121),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5039,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1194,Z6528,Z1194,Z1194⟩,⟨Z2342,(R Z7392 u118 118),Z2342,Z2342⟩,Z3284⟩,⟨⟨(R u27 Z518 27),Z5463,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),(R (R Z6807 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u99 Z2630 99),(R Z7552 u110 110),(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3591⟩,⟨⟨Z760,Z5849,Z760,Z760⟩,⟨Z1541,(R Z6954 u70 70),Z1541,Z1541⟩,⟨Z2861,(R Z7718 u110 110),Z2861,Z2861⟩,Z3880⟩,⟨⟨(R u91 Z977 91),(R (R Z6242 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7095 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z3100,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5141,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1216,(R Z6690 u118 118),Z1216,Z1216⟩,⟨Z2415,(R (R Z7421 u21 21) u85 85),Z2415,Z2415⟩,Z3322⟩,⟨⟨Z596,Z5502,Z596,Z596⟩,⟨(R u91 Z1424 91),Z6835,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2671 u36 36),(R (R Z7577 u21 21) u85 85),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3663⟩,⟨⟨Z793,Z5967,Z793,Z793⟩,⟨(R u27 Z1564 27),(R Z6977 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2903,(R Z7764 u98 98),Z2903,Z2903⟩,Z4727⟩,⟨⟨Z1019,(R Z6325 u110 110),Z1019,Z1019⟩,⟨(R u37 Z1880 37),Z7123,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3173,(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5324,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1251 u72 72),(R Z6726 u70 70),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u104 Z2469 104),(R (R Z7476 u110 110) u118 118),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3384⟩,⟨⟨Z671,Z5690,Z671,Z671⟩,⟨Z1500,Z6876,Z1500,Z1500⟩,⟨(R u37 Z2712 37),(R (R (R (R Z7620 u21 21) u85 85) u110 110) u118 118),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3757⟩,⟨⟨(R Z827 u72 72),Z6016,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1609,(R (R Z7022 u70 70) u110 110),Z1609,Z1609⟩,⟨(R u121 Z2941 121),(R Z7850 u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1038,(R Z6362 u98 98),Z1038,Z1038⟩,⟨Z2117,(R (R Z7307 u21 21) u85 85),Z2117,Z2117⟩,Z3237,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4911 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R (R Z6442 u21 21) u85 85),Z1148,Z1148⟩,⟨(R u44 Z2236 44),(R (R Z7356 u98 98) u110 110),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3272⟩,⟨⟨(R u74 Z488 74),Z5417,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1355,Z6781,Z1355,Z1355⟩,⟨Z2571,(R Z7509 u118 118),Z2571,Z2571⟩,Z3508⟩,⟨⟨Z739,(R Z5784 u36 36),Z739,Z739⟩,⟨Z1520,(R Z6935 u70 70),Z1520,Z1520⟩,⟨Z2830,(R (R Z7675 u110 110) u118 118),Z2830,Z2830⟩,Z3832⟩,⟨⟨Z932,(R (R Z6118 u21 21) u85 85),Z932,Z932⟩,⟨Z1648,(R Z7062 u110 110),Z1648,Z1648⟩,(R u57 (R u27 Z3012 27) 57),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5058,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u85 85),(R (R Z6548 u98 98) u110 110),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2351 u38 38),Z7399,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3297⟩,⟨⟨(R u91 Z548 91),Z5475,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),(R (R Z6814 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2647,Z7557,Z2647,Z2647⟩,Z3614⟩,⟨⟨Z765,Z5854,Z765,Z765⟩,⟨Z1546,(R Z6958 u70 70),Z1546,Z1546⟩,⟨Z2868,Z7723,Z2868,Z2868⟩,Z3888⟩,⟨⟨Z992,(R Z6282 u118 118),Z992,Z992⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7102 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u57 Z3106 57),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5172,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1227 u8 8),(R Z6704 u118 118),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7430,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3341⟩,⟨⟨Z608,Z5507,Z608,Z608⟩,⟨(R u91 Z1428 91),(R Z6843 u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2681,(R (R Z7584 u21 21) u85 85),Z2681,Z2681⟩,Z3670⟩,⟨⟨(R Z801 u8 8),(R (R Z5980 u21 21) u85 85),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1572 27),(R Z6981 u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2929 57),(R Z7768 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z1026,Z6335,Z1026,Z1026⟩,⟨(R u37 Z1972 37),(R (R Z7134 u98 98) u118 118),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3180,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z300,(R Z5377 u36 36),Z300,Z300⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6730 u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2484 u108 108) u110 110),Z7484,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3390⟩,⟨⟨Z679,Z5736,Z679,Z679⟩,⟨Z1504,(R (R (R Z6888 u21 21) u70 70) u85 85),Z1504,Z1504⟩,⟨Z2764,(R (R (R Z7624 u21 21) u85 85) u118 118),Z2764,Z2764⟩,Z3789⟩,⟨⟨(R u1 Z840 1),(R Z6042 u70 70),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1622,(R (R Z7026 u70 70) u110 110),Z1622,Z1622⟩,(R u121 Z2945 121),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1095,(R Z6378 u110 110),Z1095,Z1095⟩,⟨(R u44 Z2128 44),Z7316,(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3247,(R (R Z4874 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4887 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1110,(R (R Z6406 u21 21) u85 85),Z1110,Z1110⟩,⟨(R u99 Z2207 99),(R (R Z7328 u21 21) u85 85),(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3260⟩,⟨⟨Z326,Z5401,Z326,Z326⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6744,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2547,(R (R Z7490 u21 21) u85 85),Z2547,Z2547⟩,Z3469⟩,⟨⟨Z687,Z5749,Z687,Z687⟩,⟨Z1509,(R Z6921 u70 70),Z1509,Z1509⟩,⟨(R Z2777 u38 38),(R (R Z7629 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3813⟩,⟨⟨Z883,(R Z6058 u70 70),Z883,Z883⟩,⟨Z1630,(R (R Z7031 u70 70) u118 118),Z1630,Z1630⟩,(R u121 Z2973 121),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4959,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R Z6456 u98 98),Z1167,Z1167⟩,⟨(R u37 Z2281 37),(R Z7361 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3277⟩,⟨⟨(R u74 Z504 74),Z5441,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1378 91),Z6795,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z7519 u118 118),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3563⟩,⟨⟨Z752,Z5799,Z752,Z752⟩,⟨Z1531,(R Z6944 u70 70),Z1531,Z1531⟩,⟨Z2850,(R Z7682 u118 118),Z2850,Z2850⟩,Z3854⟩,⟨⟨(R u27 Z941 27),(R Z6131 u98 98),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,(R Z7072 u98 98),Z1653,Z1653⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z5115,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1203,(R Z6566 u98 98),Z1203,Z1203⟩,⟨Z2398,(R (R Z7411 u21 21) u85 85),Z2398,Z2398⟩,Z3311⟩,⟨⟨Z565,Z5491,Z565,Z565⟩,⟨(R u27 Z1398 27),(R Z6823 u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2654,(R (R Z7567 u21 21) u85 85),Z2654,Z2654⟩,Z3632⟩,⟨⟨Z772,Z5869,Z772,Z772⟩,⟨Z1551,(R (R (R Z6966 u21 21) u70 70) u85 85),Z1551,Z1551⟩,⟨Z2890,(R (R Z7757 u98 98) u110 110),Z2890,Z2890⟩,(R Z4583 u36 36)⟩,⟨⟨Z1005,(R (R Z6297 u21 21) u85 85),Z1005,Z1005⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z7108 u98 98),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,(R u121 Z3138 121),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5181,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1234,(R Z6716 u70 70),Z1234,Z1234⟩,⟨Z2439,Z7442,Z2439,Z2439⟩,Z3372⟩,⟨⟨Z643,Z5596,Z643,Z643⟩,⟨(R Z1469 u21 21),(R Z6869 u110 110),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2694,(R (R (R Z7592 u21 21) u85 85) u98 98),Z2694,Z2694⟩,Z3746⟩,⟨⟨Z810,(R Z5990 u98 98),Z810,Z810⟩,⟨(R u91 Z1590 91),(R Z6990 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2934 121),(R Z7838 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z1031,Z6353,Z1031,Z1031⟩,⟨(R u104 (R u102 Z2051 102) 104),Z7169,(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,(R (R Z3208 u110 110) u118 118),(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4898 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R (R Z6433 u21 21) u85 85),Z1114,Z1114⟩,⟨(R u44 Z2224 44),Z7339,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3265⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5405,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1330 u10 10),Z6768,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2554,(R (R Z7497 u21 21) u85 85),Z2554,Z2554⟩,Z3473⟩,⟨⟨(R u74 Z703 74),(R Z5755 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1513,(R Z6928 u70 70),Z1513,Z1513⟩,⟨Z2807,(R (R Z7646 u98 98) u110 110),Z2807,Z2807⟩,Z3818⟩,⟨⟨Z904,(R Z6082 u70 70),Z904,Z904⟩,⟨Z1640,(R (R Z7035 u70 70) u118 118),Z1640,Z1640⟩,(R u121 Z2977 121),(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5026,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1183,Z6488,Z1183,Z1183⟩,⟨Z2336,Z7388,Z2336,Z2336⟩,Z3281⟩,⟨⟨(R u74 Z509 74),Z5458,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1382 91),(R Z6803 u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u99 Z2623 99),(R (R Z7528 u98 98) u118 118),(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3575⟩,⟨⟨Z757,Z5841,Z757,Z757⟩,⟨Z1537,(R Z6948 u70 70),Z1537,Z1537⟩,⟨(R Z2857 u103 103),(R Z7693 u98 98),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3868⟩,⟨⟨(R u91 Z970 91),Z6156,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1657,Z7090,Z1657,Z1657⟩,Z3093,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z5128 u36 36),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1210,(R Z6667 u110 110),Z1210,Z1210⟩,⟨Z2406,(R (R Z7418 u21 21) u85 85),Z2406,Z2406⟩,Z3316⟩,⟨⟨(R u44 Z585 44),Z5497,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1421 91),(R Z6829 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2662,(R (R Z7574 u21 21) u85 85),Z2662,Z2662⟩,Z3639⟩,⟨⟨Z777,(R Z5954 u70 70),Z777,Z777⟩,⟨(R u27 Z1558 27),(R (R (R Z6970 u21 21) u70 70) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2894,(R Z7761 u98 98),Z2894,Z2894⟩,Z4679⟩,⟨⟨Z1011,(R Z6309 u98 98),Z1011,Z1011⟩,⟨(R u99 Z1854 99),(R Z7115 u118 118),(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z3160,(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5271 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1248 u72 72),(R Z6720 u70 70),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2448 44),(R Z7451 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3378⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5636,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1495 u85 85),(R Z6873 u110 110),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2698,(R (R (R Z7596 u21 21) u85 85) u98 98),Z2698,Z2698⟩,Z3752⟩,⟨⟨(R Z824 u72 72),Z6009,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1597 91),(R (R (R Z6998 u70 70) u98 98) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2938 121),(R Z7842 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z1035,Z6359,Z1035,Z1035⟩,⟨(R u121 Z2093 121),(R Z7301 u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3219,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4902 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z6438 u21 21) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u44 Z2230 44),(R Z7347 u110 110),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3269⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5409,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1350 74),(R Z6776 u118 118),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2560,(R Z7502 u98 98),Z2560,Z2560⟩,Z3483⟩,⟨⟨Z726,(R Z5774 u36 36),Z726,Z726⟩,⟨Z1517,(R Z6932 u70 70),Z1517,Z1517⟩,⟨Z2827,(R Z7650 u98 98),Z2827,Z2827⟩,Z3824⟩,⟨⟨Z916,(R Z6098 u70 70),Z916,Z916⟩,⟨Z1644,Z7056,Z1644,Z1644⟩,(R u121 Z2982 121),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5042,Z88,Z88⟩,⟨(R Z1195 u85 85),(R (R Z6545 u98 98) u110 110),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2345,(R Z7395 u118 118),Z2345,Z2345⟩,Z3285⟩,⟨⟨(R u27 Z524 27),(R Z5468 u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1387 91),(R (R (R Z6808 u21 21) u85 85) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u99 Z2632 99),(R (R Z7554 u110 110) u118 118),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3596⟩,⟨⟨Z761,Z5850,Z761,Z761⟩,⟨Z1542,(R Z6955 u70 70),Z1542,Z1542⟩,⟨Z2863,(R Z7719 u110 110),Z2863,Z2863⟩,Z3881⟩,⟨⟨(R u91 Z979 91),(R Z6254 u98 98),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7096 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z3101 u108 108),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5146,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1219,Z6695,Z1219,Z1219⟩,⟨Z2418,(R (R Z7422 u21 21) u85 85),Z2418,Z2418⟩,Z3326⟩,⟨⟨(R u74 Z602 74),Z5503,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1425 91),(R Z6836 u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2673 u36 36),(R (R (R Z7578 u21 21) u85 85) u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3665⟩,⟨⟨Z796,(R (R Z5977 u21 21) u85 85),Z796,Z796⟩,⟨(R u27 Z1565 27),(R Z6978 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u104 Z2904 104),(R Z7765 u98 98),(R u104 Z2904 104),(R u104 Z2904 104)⟩,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z1021,(R Z6326 u110 110),Z1021,Z1021⟩,⟨(R u37 Z1882 37),Z7124,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z3174,(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5326,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1252 u72 72),(R Z6727 u70 70),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u104 Z2470 104),(R Z7477 u110 110),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3385⟩,⟨⟨Z673,Z5691,Z673,Z673⟩,⟨Z1501,Z6879,Z1501,Z1501⟩,⟨(R u37 Z2714 37),(R (R (R Z7621 u21 21) u85 85) u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3775⟩,⟨⟨(R Z828 u72 72),(R Z6018 u118 118),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1614,(R (R Z7023 u70 70) u110 110),Z1614,Z1614⟩,⟨(R u121 Z2942 121),Z7851,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z1039,(R Z6363 u98 98),Z1039,Z1039⟩,⟨(R u44 Z2118 44),Z7308,(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3240,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4946,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,(R (R Z6444 u21 21) u85 85),Z1154,Z1154⟩,⟨(R u44 Z2239 44),(R Z7357 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3273⟩,⟨⟨(R u74 Z496 74),Z5431,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1363 27),Z6789,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2582,Z7510,Z2582,Z2582⟩,Z3545⟩,⟨⟨Z744,(R Z5785 u36 36),Z744,Z744⟩,⟨Z1524,(R (R Z6936 u70 70) u98 98),Z1524,Z1524⟩,⟨Z2831,(R Z7676 u110 110),Z2831,Z2831⟩,Z3833⟩,⟨⟨Z933,(R (R Z6119 u21 21) u85 85),Z933,Z933⟩,⟨Z1649,Z7064,Z1649,Z1649⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4790 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5088,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1199,(R Z6550 u98 98),Z1199,Z1199⟩,⟨(R Z2353 u38 38),(R Z7401 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3302⟩,⟨⟨(R u91 Z550 91),Z5478,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),(R (R (R Z6815 u21 21) u85 85) u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2648,Z7562,Z2648,Z2648⟩,Z3615⟩,⟨⟨Z766,Z5857,Z766,Z766⟩,⟨Z1547,(R (R (R Z6959 u21 21) u70 70) u85 85),Z1547,Z1547⟩,⟨Z2870,(R Z7724 u118 118),Z2870,Z2870⟩,Z3890⟩,⟨⟨Z995,(R Z6283 u118 118),Z995,Z995⟩,⟨(R Z1737 u38 38),(R (R Z7103 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z3112 57),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5174,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1228,(R Z6706 u118 118),Z1228,Z1228⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7431 u118 118),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3351⟩,⟨⟨(R Z616 u108 108),Z5508,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1429 91),(R Z6844 u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2687,(R (R (R Z7585 u21 21) u85 85) u118 118),Z2687,Z2687⟩,Z3726⟩,⟨⟨(R Z802 u8 8),Z5984,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1580 91),(R (R Z6982 u70 70) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2930 121),(R Z7833 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z1027,(R Z6338 u118 118),Z1027,Z1027⟩,⟨(R u37 Z1973 37),(R Z7136 u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3188,(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5379 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6735 u21 21) u85 85),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2490 57),Z7485,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3441⟩,⟨⟨Z680,Z5737,Z680,Z680⟩,⟨Z1505,(R Z6917 u70 70),Z1505,Z1505⟩,⟨Z2766,(R (R Z7625 u21 21) u85 85),Z2766,Z2766⟩,Z3794⟩,⟨⟨(R Z852 u21 21),(R Z6046 u70 70),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1623,(R Z7027 u70 70),Z1623,Z1623⟩,(R u57 Z2950 57),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z1106,(R Z6379 u110 110),Z1106,Z1106⟩,⟨(R u44 Z2129 44),(R Z7317 u118 118),(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z3251,(R (R Z4881 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22903 ok22903)
