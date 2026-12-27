import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27466 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 107214866432028) (lf 1138823) (lf 1138823)) (node (lf 131404458762415) (lf 1135030259721961500) (lf 131404458762415) (lf 131404458762415)) (node (lf 118211594469526) (lf 8781289767206029213708) (lf 118211594469526) (lf 118211594469526)) (node (lf 141303956283625) (lf 129757942218856) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161240211) (lf 1080971124496269356) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 1026916379263352872) (lf 8120639541) (lf 8120639541)) (node (lf 1153045214564941984) (lf 9445723834631716569100) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1148555359906676926)) (node (node (lf 51129505521677) (lf 1008922877850550356) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341871) (lf 9298059827641410191404) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803303) (lf 90169885884436) (lf 136905372803303) (lf 136905372803303)) (lf 3309861)) (node (node (lf 29140078370853) (lf 116553870016540) (lf 29140078370853) (lf 29140078370853)) (node (lf 876623) (lf 9298239979323086733370) (lf 876623) (lf 876623)) (node (lf 7584211053) (lf 120957017227296) (lf 7584211053) (lf 7584211053)) (lf 3391845))) (node (node (node (lf 1171591) (lf 138547794247708) (lf 1171591) (lf 1171591)) (node (lf 4362477615) (lf 774706000279437342) (lf 4362477615) (lf 4362477615)) (node (lf 51133398294557) (lf 84671790792716) (lf 51133398294557) (lf 51133398294557)) (node (lf 17114816699) (lf 8560280145480326545468) (lf 17114816699) (lf 17114816699))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1237015) (lf 1237015)) (node (lf 1414197357364863002) (lf 1080973869248479272) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 7315693605) (lf 6493974567954688507918) (lf 7315693605) (lf 7315693605)) (lf 70926889525313)) (node (node (lf 86441664369572614550798358) (lf 1035951072684589152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788228421268288176160) (lf 9150611975841031946284) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906726115) (lf 8707854076080038838292) (lf 15906726115) (lf 15906726115)) (lf 3506485)) (node (node (lf 6912598055) (lf 1035922479140667420) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 9150666034429723279432) (lf 1925259) (lf 1925259)) (node (lf 141303419363561) (lf 127554355527716) (lf 141303419363561) (lf 141303419363561)) (lf 3359091))) (node (node (node (lf 221195) (lf 1144021518340046878) (lf 221195) (lf 221195)) (node (lf 131954281685166) (lf 7822257243650597011486) (lf 131954281685166) (lf 131954281685166)) (node (lf 1135030266232471756) (lf 90169349013516) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304224768237) (lf 140753058660456) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10268893333) (lf 954870335869190202) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 1080990361923141672) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108608643239) (lf 1163278) (lf 128108608643239) (lf 128108608643239)) (lf 141304224751841)) (node (node (lf 8191210140627843104918) (lf 1117019160754192486) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 9298167915131978907694) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104396091627) (lf 96767358402586) (lf 139104396091627) (lf 139104396091627)) (lf 3408193)) (node (node (lf 59926672416805) (lf 837768490630152220) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893165199) (lf 8855464093750886432854) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 8707854084876131860516) (lf 2007267) (lf 2007267)) (lf 3416479))) (node (node (node (lf 7600842271574514024582) (lf 136348770959400) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 466983) (lf 9372080983420424912926) (lf 466983) (lf 466983)) (node (lf 9371954918370892693662) (lf 8117360102938608271372) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345000124)) (node (node (lf 981886983751221386) (lf 1035935129564659776) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557138605) (lf 7084387488397454164012) (lf 106115557138605) (lf 106115557138605)) (node (lf 66527500755017) (lf 8191345238716696985614) (lf 66527500755017) (lf 66527500755017)) (lf 3383707)) (node (node (lf 6509830169) (lf 783713199668314140) (lf 6509830169) (lf 6509830169)) (node (lf 12027664488512367419398) (lf 8265105217603160948794) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 69826572574767) (lf 103364830920736) (lf 69826572574767) (lf 69826572574767)) (lf 3211601)) (node (node (lf 130303739076749) (lf 1117002666804314140) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 9298240003512342544486) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 129754989428796) (lf 7852433461) (lf 7852433461)) (lf 900827138058944536)))) (node (node (node (node (lf 1204363) (lf 116557561364508) (lf 1204363) (lf 1204363)) (node (lf 855780697969049742) (lf 1117018059967332380) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376104027) (lf 81373255860236) (lf 6376104027) (lf 6376104027)) (node (lf 140754200461496) (lf 120958090969136) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 46731190542357) (lf 1135014320024813612) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 1144009971319816232) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 9445777877827245113356) (lf 6913040483) (lf 6913040483)) (lf 70927023841377)) (node (node (lf 51131384569877) (lf 1117009268907638868) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953575583) (lf 9150539918246993887276) (lf 12953575583) (lf 12953575583)) (node (lf 132506789388489) (lf 96766955749396) (lf 132506789388489) (lf 132506789388489)) (lf 3457321)) (node (node (lf 88255274378863047984037892) (lf 131948911853596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679555) (lf 8412616123096857378880) (lf 1679555) (lf 1679555)) (node (lf 70926084202545) (lf 140748226822176) (lf 70926084202545) (lf 70926084202545)) (lf 3457383))) (node (node (node (lf 10134610055) (lf 878296495940796446) (lf 10134610055) (lf 10134610055)) (node (lf 62125695672361) (lf 1080950779504033822) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725718556701) (lf 6051252709085342334988) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 127556637229126) (lf 2072701) (lf 2072701))) (node (node (lf 10671562903) (lf 954870335466537012) (lf 10671562903) (lf 10671562903)) (node (lf 1126004373065261210) (lf 1035944469373550632) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134706081112293) (lf 8191075022739054264334) (lf 134706081112293) (lf 134706081112293)) (lf 70926620958785)) (node (node (lf 88521357582479) (lf 1117015865977405536) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691421857) (lf 9150666019036560490540) (lf 106115691421857) (lf 106115691421857)) (node (lf 1941613) (lf 87971265249306) (lf 1941613) (lf 1941613)) (lf 3424567)) (node (node (lf 15503581351) (lf 1144008871808172060) (lf 15503581351) (lf 15503581351)) (node (lf 15906480269) (lf 9298167936022699835476) (lf 15906480269) (lf 15906480269)) (node (lf 132507057856689) (lf 8117360116132747804708) (lf 132507057856689) (lf 132507057856689)) (lf 3252619))) (node (node (node (lf 1155085) (lf 107214061027368) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136868) (lf 9150422816960100646942) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 69825498701855) (lf 8117306059743079727116) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 9445777921807710224476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12416393365) (lf 1035935129162006586) (lf 12416393365) (lf 12416393365)) (node (lf 35738221912093) (lf 1117024657037197352) (lf 35738221912093) (lf 35738221912093)) (node (lf 1071984270166999238) (lf 129751902421006) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 141304224555201)) (node (node (lf 1318945) (lf 1117024658312331376) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 9372080992216517935150) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507057823917) (lf 108861986488346) (lf 132507057823917) (lf 132507057823917)) (lf 3547567)) (node (node (lf 33538124849165) (lf 954865381221548060) (lf 33538124849165) (lf 33538124849165)) (node (lf 7584096329) (lf 9372026976508780085344) (lf 7584096329) (lf 7584096329)) (node (lf 1859795) (lf 103365904662576) (lf 1859795) (lf 1859795)) (lf 3359103))) (node (node (node (lf 3288604687) (lf 783720902490964012) (lf 3288604687) (lf 3288604687)) (node (lf 1396149973103722518) (lf 954857684640038952) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 70925010329693) (lf 8117414146134136815628) (lf 70925010329693) (lf 70925010329693)) (lf 2089087)) (node (node (lf 33537319477275) (lf 1144021520621748288) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808194401697964) (lf 8264979109117012951084) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129454227529) (lf 5903651739295679725588) (lf 62129454227529) (lf 62129454227529)) (lf 3293453)) (node (node (lf 123705863954585) (lf 963857187447488540) (lf 123705863954585) (lf 123705863954585)) (node (lf 127007083520135) (lf 8486511182484352008250) (lf 127007083520135) (lf 127007083520135)) (node (lf 140203907735783) (lf 127554087092256) (lf 140203907735783) (lf 140203907735783)) (lf 3359063)) (node (node (lf 1062946280693858444) (lf 1026937269984591900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134155184283858) (lf 9372081028500401651824) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712114357) (lf 1818718) (lf 16712114357) (lf 16712114357)) (lf 1080971123154092056)))) (node (node (node (node (lf 1597587) (lf 123158389325852) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 1117019159478976540) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853203) (lf 8117234002149041668108) (lf 14832853203) (lf 14832853203)) (node (lf 8523849851) (lf 130853695766576) (lf 8523849851) (lf 8523849851))) (node (node (lf 83418980840616371454885892) (lf 954870335063883822) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622745) (lf 1026922976333217832) (lf 12416622745) (lf 12416622745)) (node (lf 15772475619) (lf 6936642382528994508814) (lf 15772475619) (lf 15772475619)) (lf 70927023808577)) (node (node (lf 1302559) (lf 1008923977362178134) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 8855401020266358947884) (lf 17114325179) (lf 17114325179)) (node (lf 1080992019110461640) (lf 8117459186528457113620) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408175)) (node (node (lf 125906229502117) (lf 783720896249823260) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695939) (lf 8855392028460266979400) (lf 1695939) (lf 1695939)) (node (lf 8657969261) (lf 9445723845626832846880) (lf 8657969261) (lf 8657969261)) (lf 3244397))) (node (node (node (lf 13490135175) (lf 900827138461597726) (lf 13490135175) (lf 13490135175)) (node (lf 7583703081) (lf 7895981169550786134046) (lf 7583703081) (lf 7583703081)) (node (lf 12839492372788973043740) (lf 7305631306099873546252) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492541) (lf 122060555403356) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429708439) (lf 1035935128759353396) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 1026943867054456872) (lf 35738222026797) (lf 35738222026797)) (node (lf 1062977070778040484) (lf 6493992582353198022670) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304359002337)) (node (node (lf 122608365609119) (lf 1144037463741677664) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197744801) (lf 9372080991117006307372) (lf 141300197744801) (lf 141300197744801)) (node (lf 68727060930605) (lf 8117288053041151606810) (lf 68727060930605) (lf 68727060930605)) (lf 3359035)) (node (node (lf 10920724719606218145828) (lf 963865983540641820) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 778319) (lf 9150621005030519259220) (lf 778319) (lf 778319)) (node (lf 1085498367919587504) (lf 108862657576996) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3449251))) (node (node (node (lf 13691363466) (lf 109964249595944) (lf 13691363466) (lf 13691363466)) (node (lf 103915996881045) (lf 8855392005370522796062) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025162911) (lf 103363488743436) (lf 123710025162911) (lf 123710025162911)) (lf 141304224719037)) (node (node (lf 32437673631771) (lf 1135009370007896122) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810909) (lf 1144052852273938472) (lf 68723570810909) (lf 68723570810909)) (node (lf 1908841) (lf 8707655914397899292686) (lf 1908841) (lf 1908841)) (lf 141303419248833)) (node (node (lf 35736342749209) (lf 1144046259834699888) (lf 35736342749209) (lf 35736342749209)) (node (lf 1728707) (lf 9150485882748046737466) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167084) (lf 8191345245313766752282) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260741)) (node (node (lf 103915728511141) (lf 1116994970222805020) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513271053890732104) (lf 8855473108646722584676) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 8121131109) (lf 127555160834096) (lf 8121131109) (lf 8121131109)) (lf 3473791))) (node (node (node (lf 270349) (lf 878304193461829676) (lf 270349) (lf 270349)) (node (lf 1564839) (lf 1035922479140667432) (lf 1564839) (lf 1564839)) (node (lf 6510321697) (lf 120955675049996) (lf 6510321697) (lf 6510321697)) (lf 14093889002893577273406)) (node (node (lf 51129237069845) (lf 1026930679290298440) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592315) (lf 9297996777246626889772) (lf 4362592315) (lf 4362592315)) (node (lf 57731139051561) (lf 8117261028144852451348) (lf 57731139051561) (lf 57731139051561)) (lf 3375385)) (node (node (lf 123158188531870) (lf 1080950779503951900) (lf 123158188531870) (lf 123158188531870)) (node (lf 1646665) (lf 9371954898024021098554) (lf 1646665) (lf 1646665)) (node (lf 9372026984762366017742) (lf 96767761055776) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3195229)) (node (node (lf 1433647) (lf 1144030862041055260) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 6051171644292049518604) (lf 134155184283796) (lf 134155184283796)) (node (lf 16443547861) (lf 2097280) (lf 16443547861) (lf 16443547861)) (lf 107212987154460)))) (node (node (node (node (lf 106501) (lf 131950724382748) (lf 106501) (lf 106501)) (node (lf 62125695688749) (lf 1144046255204073500) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967070875) (lf 5903651734897633214476) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 8781713125362212110384) (lf 16980599019) (lf 16980599019))) (node (node (lf 98966248267922) (lf 1035935128356700206) (lf 98966248267922) (lf 98966248267922)) (node (lf 16711622809) (lf 1135009369000722472) (lf 16711622809) (lf 16711622809)) (node (lf 7315726437) (lf 84671925010446) (lf 7315726437) (lf 7315726437)) (lf 70926889590897)) (node (node (lf 52229017165839) (lf 1117010368419266646) (lf 52229017165839) (lf 52229017165839)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 130851816718356) (lf 1925227) (lf 1925227)) (lf 3375413)) (node (node (lf 125356406571173) (lf 900814488306286620) (lf 125356406571173) (lf 125356406571173)) (node (lf 1794243) (lf 8855464086054305038408) (lf 1794243) (lf 1794243)) (node (lf 111225898279995991999184944) (lf 103365099356196) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3309935))) (node (node (node (lf 13423018118) (lf 1035935127282958366) (lf 13423018118) (lf 13423018118)) (node (lf 132504104607919) (lf 9150359766565317345310) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008927827197329612) (lf 8560009903114404757516) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 114852675792889672658419772) (lf 127558247841886) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330428900450345598996) (lf 1144021519816441908) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064504349) (lf 1080989262411497512) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 8560027918612425900046) (lf 1892455) (lf 1892455)) (lf 141304358904033)) (node (node (lf 122606218043535) (lf 1135032463510175844) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728417) (lf 8412616113201252728878) (lf 141300197728417) (lf 141300197728417)) (node (lf 13429788193594314407980) (lf 7305649328194964455450) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506491)) (node (node (lf 10920940896786848227366) (lf 1080959575597105180) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5302181903) (lf 9298276022413756923988) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 122056797306916) (lf 1007733) (lf 1007733)) (lf 3187075))) (node (node (node (lf 783713206178758790) (lf 126453166161960) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098981675520925860) (lf 8855464062964560855070) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9371954918371161194702) (lf 129751768203276) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664527037)) (node (node (lf 120409073901723) (lf 954870336271843392) (lf 120409073901723) (lf 120409073901723)) (node (lf 139101174472891) (lf 9150368781461153497132) (lf 139101174472891) (lf 139101174472891)) (node (lf 57731273498665) (lf 122055320911886) (lf 57731273498665) (lf 57731273498665)) (lf 9482770504547611443392)) (node (node (lf 35736342732825) (lf 1144052853146370172) (lf 35736342732825) (lf 35736342732825)) (node (lf 178127595175940) (lf 8855392020763685584954) (lf 178127595175940) (lf 178127595175940)) (node (lf 9298240007367613317292) (lf 6936714450018637217824) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162443)) (node (node (lf 130304812916909) (lf 1008916274136809500) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916691) (lf 9150666049822886068324) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 1540156) (lf 8389566549) (lf 8389566549)) (lf 878296495538143256))) (node (node (node (lf 1812111379) (lf 1008913530458210348) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1144008871808172072) (lf 1515577) (lf 1515577)) (node (lf 123710025212065) (lf 8191345237617185357836) (lf 123710025212065) (lf 123710025212065)) (lf 140203773386943)) (node (node (lf 18143888187405) (lf 1135017070347386952) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341807) (lf 8265042159511796252716) (lf 4228341807) (lf 4228341807)) (node (lf 66527500509225) (lf 87970862596116) (lf 66527500509225) (lf 66527500509225)) (lf 3162395)) (node (node (lf 15235063971) (lf 94560953106460) (lf 15235063971) (lf 15235063971)) (node (lf 860233) (lf 9371972912422530613306) (lf 860233) (lf 860233)) (node (lf 9372026984762097385646) (lf 8707655924293503942688) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3440993)) (node (node (lf 91277957943850287122137102) (lf 1144031961552699420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1540282755446259734) (lf 78074720927756) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 1693423836756607080) (lf 130856648556636) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 107213926793244))))) (node (node (node (node (node (lf 1204359) (lf 107215269134364) (lf 1204359) (lf 1204359)) (node (lf 131403519221903) (lf 1144037459110920220) (lf 131403519221903) (lf 131403519221903)) (node (lf 122060220711062) (lf 5682263784414951669772) (lf 122060220711062) (lf 122060220711062)) (node (lf 141303956185273) (lf 140753058660456) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 945840594210685075) (lf 1116987274916986924) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4362543145) (lf 1080959575597105192) (lf 4362543145) (lf 4362543145)) (node (lf 140752589668512) (lf 9445732841830971326476) (lf 140752589668512) (lf 140752589668512)) (lf 2105473)) (node (node (lf 51131384602653) (lf 1026937276360065108) (lf 51131384602653) (lf 51131384602653)) (node (lf 8523341855) (lf 9371846803936382615596) (lf 8523341855) (lf 8523341855)) (node (lf 132506789404873) (lf 8117306064141126238228) (lf 132506789404873) (lf 132506789404873)) (lf 3375401)) (node (node (lf 55528357437477) (lf 123151745089564) (lf 55528357437477) (lf 55528357437477)) (node (lf 876635) (lf 9298276008120105762874) (lf 876635) (lf 876635)) (node (lf 62129856946225) (lf 122056528871456) (lf 62129856946225) (lf 62129856946225)) (lf 3457381))) (node (node (node (lf 1237127) (lf 138551552344092) (lf 1237127) (lf 1237127)) (node (lf 7583703087) (lf 783713199668396062) (lf 7583703087) (lf 7583703087)) (node (lf 68725987057749) (lf 8117261023746805940236) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 8781641074365243818044) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080579607) (lf 1144021519413788718) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393243) (lf 1117002666804314152) (lf 138001394393243) (lf 138001394393243)) (node (lf 107598678076773038304280612) (lf 6936696425724523053070) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926889394241)) (node (node (lf 86441664369572614550765582) (lf 1080987065200279648) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788228421268019740704) (lf 9371972904725949218860) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846266603) (lf 8781641052375011262484) (lf 16846266603) (lf 16846266603)) (lf 3522869)) (node (node (lf 11745419427) (lf 1080958476085461020) (lf 11745419427) (lf 11745419427)) (node (lf 8634058124478226382986) (lf 9298239987019668127816) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507192074417) (lf 129753378816036) (lf 132507192074417) (lf 132507192074417)) (lf 3391859))) (node (node (node (lf 1155211) (lf 94567328481320) (lf 1155211) (lf 1155211)) (node (lf 131954281685164) (lf 7896044219945569435678) (lf 131954281685164) (lf 131954281685164)) (node (lf 1826911) (lf 6936714439023520940044) (lf 1826911) (lf 1826911)) (node (lf 141304224768221) (lf 130857722298476) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10805780631) (lf 1008908580441292858) (lf 10805780631) (lf 10805780631)) (node (lf 35738221977645) (lf 1117019159478976552) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407277777063) (lf 120955809267726) (lf 131407277777063) (lf 131407277777063)) (lf 141304224751809)) (node (node (lf 8191210140627843104910) (lf 1117019164512288870) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7121298999747529801888) (lf 9150611976940543574062) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104127639725) (lf 8117360110635189665818) (lf 139104127639725) (lf 139104127639725)) (lf 3440961)) (node (node (lf 33538393350157) (lf 864790088797028380) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040845519) (lf 8855464099248444571744) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 8781641061171104284708) (lf 2007251) (lf 2007251)) (lf 3441021))) (node (node (node (lf 2214715405) (lf 136352529055784) (lf 2214715405) (lf 2214715405)) (node (lf 516135) (lf 783720896249823272) (lf 516135) (lf 516135)) (node (lf 9371950412022486253726) (lf 8560081960708442816524) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513899808129212)) (node (node (lf 8043618172539877081226) (lf 1080971125838446656) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472885) (lf 7379535393577343860780) (lf 139101174472885) (lf 139101174472885)) (node (lf 66527500754985) (lf 8560280120191559106574) (lf 66527500754985) (lf 66527500754985)) (lf 3178765)) (node (node (lf 53330676293657) (lf 837756396002066460) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736546106405347334) (lf 8855401027962940342330) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826438291503) (lf 1310752) (lf 69826438291503) (lf 69826438291503)) (lf 3244369)) (node (node (lf 130304812884109) (lf 1135017065582231580) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241820693) (lf 9298276032309361573990) (lf 6241820693) (lf 6241820693)) (node (lf 16980582645) (lf 140750105870396) (lf 16980582645) (lf 16980582645)) (lf 954870333587488792)))) (node (node (node (node (lf 1335435) (lf 116561319460892) (lf 1335435) (lf 1335435)) (node (lf 1071961176731410598) (lf 1135032458745249820) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869851) (lf 6493920523659648335884) (lf 6241869851) (lf 6241869851)) (node (lf 136905574121656) (lf 122057602613296) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 46732801155093) (lf 1144021519279570988) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639529) (lf 900822184887795752) (lf 8120639529) (lf 8120639529)) (node (lf 15504023779) (lf 9445795892225754628108) (lf 15504023779) (lf 15504023779)) (lf 70927023841345)) (node (node (lf 51131384569869) (lf 1135023663659057236) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114341567) (lf 9298113870836938735660) (lf 17114341567) (lf 17114341567)) (node (lf 136904835899593) (lf 8117360107336654782484) (lf 136904835899593) (lf 136904835899593)) (lf 3506473)) (node (node (lf 88255274414894044026257412) (lf 136347495235612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1794253) (lf 9371954901322555981888) (lf 1794253) (lf 1794253)) (node (lf 7584210993) (lf 8191345248612301635616) (lf 7584210993) (lf 7584210993)) (lf 3539303))) (node (node (node (lf 11208351879) (lf 878297595452440606) (lf 11208351879) (lf 11208351879)) (node (lf 7583703085) (lf 1116979577059868702) (lf 7583703085) (lf 7583703085)) (node (lf 12839492374438441861204) (lf 87970325725196) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889607277) (lf 130855172161606) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 14429659287) (lf 963877534721294388) (lf 14429659287) (lf 14429659287)) (node (lf 137451705688218) (lf 1080980466318344232) (lf 137451705688218) (lf 137451705688218)) (node (lf 130307766132901) (lf 8560009904213916385294) (lf 130307766132901) (lf 130307766132901)) (lf 70926084087873)) (node (node (lf 122606352326807) (lf 1135030260728823904) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197744829) (lf 9372026947921477763116) (lf 141300197744829) (lf 141300197744829)) (node (lf 68727060930667) (lf 6493974574551758274586) (lf 68727060930667) (lf 68727060930667)) (lf 3473719)) (node (node (lf 15503515783) (lf 837765192095219740) (lf 15503515783) (lf 15503515783)) (node (lf 129757137707148) (lf 8855464092651374805076) (lf 129757137707148) (lf 129757137707148)) (node (lf 141303419347121) (lf 8707655926492527198244) (lf 141303419347121) (lf 141303419347121)) (lf 3375481))) (node (node (node (lf 3020136461) (lf 107214463729704) (lf 3020136461) (lf 3020136461)) (node (lf 11363716799950966136852) (lf 9297996769550045495326) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 69825364418591) (lf 8707601870102859120652) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 8781713149551467921500) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12416458905) (lf 1080971125435793466) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311901) (lf 1135039055815114792) (lf 68723839311901) (lf 68723839311901)) (node (lf 1071984270166999206) (lf 8117360104038119899150) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 141303956250849)) (node (node (lf 18144022470681) (lf 1117024662070427760) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933327044768) (lf 7084387492795500675124) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091565) (lf 120956614574106) (lf 139104396091565) (lf 139104396091565)) (lf 3178821)) (node (node (lf 59927477723173) (lf 1008908577555300380) (lf 59927477723173) (lf 59927477723173)) (node (lf 794697) (lf 9298276029010826690656) (lf 794697) (lf 794697)) (node (lf 137455329886418) (lf 1441840) (lf 137455329886418) (lf 137455329886418)) (lf 3383707))) (node (node (node (lf 270351) (lf 878297596391964716) (lf 270351) (lf 270351)) (node (lf 1564857) (lf 963864884028997672) (lf 1564857) (lf 1564857)) (node (lf 8657838175) (lf 8560136003903971360780) (lf 8657838175) (lf 8657838175)) (lf 70927023726687)) (node (node (lf 51129505521691) (lf 954873085252239432) (lf 51129505521691) (lf 51129505521691)) (node (lf 1135011022429913260) (lf 8412553061706957799468) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 62129454227497) (lf 6493947549655459119124) (lf 62129454227497) (lf 62129454227497)) (lf 3326221)) (node (node (lf 123708011454623) (lf 1008893184392282140) (lf 123708011454623) (lf 123708011454623)) (node (lf 127008023044231) (lf 8855446063959214129210) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507192058031) (lf 129753110380576) (lf 132507192058031) (lf 132507192058031)) (lf 3424599)) (node (node (lf 1062952877965025420) (lf 1080980466318344220) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 120960574963860) (lf 9372081032898448162936) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980549861) (lf 1900648) (lf 16980549861) (lf 16980549861)) (lf 1116999920173121560)))) (node (node (node (node (lf 1597603) (lf 125357412614172) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 1135033558256893980) (lf 1450033) (lf 1450033)) (node (lf 16846135515) (lf 8707529812508821061644) (lf 16846135515) (lf 16846135515)) (node (lf 8389615675) (lf 8191345257408394657840) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371656237060) (lf 963877534318641198) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16711622837) (lf 1035930175722176552) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 8117234003248553295886) (lf 15504007331) (lf 15504007331)) (lf 70927023743073)) (node (node (lf 18144022454287) (lf 1026938375871692886) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819226783) (lf 9150548925446248644652) (lf 12819226783) (lf 12819226783)) (node (lf 1117020816129425608) (lf 120956211920916) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440943)) (node (node (lf 98967590576290) (lf 810742494416699420) (lf 98967590576290) (lf 98967590576290)) (node (lf 1794255) (lf 9298113886230101524552) (lf 1794255) (lf 1794255)) (node (lf 7584194609) (lf 9445732852826087604256) (lf 7584194609) (lf 7584194609)) (lf 3309933))) (node (node (node (lf 1245318) (lf 954870333990141982) (lf 1245318) (lf 1245318)) (node (lf 7583834161) (lf 8264916051025648255006) (lf 7583834161) (lf 7583834161)) (node (lf 139103322218715) (lf 87970325725196) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889361469) (lf 127558113624156) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7895918115861830975622) (lf 1080971125033140276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026781) (lf 1080987063388209192) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099005867797004452) (lf 6936714440123032567822) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304359002305)) (node (node (lf 87421577519247) (lf 1035953271707844708) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557171377) (lf 8264979110216524578862) (lf 106115557171377) (lf 106115557171377)) (node (lf 68726792429613) (lf 8560009910810986151962) (lf 68726792429613) (lf 68726792429613)) (lf 3391803)) (node (node (lf 89464347826477860678582308) (lf 1008901980485435420) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 909391) (lf 9150666041026793046100) (lf 909391) (lf 909391)) (node (lf 1153054011731837104) (lf 8117459195324550135844) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3473785))) (node (node (node (lf 112161729912970) (lf 116561319460904) (lf 112161729912970) (lf 112161729912970)) (node (lf 134702859460757) (lf 9150539910550412492830) (lf 134702859460757) (lf 134702859460757)) (node (lf 140202833862815) (lf 1146892) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653533)) (node (node (lf 85232590831888008332066826) (lf 1135014320964337722) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570745373) (lf 6862972516317008347180) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129454243941) (lf 8117414147233648443406) (lf 62129454243941) (lf 62129454243941)) (lf 9482770506747171700960)) (node (node (lf 4362346527) (lf 1135043458626453624) (lf 4362346527) (lf 4362346527)) (node (lf 1859779) (lf 8265096210403906191418) (lf 1859779) (lf 1859779)) (node (lf 8855504637150434525356) (lf 8560280126788628873242) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3293509)) (node (node (lf 97318390243469) (lf 1135009369000722460) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 9150621013826612281444) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 129754184122416) (lf 8121131093) (lf 8121131093)) (lf 3539327))) (node (node (node (lf 401421) (lf 878307491996762156) (lf 401421) (lf 401421)) (node (lf 1564823) (lf 1080958476085461032) (lf 1564823) (lf 1564823)) (node (lf 70925010313249) (lf 127552744914956) (lf 70925010313249) (lf 70925010313249)) (lf 14093889002892771967038)) (node (node (lf 33537051025421) (lf 1035937878545055816) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592303) (lf 9371783753541599313964) (lf 4362592303) (lf 4362592303)) (node (lf 66528037642313) (lf 6051252713483388846100) (lf 66528037642313) (lf 66528037642313)) (lf 3408153)) (node (node (lf 123158188531864) (lf 1116979577059786780) (lf 123158188531864) (lf 123158188531864)) (node (lf 598087) (lf 8486529196882861523002) (lf 598087) (lf 598087)) (node (lf 9372026984762366017710) (lf 8117360113933724549152) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3277149)) (node (node (lf 26941189316623) (lf 1008923970718318620) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 78074720927756) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 122060555403356) (lf 16443547829) (lf 16443547829)) (lf 9328459804)))) (node (node (node (node (lf 172037) (lf 131954482479132) (lf 172037) (lf 172037)) (node (lf 35737416622121) (lf 1135043453861691420) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569883) (lf 84671790792716) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 108864268189756) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558434312338) (lf 1080959577409585198) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638710399003) (lf 1144016568389681192) (lf 34638710399003) (lf 34638710399003)) (node (lf 59930430971941) (lf 8117261024846317568014) (lf 59930430971941) (lf 59930430971941)) (lf 70926889590881)) (node (node (lf 52228882915351) (lf 1135024766928781398) (lf 52228882915351) (lf 52228882915351)) (node (lf 70922862567473) (lf 9298167914032467279916) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449976939) (lf 140747421515796) (lf 7449976939) (lf 7449976939)) (lf 3391797)) (node (node (lf 1368103) (lf 954857684640038940) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 9150611991234194735176) (lf 1925315) (lf 1925315)) (node (lf 132507192107241) (lf 1343524) (lf 132507192107241) (lf 132507192107241)) (lf 3457393))) (node (node (node (lf 1638552) (lf 1080971123556745246) (lf 1638552) (lf 1638552)) (node (lf 132504104607917) (lf 9297933719155262193694) (lf 132504104607917) (lf 132504104607917)) (node (lf 1135030266232520916) (lf 8707583855704349605900) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658288700) (lf 130856782774366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1261038683667218452) (lf 878307492936286266) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570860085) (lf 1117018059967332392) (lf 68723570860085) (lf 68723570860085)) (node (lf 61029942616135) (lf 8707601871202370748430) (lf 61029942616135) (lf 61029942616135)) (lf 141304358904001)) (node (node (lf 122608365592719) (lf 1144039662764933220) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115288670369) (lf 8265096203806836424750) (lf 106115288670369) (lf 106115288670369)) (node (lf 13429788191944845590572) (lf 8117306067439661121562) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522875)) (node (node (lf 10920940896786848227364) (lf 1116988373152940060) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7449862223) (lf 9372062998708729348180) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 129753378816036) (lf 1007715) (lf 1007715)) (lf 3219847))) (node (node (node (lf 927828394254614662) (lf 126456924258344) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675520925844) (lf 9298194927933650157598) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8265145767599913156766) (lf 130851279847436) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104664395965)) (node (node (lf 837756402512576650) (lf 963877535526600768) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399665325) (lf 9297942734051098345516) (lf 103916399665325) (lf 103916399665325)) (node (lf 66528037642343) (lf 127552879132686) (lf 66528037642343) (lf 66528037642343)) (lf 9482761497348356702400)) (node (node (lf 4362346525) (lf 1144052856904466556) (lf 4362346525) (lf 4362346525)) (node (lf 178127595274244) (lf 9150539925943575281722) (lf 178127595274244) (lf 178127595274244)) (node (lf 1957999) (lf 90170691190816) (lf 1957999) (lf 1957999)) (lf 3195211)) (node (node (lf 130304007577741) (lf 1026930672914726940) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 9298276031209849946212) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 120958896275516) (lf 8389566517) (lf 8389566517)) (lf 878300893584719896))) (node (node (node (lf 10134659219) (lf 1026927928967725100) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 837765192095219752) (lf 4362543157) (lf 4362543157)) (node (lf 141302345490593) (lf 8560280119092047478796) (lf 141302345490593) (lf 141302345490593)) (lf 1153061709118554302)) (node (node (lf 33537319477269) (lf 1144024269602144328) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228341791) (lf 8412616112101741101100) (lf 4228341791) (lf 4228341791)) (node (lf 132506789404901) (lf 8117288049742616723476) (lf 132506789404901) (lf 132506789404901)) (lf 3490077)) (node (node (lf 15235080355) (lf 95660598951964) (lf 15235080355) (lf 15235080355)) (node (lf 15638012103) (lf 9150620990736868098106) (lf 15638012103) (lf 15638012103)) (node (lf 9372022478413690945710) (lf 8117414157129253093408) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3490145)) (node (node (lf 97318524477583) (lf 1026943867054456860) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631495) (lf 8117206980551277395980) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710125199416) (lf 140752253354076) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 107214061027356))))) (node (node (node (node (node (lf 1335431) (lf 109960491499548) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 1035953265466703900) (lf 131403384938639) (lf 131403384938639)) (node (lf 999917328870719638) (lf 5903624713299868942348) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200461544) (lf 130857722298476) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1220629) (lf 1116999921515298860) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 1116988373152940072) (lf 4362543129) (lf 4362543129)) (node (lf 140752589652128) (lf 8707908114877520871436) (lf 140752589652128) (lf 140752589652128)) (lf 70927023841401)) (node (node (lf 33537050976269) (lf 1035944475614822484) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575611) (lf 7896161321232462676012) (lf 12953575611) (lf 12953575611)) (node (lf 136904835915977) (lf 8191093040436098662420) (lf 136904835915977) (lf 136904835915977)) (lf 3408169)) (node (node (lf 55528894308389) (lf 125351036780572) (lf 55528894308389) (lf 55528894308389)) (node (lf 1486246157188972554) (lf 9372062984415078187066) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 7584211049) (lf 127554087092256) (lf 7584211049) (lf 7584211049)) (lf 3359079))) (node (node (node (lf 1368199) (lf 139651063988252) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 837756396002148382) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332555767837) (lf 8191048000041778364428) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 120959567364166) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 878307492533633076) (lf 5838675991) (lf 5838675991)) (node (lf 104466222637210) (lf 1008922871206674472) (lf 104466222637210) (lf 104466222637210)) (node (lf 130307766132963) (lf 87970459942926) (lf 130307766132963) (lf 130307766132963)) (lf 70926621089889)) (node (node (lf 88521357615247) (lf 1080987068958376032) (lf 88521357615247) (lf 88521357615247)) (node (lf 96718788228420168508112928) (lf 9150620983040286703660) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16040943843) (lf 9445723839029763080212) (lf 16040943843) (lf 16040943843)) (lf 3359031)) (node (node (lf 15503515811) (lf 1116987273641295900) (lf 15503515811) (lf 15503515811)) (node (lf 15906611405) (lf 8412724220483030745172) (lf 15906611405) (lf 15906611405)) (node (lf 141303419363505) (lf 140748495257636) (lf 141303419363505) (lf 141303419363505)) (lf 3424627))) (node (node (node (lf 1171595) (lf 107213926793256) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 8264979101420431556638) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 7305649320498383061004) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768189) (lf 140753327095916) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10805780629) (lf 1008913531397734458) (lf 10805780629) (lf 10805780629)) (node (lf 35738221977629) (lf 1135033558256893992) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108608413863) (lf 122055320911886) (lf 128108608413863) (lf 128108608413863)) (lf 141304224686305)) (node (node (lf 8191210140627843072142) (lf 1135033563021803622) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445602264933595545776) (lf 9372026949020989390894) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104396091621) (lf 8117414153830718210074) (lf 139104396091621) (lf 139104396091621)) (lf 3506497)) (node (node (lf 59927477755949) (lf 864793387331960860) (lf 59927477755949) (lf 59927477755949)) (node (lf 14966972559) (lf 9298185957018279116896) (lf 14966972559) (lf 14966972559)) (node (lf 2056419) (lf 8781650068370359042084) (lf 2056419) (lf 2056419)) (lf 3473789))) (node (node (node (lf 3288457229) (lf 138551552344104) (lf 3288457229) (lf 3288457229)) (node (lf 516119) (lf 837764092583575592) (lf 516119) (lf 516119)) (node (lf 1843297) (lf 8707655913298387664908) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 18143888236565) (lf 1116999922857476160) (lf 18143888236565) (lf 18143888236565)) (node (lf 139101174472877) (lf 7822257251347178405932) (lf 139101174472877) (lf 139101174472877)) (node (lf 57731273269289) (lf 9445723835731228196878) (lf 57731273269289) (lf 57731273269289)) (lf 3244301)) (node (node (lf 6510092321) (lf 900806791724777500) (lf 6510092321) (lf 6510092321)) (node (lf 127007486189767) (lf 9371909862027747311674) (lf 127007486189767) (lf 127007486189767)) (node (lf 110621361578709332567638062) (lf 120957017227296) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3293521)) (node (node (lf 846773498580074636) (lf 1144024264971190300) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12544308438262509879316) (lf 9372081023002843512934) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114405) (lf 120959567364166) (lf 16712114405) (lf 16712114405)) (lf 1008913529116033048)))) (node (node (node (node (lf 1597579) (lf 117660831105052) (lf 1597579) (lf 1597579)) (node (lf 1071953480082833550) (lf 1144039658134208540) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376087579) (lf 6936642381429482881036) (lf 6376087579) (lf 6376087579)) (node (lf 140754200363192) (lf 127555160834096) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 46732801187861) (lf 878300895061114926) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639513) (lf 954865381221548072) (lf 8120639513) (lf 8120639513)) (node (lf 15772459235) (lf 5682263785514463297550) (lf 15772459235) (lf 15772459235)) (lf 70927023808625)) (node (node (lf 85837127663781805736280084) (lf 1135023667417153620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325103) (lf 9371900847131911159852) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803273) (lf 8117414150532183326740) (lf 136905372803273) (lf 136905372803273)) (lf 3522857)) (node (node (lf 99517413499043) (lf 138546786926620) (lf 99517413499043) (lf 99517413499043)) (node (lf 1925325) (lf 8265096218100487585864) (lf 1925325) (lf 1925325)) (node (lf 70926084186217) (lf 8560280130087163756576) (lf 70926084186217) (lf 70926084186217)) (lf 3178861))) (node (node (node (lf 13355835527) (lf 878300893987373086) (lf 13355835527) (lf 13355835527)) (node (lf 4362477609) (lf 7379472335485979164702) (lf 4362477609) (lf 4362477609)) (node (lf 12839366271999406669852) (lf 6493974566855176880140) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727732019261) (lf 8560280150977884684358) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429642899) (lf 1008913530995081268) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 1135023662652096552) (lf 1548349) (lf 1548349)) (node (lf 1099008067021611234) (lf 8707583856803861233678) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304359002361)) (node (node (lf 105014166282383) (lf 1135030264486920288) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691323553) (lf 9298276000423524368428) (lf 106115691323553) (lf 106115691323553)) (node (lf 68727060930661) (lf 6936696432321592819738) (lf 68727060930661) (lf 68727060930661)) (lf 3506487)) (node (node (lf 1035923583015338118) (lf 900815587817930780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 9298185950421209350228) (lf 1695823) (lf 1695823)) (node (lf 141303419314353) (lf 8781442902787499622436) (lf 141303419314353) (lf 141303419314353)) (lf 3408249))) (node (node (node (lf 9887652997285959254020) (lf 107214866432040) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716797751741415444) (lf 9371783745845017919518) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 140202833862875) (lf 8781388846397831544844) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224719085) (lf 9445795937305731367006) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 828750302635278484) (lf 1116994971498381370) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33538661785629) (lf 1144046255204073512) (lf 33538661785629) (lf 33538661785629)) (node (lf 1044962122311188646) (lf 8191147080333092323342) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 141303956250817)) (node (node (lf 2214846493) (lf 1135039060579942512) (lf 2214846493) (lf 2214846493)) (node (lf 9445602263833815416992) (lf 8412616116499787612212) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127590573) (lf 122056126218266) (lf 139104127590573) (lf 139104127590573)) (lf 3195205)) (node (node (lf 59926403915789) (lf 1026922976333217820) (lf 59926403915789) (lf 59926403915789)) (node (lf 925769) (lf 9372063005305799114848) (lf 925769) (lf 925769)) (node (lf 2007157) (lf 120958090969136) (lf 2007157) (lf 2007157)) (lf 3408255))) (node (node (node (lf 401423) (lf 878300894926897196) (lf 401423) (lf 401423)) (node (lf 1515687) (lf 1008900880973791272) (lf 1515687) (lf 1515687)) (node (lf 6510338081) (lf 8781496932788888633356) (lf 6510338081) (lf 6510338081)) (lf 14093889002893577404510)) (node (node (lf 15944730714125) (lf 963880284506996808) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135012671898681516) (lf 8855274919476792344620) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 66527500738633) (lf 6936669407425293664276) (lf 66527500738633) (lf 66527500738633)) (lf 3490065)) (node (node (lf 123708011454617) (lf 1026907583170199580) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 9150593969139103825978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203907735727) (lf 130852622024736) (lf 140203907735727) (lf 140203907735727)) (lf 3490135)) (node (node (lf 1062952877763625100) (lf 1117009263874179100) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134154714497172) (lf 5460875833932270125068) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980549845) (lf 1933420) (lf 16980549845) (lf 16980549845)) (lf 1135014318682636312)))) (node (node (node (node (lf 873787397950750854) (lf 126453166161948) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 26941189365801) (lf 1117024657037197340) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853147) (lf 8781316788803793485836) (lf 14832853147) (lf 14832853147)) (node (lf 8523833403) (lf 8707908134668730171440) (lf 8523833403) (lf 8523833403))) (node (node (lf 99516071190675) (lf 1008913530592428078) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526425) (lf 1080966172666970152) (lf 12953526425) (lf 12953526425)) (node (lf 8634112179769926238370) (lf 5903651735997144842254) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023743041)) (node (node (lf 52229017165851) (lf 1035945575126450262) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 1117024664621465800) (lf 127553281785876) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457327)) (node (node (lf 125355869642914) (lf 837764092583575580) (lf 125355869642914) (lf 125355869642914)) (node (lf 1925327) (lf 8412724213885960978504) (lf 1925327) (lf 1925327)) (node (lf 8657969257) (lf 9445804910420125663264) (lf 8657969257) (lf 8657969257)) (lf 3162479))) (node (node (node (lf 13423018118) (lf 1008913529518686238) (lf 13423018118) (lf 13423018118)) (node (lf 106114751783085) (lf 8412490003615593103390) (lf 106114751783085) (lf 106114751783085)) (node (lf 139103322218709) (lf 8117288045344570212364) (lf 139103322218709) (lf 139103322218709)) (node (lf 68726792364093) (lf 129757136912476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1253401) (lf 1116999922052169780) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 1135030259721961512) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008066820260004) (lf 90169483231246) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304358969569)) (node (node (lf 105014032031887) (lf 1080989267981631588) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557105825) (lf 9150422825756193669166) (lf 106115557105825) (lf 106115557105825)) (node (lf 13429788193594314408036) (lf 8707583863400931000346) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440955)) (node (node (lf 10920940892388331929636) (lf 1026916379263352860) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 9298239993616737894484) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011731804336) (lf 8781541981979301953572) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3506553))) (node (node (node (lf 1171471) (lf 123158389325864) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 9298113863140357341214) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610245099679) (lf 120955675049996) (lf 122610245099679) (lf 122610245099679)) (lf 141304224522429)) (node (node (lf 85232590957988797898440714) (lf 1144021520219095098) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187765) (lf 8264925065921484406828) (lf 106115557187765) (lf 106115557187765)) (node (lf 66527500755045) (lf 108861181181966) (lf 66527500755045) (lf 66527500755045)) (lf 9482770506747171700928)) (node (node (lf 6509830175) (lf 1144050654123114616) (lf 6509830175) (lf 6509830175)) (node (lf 6778691657) (lf 8412670162993851039802) (lf 6778691657) (lf 6778691657)) (node (lf 9298240007368015970476) (lf 8707854079378573721626) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342661)) (node (node (lf 130304007577765) (lf 1144016568389681180) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 9298194966416557129828) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 130853695766576) (lf 8121131061) (lf 8121131061)) (lf 107212584484888))) (node (node (node (lf 401441) (lf 900827139401121836) (lf 401441) (lf 401441)) (node (lf 1368215) (lf 1116987273641295912) (lf 1368215) (lf 1368215)) (node (lf 12987084341976450695200) (lf 129751768203276) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304358985951)) (node (node (lf 51129237069837) (lf 1080973874818842696) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592287) (lf 7822320301741961707564) (lf 4362592287) (lf 4362592287)) (node (lf 66528037642281) (lf 87970862596116) (lf 66528037642281) (lf 66528037642281)) (lf 3490073)) (node (node (lf 1335331) (lf 1134993975837704220) (lf 1335331) (lf 1335331)) (node (lf 7047028807) (lf 9150611983537613340730) (lf 7047028807) (lf 7047028807)) (node (lf 8855513644349823500462) (lf 8191147090228696973344) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3318163)) (node (node (lf 11142112670088899641358) (lf 1080981565829988380) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1540282755446358038) (lf 6493893502061884063756) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16443416757) (lf 127558113624156) (lf 16443416757) (lf 16443416757)) (lf 13086556188)))) (node (node (node (node (lf 303109) (lf 136348770959388) (lf 303109) (lf 303109)) (node (lf 3288719401) (lf 1144050653250650140) (lf 3288719401) (lf 3288719401)) (node (lf 16846119067) (lf 6493947545257412608012) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 8117459208518689669180) (lf 16980598971) (lf 16980598971))) (node (node (lf 954862087250813074) (lf 1080971124630487086) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1414197357364871227) (lf 1026930672914726952) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 7047258149) (lf 9445426598155821203470) (lf 7047258149) (lf 7047258149)) (lf 70926889590849)) (node (node (lf 52228882915343) (lf 1144031966183538774) (lf 52228882915343) (lf 52228882915343)) (node (lf 96716463925156082222497824) (lf 9371954890327439704108) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8255283307) (lf 8191345242015231868948) (lf 8255283307) (lf 8255283307)) (lf 3424565)) (node (node (lf 3154452519) (lf 1008900880973791260) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 8855473093253559795784) (lf 1925339) (lf 1925339)) (node (lf 141303419363565) (lf 120957285662756) (lf 141303419363565) (lf 141303419363565)) (lf 3482023))) (node (node (node (lf 106507) (lf 1116999920575774750) (lf 106507) (lf 106507)) (node (lf 105564995961004) (lf 9371720695450234617886) (lf 105564995961004) (lf 105564995961004)) (node (lf 1135030266232520908) (lf 8781370831999322030092) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 114852565098911132447113276) (lf 140752387571806) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1261038684137005078) (lf 900827140340645946) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 33539064438813) (lf 1135032458745249832) (lf 33539064438813) (lf 33539064438813)) (node (lf 13208364209916567371814) (lf 96766553096206) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 141304358772929)) (node (node (lf 7010483411371519295630) (lf 1080990363735162982) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197695665) (lf 9150539919346505515054) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788193594314358828) (lf 96767358402586) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3350935)) (node (node (lf 1417261) (lf 1135002771930857500) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 9372081013107238862932) (lf 14966972615) (lf 14966972615)) (node (lf 1666398940121808978) (lf 130852890460196) (lf 1666398940121808978) (lf 1666398940121808978)) (lf 3375485))) (node (node (node (lf 927837190347636870) (lf 131950724382760) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1098979476296204436) (lf 9298239963929923944478) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9371954918371161194654) (lf 140746884644876) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139104127525053)) (node (node (lf 981871590588432522) (lf 1008913531800387648) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 139100906021045) (lf 6862999537914772619308) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129454243913) (lf 129751902421006) (lf 62129454243913) (lf 62129454243913)) (lf 3514795)) (node (node (lf 6509830173) (lf 86864103194652) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 9298113878533520130106) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 8117306070738196004896) (lf 69826572574823) (lf 69826572574823)) (lf 3260747)) (node (node (lf 103915460010125) (lf 1035937872303685660) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 9372063007504822370404) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 122058407919676) (lf 7852564565) (lf 7852564565)) (lf 878304192119652376))) (node (node (node (lf 10403094675) (lf 1035935128222482476) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 954858784151683112) (lf 3825639465) (lf 3825639465)) (node (lf 141302345474209) (lf 8707854071681992327180) (lf 141302345474209) (lf 141302345474209)) (lf 1153061709118423230)) (node (node (lf 51129505521685) (lf 963886881576763476) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341883) (lf 8486403088396713525292) (lf 8523341883) (lf 8523341883)) (node (lf 136904835916005) (lf 8707583860102396117012) (lf 136904835916005) (lf 136904835916005)) (lf 3359007)) (node (node (lf 124255955353763) (lf 102258474024988) (lf 124255955353763) (lf 124255955353763)) (node (lf 15570903238) (lf 9298194943326812946490) (lf 15570903238) (lf 15570903238)) (node (lf 1974385) (lf 8560136014899087638560) (lf 1974385) (lf 1974385)) (lf 3514795)) (node (node (lf 131403519221927) (lf 1080987063388209180) (lf 131403519221927) (lf 131403519221927)) (node (lf 122060220809414) (lf 8559928838321111941132) (lf 122060220809414) (lf 122060220809414)) (node (lf 1693423836756607032) (lf 127558247841886) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 107214463729692))))) (node (node (node (node (node (lf 1597575) (lf 109964249595932) (lf 1597575) (lf 1597575)) (node (lf 131404458745999) (lf 1080989262411497500) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 6051198665889813790732) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968632) (lf 140753461313646) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 29139004497941) (lf 1135001673426501676) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120705081) (lf 1135002771930857512) (lf 8120705081) (lf 8120705081)) (node (lf 1859683) (lf 8781695091172493295628) (lf 1859683) (lf 1859683)) (lf 70927023841393)) (node (node (lf 51129237020685) (lf 1080980471888609364) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575599) (lf 8265096202707324796972) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803301) (lf 1212436) (lf 136905372803301) (lf 136905372803301)) (lf 3424553)) (node (node (lf 55528894341157) (lf 126450682626076) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695949) (lf 9372080998813587701818) (lf 1695949) (lf 1695949)) (node (lf 8657969263) (lf 130852622024736) (lf 8657969263) (lf 8657969263)) (lf 3408231))) (node (node (node (lf 1630343) (lf 107212987236382) (lf 1630343) (lf 1630343)) (node (lf 3288703017) (lf 954849988058611742) (lf 3288703017) (lf 3288703017)) (node (lf 68725987057693) (lf 8559982881516640485388) (lf 68725987057693) (lf 68725987057693)) (node (lf 9372081034554964132026) (lf 122059079008326) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 5838725143) (lf 900827139937992756) (lf 5838725143) (lf 5838725143)) (node (lf 137451705696443) (lf 1026937269984591912) (lf 137451705696443) (lf 137451705696443)) (node (lf 130307497681061) (lf 8117288046444081840142) (lf 130307497681061) (lf 130307497681061)) (lf 70926621089857)) (node (node (lf 122606352326811) (lf 1117015862219309152) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115691421873) (lf 9298194935630231552044) (lf 106115691421873) (lf 106115691421873)) (node (lf 16846282987) (lf 9445732846229017837588) (lf 16846282987) (lf 16846282987)) (lf 3408183)) (node (node (lf 11745419399) (lf 1135001672419213340) (lf 11745419399) (lf 11745419399)) (node (lf 14832738445) (lf 9150593983432754987092) (lf 14832738445) (lf 14832738445)) (node (lf 141303419347177) (lf 96768029491236) (lf 141303419347177) (lf 141303419347177)) (lf 3539315))) (node (node (node (lf 1269899) (lf 95666840125480) (lf 1269899) (lf 1269899)) (node (lf 33538661720085) (lf 8855274911780210950174) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690001951) (lf 90169349013516) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 9445732885811436437596) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101715631349909) (lf 1026927929907249210) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311925) (lf 1144040757645852712) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407143297191) (lf 127552879132686) (lf 131407143297191) (lf 131407143297191)) (lf 141304224686273)) (node (node (lf 8191210140077751713934) (lf 1144040762276560998) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9445602264933595545760) (lf 9298276001523035996206) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507057823949) (lf 8560136011600552755226) (lf 132507057823949) (lf 132507057823949)) (lf 3522881)) (node (node (lf 59926672416781) (lf 900822184887795740) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714383) (lf 9298194964217533874272) (lf 16040714383) (lf 16040714383)) (node (lf 2056403) (lf 9445732855025110859812) (lf 2056403) (lf 2056403)) (lf 3539325))) (node (node (node (lf 122893) (lf 139651063988264) (lf 122893) (lf 122893)) (node (lf 319511) (lf 900814488306286632) (lf 319511) (lf 319511)) (node (lf 6510338141) (lf 103363488743436) (lf 6510338141) (lf 6510338141)) (lf 9445872510601273245884)) (node (node (lf 18143888236557) (lf 1135014321366990912) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100905971885) (lf 7896044227642150830124) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642341) (lf 8707908115977032499214) (lf 66528037642341) (lf 66528037642341)) (lf 3260685)) (node (node (lf 106113677910169) (lf 954849988058529820) (lf 106113677910169) (lf 106113677910169)) (node (lf 127008023060679) (lf 8412724206189379584058) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192090855) (lf 122056528871456) (lf 132507192090855) (lf 132507192090855)) (lf 3391829)) (node (node (lf 1062952877965025444) (lf 1008922871206674460) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 134705007206549) (lf 9298276037806919712880) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114389) (lf 1802332) (lf 16712114389) (lf 16712114389)) (lf 1026927927625547800)))) (node (node (node (node (lf 1335443) (lf 123154631229468) (lf 1335443) (lf 1335443)) (node (lf 1071961176731410574) (lf 1080990361923141660) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967087323) (lf 81373255860236) (lf 14967087323) (lf 14967087323)) (node (lf 2056315) (lf 129754184122416) (lf 2056315) (lf 2056315))) (node (node (lf 83417800140907063963435012) (lf 878307492130979886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526453) (lf 1008908577555300392) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 5903624714399380570126) (lf 15369789603) (lf 15369789603)) (lf 70927023808609)) (node (node (lf 85837127663781805736280076) (lf 1144030866671910996) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325087) (lf 8265105209906579554348) (lf 12819325087) (lf 12819325087)) (node (lf 1117024664621465828) (lf 108861583835156) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359023)) (node (node (lf 125906229436579) (lf 139646432772124) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679499) (lf 8412670170690432434248) (lf 1679499) (lf 1679499)) (node (lf 7584194665) (lf 8707854082677108604960) (lf 7584194665) (lf 7584194665)) (lf 3195245))) (node (node (node (lf 13356032135) (lf 878307491057238046) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446953) (lf 7822194193255813709854) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492374438441861148) (lf 6936696424625011425292) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492573) (lf 8781650087062056714310) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10671546503) (lf 1026927929504596020) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 1144030862041055272) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003074085041039229092) (lf 90169483231246) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304359002353)) (node (node (lf 122606352326799) (lf 1144037459983581280) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197744817) (lf 9372062976718496792620) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129722662957) (lf 87971265249306) (lf 62129722662957) (lf 62129722662957)) (lf 3522871)) (node (node (lf 57728185999397) (lf 954858784151683100) (lf 57728185999397) (lf 57728185999397)) (node (lf 647239) (lf 8855473099850629562452) (lf 647239) (lf 647239)) (node (lf 1153054011731837160) (lf 8117414159328276348964) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3424633))) (node (node (node (lf 11543879818) (lf 107215269134376) (lf 11543879818) (lf 11543879818)) (node (lf 103916265447589) (lf 8265096195010743402526) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202833862871) (lf 96766418878476) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719069) (lf 8781713156148537688168) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 1116999922454822970) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 1135043453861691432) (lf 68723570810925) (lf 68723570810925)) (node (lf 1071983720075411622) (lf 8560081961807954444302) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 141303956119745)) (node (node (lf 35736342749213) (lf 1144046256076603504) (lf 35736342749213) (lf 35736342749213)) (node (lf 1630403) (lf 8486403096093294919738) (lf 1630403) (lf 1630403)) (node (lf 9298240007368016167116) (lf 140747824168986) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3227973)) (node (node (lf 59927477723149) (lf 1080966172666970140) (lf 59927477723149) (lf 59927477723149)) (node (lf 925793) (lf 9372081019704308629600) (lf 925793) (lf 925793)) (node (lf 8389599349) (lf 122057602613296) (lf 8389599349) (lf 8389599349)) (lf 3441023))) (node (node (node (lf 3288604685) (lf 837764098019508268) (lf 3288604685) (lf 3288604685)) (node (lf 1515671) (lf 1026915279751708712) (lf 1515671) (lf 1515671)) (node (lf 8657838173) (lf 8117459182130410602508) (lf 8657838173) (lf 8657838173)) (lf 14093889002893577404478)) (node (node (lf 33537051025429) (lf 1008916280780783688) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 9150422824656682041388) (lf 1564735) (lf 1564735)) (node (lf 66527500738601) (lf 84672327663636) (lf 66527500738601) (lf 66527500738601)) (lf 3277077)) (node (node (lf 123156108132504) (lf 1035914782559158300) (lf 123156108132504) (lf 123156108132504)) (node (lf 8486466157489704943750) (lf 9298167921729048674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773452463) (lf 140748226822176) (lf 140203773452463) (lf 140203773452463)) (lf 3178845)) (node (node (lf 8707709976289488437388) (lf 1135023662652096540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269653364884) (lf 5682236762817187397644) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549813) (lf 1949806) (lf 16980549813) (lf 16980549813)) (lf 1144021517937393688)))) (node (node (node (node (lf 1409392645) (lf 126456924258332) (lf 1409392645) (lf 1409392645)) (node (lf 3288719405) (lf 1135039055815114780) (lf 3288719405) (lf 3288719405)) (node (lf 14967070931) (lf 9445399575458545303564) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 8781695110963702595632) (lf 17114833147) (lf 17114833147))) (node (node (lf 117110136316053) (lf 1026927929101942830) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711688377) (lf 1116994970222805032) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 6936669404126758780942) (lf 1876069) (lf 1876069)) (lf 70927023611969)) (node (node (lf 18144022421519) (lf 1080981571400237142) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114325151) (lf 8412724198492798189612) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664621449416) (lf 129752305074196) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3522863)) (node (node (lf 125356406513826) (lf 864785690750451740) (lf 125356406513826) (lf 125356406513826)) (node (lf 1695883) (lf 9298167929425630068808) (lf 1695883) (lf 1695883)) (node (lf 8657969201) (lf 96768029491236) (lf 8657969201) (lf 8657969201)) (lf 3285391))) (node (node (node (lf 1638534) (lf 1026927928028200990) (lf 1638534) (lf 1638534)) (node (lf 132503030849709) (lf 8855211861385427648542) (lf 132503030849709) (lf 132503030849709)) (node (lf 9298167940976811344076) (lf 8191075021639542636556) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419804) (lf 140752253354076) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345598996) (lf 1135014320561684532) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064504365) (lf 1035953265466703912) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099008067021611172) (lf 8117306060842591354894) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304358969537)) (node (node (lf 122606218076303) (lf 1117018065000661092) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197728433) (lf 9297996778346138517550) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429734148749317144620) (lf 6936714446720102334490) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3473723)) (node (node (lf 10920940896786378440740) (lf 1035923578652311580) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7449731143) (lf 9372026969911710318676) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011597586608) (lf 120957285662756) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3539321))) (node (node (node (lf 3154370575) (lf 125357412614184) (lf 3154370575) (lf 3154370575)) (node (lf 846777897163456660) (lf 9298167906335885885470) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 140202699579551) (lf 127552744914956) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527069)) (node (node (lf 102815008776339) (lf 900827140743299136) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557187757) (lf 8412499018511429255212) (lf 106115557187757) (lf 106115557187757)) (node (lf 57731273498697) (lf 120955809267726) (lf 57731273498697) (lf 57731273498697)) (lf 9482770506746634698944)) (node (node (lf 2214830105) (lf 1144050657881211000) (lf 2214830105) (lf 2214830105)) (node (lf 178126521434116) (lf 8486457139288823463994) (lf 178126521434116) (lf 178126521434116)) (node (lf 9298226494919463764140) (lf 90170691190816) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162439)) (node (node (lf 103915728511117) (lf 954873077803057180) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 9371981942711529554020) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 140749300564016) (lf 8389566565) (lf 8389566565)) (lf 107212584583192))) (node (node (node (lf 1225005489071439884) (lf 954870334929666092) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 104465954029718) (lf 1135001672419213352) (lf 104465954029718) (lf 104465954029718)) (node (lf 141302345490653) (lf 140746884644876) (lf 141302345490653) (lf 141302345490653)) (lf 141304358887647)) (node (node (lf 51131384569883) (lf 1117002671837872200) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523358271) (lf 7896107278036934131756) (lf 8523358271) (lf 8523358271)) (node (lf 62129453998121) (lf 6936696429023057936404) (lf 62129453998121) (lf 62129453998121)) (lf 3522841)) (node (node (lf 11208532131) (lf 1144001175226662940) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 9298185936127558189114) (lf 7047028807) (lf 7047028807)) (node (lf 9372026984762365821102) (lf 8560081971703559094304) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3375457)) (node (node (lf 11142328850567662002214) (lf 1135024762163740700) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1540278906820018198) (lf 6936615359831718608908) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2039929) (lf 129757136912476) (lf 2039929) (lf 2039929)) (lf 94567328481308)))) (node (node (node (node (lf 4764852231) (lf 136352529055772) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688745) (lf 1144052852273938460) (lf 62125695688745) (lf 62125695688745)) (node (lf 1810525) (lf 6936669403027247153164) (lf 1810525) (lf 1810525)) (node (lf 17114816731) (lf 120958896275516) (lf 17114816731) (lf 17114816731))) (node (node (lf 116560313360530) (lf 1116999921649516590) (lf 116560313360530) (lf 116560313360530)) (node (lf 11585104751533025091610) (lf 1035937872303685672) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 7852630117) (lf 87970459942926) (lf 7852630117) (lf 7852630117)) (lf 70926889525345)) (node (node (lf 86440483642843358226989070) (lf 1026943873429831776) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 96718788228421268288241712) (lf 8486529189186280128556) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960235) (lf 8560280123490093989908) (lf 16040960235) (lf 16040960235)) (lf 3473717)) (node (node (lf 6912548903) (lf 1026915279751708700) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 9150620998433449492552) (lf 1794187) (lf 1794187)) (node (lf 132507192107185) (lf 122056797306916) (lf 132507192107185) (lf 132507192107185)) (lf 3539313))) (node (node (node (lf 122891) (lf 1135014319085289502) (lf 122891) (lf 122891)) (node (lf 131953275027628) (lf 9297942726354516951070) (lf 131953275027628) (lf 131953275027628)) (node (lf 1135028616763703500) (lf 9445453618654073847820) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 114852675792886373586534460) (lf 129757942218856) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88520954929301) (lf 954865384912748602) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723570860077) (lf 1144039658134208552) (lf 68723570860077) (lf 68723570860077)) (node (lf 13208337187768711561254) (lf 103363622961166) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 141304224751857)) (node (node (lf 8191075032088930599054) (lf 1080990367493259366) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197695649) (lf 9298113871936450363438) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507057873125) (lf 103364428267546) (lf 132507057873125) (lf 132507057873125)) (lf 3375425)) (node (node (lf 26941055082509) (lf 1144009971319816220) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 9298167937122211463254) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 8191345250811324891172) (lf 2056437) (lf 2056437)) (lf 3391869))) (node (node (node (lf 927837191354310794) (lf 131954482479144) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 516153) (lf 9372026940224896368670) (lf 516153) (lf 516153)) (node (lf 9371954918371161129118) (lf 96766418878476) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345131196)) (node (node (lf 981886983952621706) (lf 1026927930309902400) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 139100906021037) (lf 7084360466799689891884) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454243881) (lf 140747018862606) (lf 62129454243881) (lf 62129454243881)) (lf 3547567)) (node (node (lf 4362346521) (lf 774706000279355420) (lf 4362346521) (lf 4362346521)) (node (lf 56630687899719) (lf 9371900854828492554298) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856897071) (lf 8707601881097975398432) (lf 62129856897071) (lf 62129856897071)) (lf 3178833)) (node (node (lf 130304812884133) (lf 1080973869248479260) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 9150666050922397696102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564533) (lf 127555966140476) (lf 7852564533) (lf 7852564533)) (lf 878307490654584856))) (node (node (node (lf 14161191059) (lf 1080958477897957420) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 1008901980485435432) (lf 3825639449) (lf 3825639449)) (node (lf 123709958095008) (lf 8781641047976964751372) (lf 123709958095008) (lf 123709958095008)) (lf 1153061708313116862)) (node (node (lf 33537319477261) (lf 1008922874092453972) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228243487) (lf 9150485875051465343020) (lf 4228243487) (lf 4228243487)) (node (lf 128108608659657) (lf 6493992585651732906004) (lf 128108608659657) (lf 128108608659657)) (lf 3490079)) (node (node (lf 1351717) (lf 109955994943516) (lf 1351717) (lf 1351717)) (node (lf 745551) (lf 9150666026733141884986) (lf 745551) (lf 745551)) (node (lf 70926084202605) (lf 8781541979780278698016) (lf 70926084202605) (lf 70926084202605)) (lf 3375461)) (node (node (lf 105015240155279) (lf 1117015860944044060) (lf 105015240155279) (lf 105015240155279)) (node (lf 122060220809366) (lf 8707502790911056789516) (lf 122060220809366) (lf 122060220809366)) (node (lf 1693419988130267192) (lf 129757271130206) (lf 1693419988130267192) (lf 1693419988130267192)) (lf 102263909990428))))))
set_option maxRecDepth 524288 in
private def p27466 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e563e087be8f031f043c047338f821cca387c7cb0e1d1bf63e586fc8e5b1ee4396475d8f721e522dec7a70b791d6e3d285bc870b1d741c247598eb60e12396c759070909a639682688e571cac13447298e5209a2393c72704d13c5e028838b01b932f63668cbc9e270c047894eb987ba3c5a27ec4fd1d71037e02380de81b7011c06d40e1808e0382071c04701c50dbe1a7836e80b3011402c4061808a018206ec04701b90f7e1a883de809f010c0274e578bbe395a24ac3530929016e022805a80a7010c029405d878e0172069c03d01da01e4069804c9e8b104c7a24f57819600ca3ccc1fb04ed1dd63ba87989e9b03147a64f5586763d460118f509ea70cb410082409ea3009413b4f4d9e9a026a7a7c51b0ac93d3600180329ce30d643d48536840b09a42de8e710e4d0176022802b040a01727a5c4ff0ae13d26147829501313d1e09982769e8b10442e5472f84d21d243974f2b8dae3cac36c4f438a2e145424584ce9e833d046178c1f01d631a27a0cf4101ce04046a24f419af603d46964f3f838e314279ec3510745326e64d80f70212323264dcc9301de326a78fc0471e3d1e5e46e88e90d1e23923b9c7730f2e1d42612cf3d18f203dc6124f3d81e6042c6a8461f8c3e19f2567cacf156a1a3c5684f3b804200ca79cc30f0551306660c80ff01d2040c6114c199e72042c07b8c189e7330d40798d309e6f05c40b7829506891e8e3d185bc9e6b00140ca4f338da2268a37fc77d0dfd3a460218e908ee31dc43b0478f8f1e1eec3b047798f5e1de23b5c7b10ed53cc60108e829e5f008401b45258a4e14942e5405f808a017a717c3b3076238ba796c011074519e633c845e9e57178c3324f298c3a0a9a793c3530b951cf614a83428dd71cf437547718f761dc2792ce7b085d3c8e207867708ee117a790c0450042016a78fc07d08320372322c6450ca2172a78ec331067e09da374c6e90a713c6e71884711b053c660648038825304a409682768f27067c72844618eea1e4a22ec4610726117278bc0ad07fd3ac61888eb09e2b0b6c12d8259054a063403e80149e27184434385610cdd3c4661680f51ae53c3e37187608e471c8c40e4cbd8a1a3a3a437c05719791ffe43787ff057e1fda437c2c105a621ba786c043008a3c2e65e8067189d3c2610481a90ae13c0614a80329dc30e7c1cb845f1e0211623e4cee10f913c1e3dd878e9e0b3acc1254f03853239d2780c047008a0c24058813c9dff0c2c35d834a9dfb153c0f44efb81a20a7a77cc7cb0f913bde28680368e9b09cc1a546e38f761d32069c0d30df21b8a1ebc3d708013bd6375873d0ea91d1e3a387490f8d1c763d8871c9de7022c12547318f961cc2778c06719293bbe02580d11805129625285ca9ddb050c1254955810e1bcc12549279292255434989269d93085c6274ec585023b124a7c5eb1d91248e49186a50d1e253a3b4c5d307ea17fc77087689dd7055402b8ca89dd30bcc18e4e6b84d239ac3814ee78212308a391c80f0d36208236fc6df0e451d9e3e0876698630dcc6184ee5833a3b3a771c2e3051e17bc12d4ee18f961eaa767c28b1d9d3b7e76581b88e131e743844edd8c420aaa76dcc2b18aa3b660758c1a9daf152c3314ed5811a10940688cf09d8f1d0c3d7c7b10f5d24be1618ec69247248c346892e9da71b743da4ed18ada083275dc0471d753b3e0dc8ecd8bfe3b2e384879d0f653b262a2865e99d333a40798cf69d8f0a2c2ea81811d8b17fc12481438e361eb209fc13f04e6050a761c0f1183133b667680f51a193b0636f87469d7f354c63d80e71b193af624584ac9d770c1415247898f3a1e2275cc5e51d6a09b430347a18bd20a4c30346f38de602e2370c6e10f4216f275bcbcd0de11bce38d86f29d6b122c2664eb38e821c6e3e0871a9d63188433e47258dc21c941344eaf863a06e4756c7430e0f1ec438347858f961e123cdc79d0f353aae0808ce89d53185c2e54ea78be60972752c73f06393a8e18a867f03fa09da37ac0f501ce33ea36ec6dd0de93a8631085ca9b2f365c6e981cd189d3a7e0e78dc89d3b0be474dc61305392f363e58768841f185c33d420d841a09c410746ef82ee06b2333c7970ddd198e33385bf0cc52f261eb83fe896f17b433244b1834a124c265434d8962170425b4349869a09ac1a44b8b97162f243538bcc9d331af474bc30b0cf9014602180509d2b0cf4197827683c3010c0f083a900a51ea63c8874f8f521d3a749c27106893a461d380509d1f0a5c306471383f209a438987b10e510db61a7836c87e30ffc139867c87d70fac2e183f09d1b16fc2e383e89d17074c02947158f3a1c52744c09707d93a1e14c860c9d0b0a643054e83808a0172740c1a91cff122c2654e7d851e0d1a73dc7970ee539e6250801d06b1062e00e835903161c063a987750e0139de18982769ceb178c3044e73852a0d2a738c7c10f451d5e3dc87569cdf001401b4e6d84d21c64735c7cb0e49399618b86171cc939a606182768df31ee437c46e98f261dd43744e678846176431d477b8efa1dea1fac3d507e9399622986b10cf9398e1e185789cc30c4431082a89cbf15bc72ec1a9099d396e72d8bdf09d62b0a72dc4d309b22b2272cc4d30912128a72bc27b030e0b0c1244e5581560ffa59ac2f105e62cd2729c27b055e0c7a728c4890979) (q (ReplayFast.packedGroup 6 0x3ab61418ead036541b6149825a8c170a4c305506b852617a412c48ff91fe336669780f51b0123fe07381011a950476404892b085223fa08ac11d194a045466c411d823a044c6c1506988de31da833c65d0aa941960218c53008a418e0338cc0921703c4610480990121094213890a901320242118820a0c30d3c1a88cbaa0bf049478b805100060e1c02d505d9d0e00ca82dc65b0b9541667428172a0af0e6c2bd41dd83ba014a82ac29104ad414e0138036a0a314241a6504f87360052826c48b0991412e19a8172a093075c027504784a2064a2dac339066a16d27edc38b1fb541161d98f791e1e161a821c2fb0e5d410624484bea07f0b943314cb9808e10741518cb89eb71f3c33841e38752078c029451d8912126428e8f5b1ca140f61d2839d0a8210fa81dc3570ee610aa81cc4ab0aa140de19982429fcb09fc7f25035814e0fd2819c2810bf940c63db85fea05f19e4267502d9d9a06ca815c3d507c9409e7ee824c9e5b13bc767420589120812673c295068d32ee055840099733cb40704b4b828609321b0c3b906c12b8622983170cfd2b7e56f8cb9093232ea56fc49d0942339a56ec28d01461ca24cbc2c9059a0af45a5499395ba2a8c4c982af132d2a8e56e82b305722b7a54fc1cf204d13de27b8aa309b62a7a56ec99515ba0b1457041c383863a7c6e95029839a3662813c1c91b4540960538768a03b025c80e471383421c4a811c6550875408624c837906b13f8e2ce8fe2a03f3bd40264cb39886019c659501d8bea097280dc06d17d933466688c6500da2ffa668c07300ce33425cdc6111fd218ec3ca87cc8eef3be43bb44e989d22e6a7e4c5d51f9118fe2ed82d1049618fc36f87c6a033138c5074b9f8e621ef227bc4f509be2e7a26ec4dd09e613dc561501789fe3ad2380c701013513a680b901909ee13a455d5019a02e2b242788bd8a02f13cc27c84ed15712e6e80b8b9b173213bc5d04b9b89d613d45cd501795422a8c2738a9ca02b146c1d9872c888310241d8875886c7007c1b1443b88760e2c220430f81c20c3c06e46e98dd201321b0c01f06c1035620c812708b5024606a8091057610c2809c635086140463b984308f83031419687c0a01f0ea4028500d86fa00ea7b0cf611e613fe61418ff89f830ea47e0500b8042080a804c19f09b206da803c193032a401628387a0a00716fc30445598ba217e22a8c551071a1562800c617089e3a627ffc41901bd3ff62278e990b8e39527fdc015034609da7fcc1b91d5b3ab41914e77835239da7fbc5471feb14242564ff3860219ba7f8c4d51ca1081e103812d00bd3fbe2ea85fe9fdb185414f42a9860a0aa27f5c5d9085218ea7bec02d1ef93fa6308866e8d5f1abc18a856d041d0fc62df85c3089e0fc27f3c5690cfd3f9604580b89fc7147c2aa4fe18c2e19f27efc46707a1398e33b8e628b0f11bc2c383d09f2b0f7c7ca4fdd8e121c7a7e2cfc51ca53f660d98fd909450c3e1878f289fb70e742a94fd98f021c127ebc39d08713e4e23b8f3987863ce21c2c3851cf610aa30cc5590aa618647c94fd5839a37827e9c3c5025e016a7e8c3410485131626282769f9f10640a24f1f826e3c7a7e5c5f31f951c0603d827683131c040c44fcd9f5e04e609c805a86b70074250835a9f97064412c4fc9850217ea7e3c621062219ea7e2c30f01c13de600d8f789f871e5431c4fc183b6014a7dfc0211f5e032479d4fbd8162100a7ddc5ab0aa93ee62068fb787761cb27d8c0211f623cea7d7c05b1f5e3a0a7dac37d1e5d3ece148825a827704e409d82769f63016c74180c901823ebe18987989f5b0f742004fab80fa03827d4c3a301c2188c153407f80fe0fec1ef4fa7831e00527d2c3c700b53a261db8e88826b04d47a34fa381c204d47944fa1862218841534f9f81923d427cec7250e0606e27cdc3a50cae0f9c21f4f899f12172a373c6670dcd3e663298e749f1717a47c54f97813217d404d4f21825e0f147904203878e080a7cac5231f2714842e54f918132026c2fa82589f1f3d142e5852307453e36276898a89770edc25d4f8b852618227c4c07f07bd003e00781949f0f04940304f858836172a7c1c7870f02128a7c0c3a50a9e3cf632b86471e8a3cf42e54f7f861a3ca27b8c51f03aa3dc27bec3c11d053dee24e83589ef30f8c1ab4f778622188434044a5895212927bac05b005209da7b9c51f1ee3167c2a94f6f8b5212ca7b6c5a906f939a60658e68897712741ba84ba9ed71d5c3a544bb86b212ec3a5875706c53da62d484ab0aa5074e0e9804e9e7319dc22c46258c4a3ce27b3c5c71ecb16fc1f6843e9ec70e9c0294f61870e01427afcf5100653d761ce85709eb71e8c3c34f5982ee00527aac73b0fa53c8e083801700993b161f1835a9d1719dc36b40d5881601e406a4e8989760d8a729c07d01b938be1968f548f970314019420384063a0a3e0cf550065031e05f80c704ed1efe1e0802d00c11eee26181ac8f730f04016805a81a7005c06947b18baa3b1233cc3c30cf11bd607686f48f4f17d474447a580863a2a06ac04101a91e761788e52809b00f4026477d875e38ba3a4c3c31e451cee3a4873a8e2f1d2438b470d8e921c3237bc7490ded1d6e3d8875a8e531ec439447598f761d623b6c77d0ed91bee3be86fa8ddb1df437647838f3a1e0a3d1c7c10f45) (ReplayFast.packedGroup 6 0x1d3c0f8c7631de904968318f210efa0064882857f094236e477a866b00324414250857f0a36418c010803d0ec21d943af8f070dc61d643ba840d22320d5c20385650c520f840f88f3100b20e1c092843f1a75448683181bd039e008487d8dd9066a1ea40fd823c9deb11ac1e845379e463bd476243bb894214da1c2c3bb070911a6317911881271d443338092870b18bc28d803d08d2102474483850f1a0d5428d857f0a6914f6318853ca23f128424c8da0870314dc1c083d0a23b04140858d24a22b128488a8e789c5f38bc12151198afe4462882c57f220938a61b98e28a21f0de466d50ffa03a43fa885c0330076009c1be50e782e602a40b8505fa1ce038a66ac37319a9414e1bd9052a02739a47af4f198a2e145424584b48e03031c3804e3f834e3fea1e3c3c71b9514961ce83df0a4936ee71f849d1b75382e1f18409202505e61a98179002938163e4866e9bff19c43bbc77708e9368e1478276878f01cc1e34d41837e368a206c3bb0819345e23c840f0cf115be2b6856f0a1d0f1e6b683c68b271604887458b9cf212840e5911e878f3c6462983c70b163c84748905f0b2638247058d170b02375268bcfdf0ebe35040208e108b27345c2c98f21221637a268bce911bcd162e1e38dd31d223c846fb8dff1c0a162c68b8fdea2173f7c3b086e31ef243dc6834f7580421ea268bc7610dc6442c87b8d16878f008488e420780ba081c1e3828f1ee9447e31a91149fbf0ec47ef420f8d66083a7abcfb304b617bc21d412d8b8e1a02094cf3b018600847ab8f2121e201141a783c11efa1ee409681291ff606a475c836ea23b081c02e87a99cd200ca29dc3590f5214ea88dc6d1069140561f18d808083010480a51198a3614e27c1c4891f0612f23c3c7a30f0e1e4a88bc34f06f940562059014a22b1d4c230853c971711ac5c551139e1e39e2888c67708ee1b62887c4a12209443676585fa9ce3007425081c11ce1442e7bc8e349ef700747bd40b38712014a03dc0c100f602ca884c1bd009d441e292857aa20b146c7384f199b9601d46b144c586f63c64262836ca2070d54218510188c214ea7dcc7330e4d3aae20a80de881b01042064d6d86e23cba3aec75d0f1934c620a8faa8deb1bd46b680f9020e34c26b6c6f51d5633c222ac1991dc6090a016c045069e00b43dc8f7d07463a0422a836e8273359c6b68fb91a5100a60148138a1ff0cd417650fd87160e742aa4faf80563eba81ec3a50aa240f42ab4d7b9af6042c0838cf69af735ec0828cfaa1f707fc0968058a1873df40ff81fb06f6430a716c37906e638b287cc3350682378a87bc0c51e7543d60ec865d0aa135fe7bc8ef51e450ece1d983af1afd364e233846f1b2543ce1e08fb0a1e30df401b50ef83b2106a7c7c3a51f1d3dc61c38f709f4701f47d18e52881b103439650398b5240e2876c3c500423f32875c47108da37ca099c05b02663eba874c7030e1e07e2873c41d1f0943961c590e3873a155a097c3c5025e017a870c0130325437e1e28060a1bb093c0cc50db870e0e542ab50d98be6096286bc02d0f72434c1b74f7582523dd286ac52109952e2e3358b8aa1a702c413b50d18bd612ca867c3c106f943360608f3aa14b02a47d74aa3815203320c4c01d0311265e4cb8aa28b0f0ecc2c344bb803a12ea002c1d50009050e1408142a13b175c8524e9f8d3242720e1c2ad038513de0e38e9e89bb137427b5029839e40a285bc5d30bf93da60ea8f689d8b006c76250ab861242da84bc4d321550ee6140909686c70ee41b1492785fa249a865c47d20453fbe1408fee9fdb0bf47f64207878e081a3c9c4d90f2542561719094a0cf1b04781501d852240721ebc0ab07ad3dc61ca855488370e948334005874a16a425581991ee206540bb81790aa2194c86580050835432e1bd84cf1f16143a20dc41b0071432620a843c88373c0c28b43ff88360ffa373c5f30959023e373808ea18f105421f4f0f9e1e0f42862c037004a430e734803aa183049c20c80dca17f0a6430450bd8f5e1cd285dc3731cf142e604a80149e4f0d447934fb78bce18121dac409076a1cb2293c5750ae60c5c293862588a619f206cc0d90c4906260c483589d1310247db437786ee3a2285bc16719cd3dfe16f8f7e8af30bf430a829d1eaa19ba2b9c579072a15ca0a1d09702863f227acc07d01b500be1a7802f1eb142d605580cca167184c31d50b18bae184c2968638a147175c85150af808e010c856cc191e8140d622390349f6717d404b8fb2a15706842af8e509dc30e7c1cb8ee102ce117a854c5d109de429e14585faa14b0b3c0c38248a14714cc30982bf0c7142862ad866ea0df0bf48374f0987420e5c0228f090419427e2a581eca13b173c27a85faa137176c12550998096313a84bc5d50491425614790938bde096273ac6c3052e39d2848c057193d423e5ff806b1875332666480631ad53f566cc8fd518a1423602b814d01a23252845c06b17e142260318caea0671754819508780160652842c1670065420e0b68032a103158434a86151fe541fe309829ea0fb0c5433f507b8c2219c283cc30d05553ace18e8eb3049141de3508324a0eb1cfc839cef90cdd41c63ca87ac9a9b169c304481589c62052493c6150ce1046608c8d4c9247248c493506f8c2a1124338460b8bd2182a7adc7291eb5))) (q (q (ReplayFast.packedGroup 6 0x3cc402690cd04ed01361f586e50096279a01ec1c9003200f41d290ef21ea35bc28c849706b204e43a5400583123cbc010804d1e76075400280c908aa034c254837d078204cc096d0dd049e40dc14a854505d9034e6bd83eb0921001602681d51e7606240ff81fb1e5e402c02283a5000a1df406983ad06fa101c1e087b90052103c09d812d206d101e1be848307a1034e02680050efa0e940ea8f3b031207fc797804501a60f14014840f080e339c121812d86fa03341a78291074614fc0cc40d3809a001479d818903fe07ec79781d5008a0df41a783c10f7202a470381410b5610542418432809b034c026812d03b200841e2805b026e00a47df84a987d61bd4248c6e5133504b601083c500b604dc0c481ff03f63cbc8058045074a103c32e843d08a204b41be834f06de43541d1412d8cba0e940ec837b0b523dcc12190ef09520ccc29182ab05d610fc12e80971e7501360698021078a016c09b818903f63cbc6b6801920160114096877d009a33a41d2840f06ae0f8421c845106fa0dbc1a78491099504b606983c5005235b40968fbf009904b6797837b01a60f140228d6d0042016c09b8fb1025915068308458880f103c1d28477207104b620783a5003233a41ac8357092e0f847b9843f0a86191c32b8f270745034e0c481ff03f63cbc6b6900b025a1df406981d9075a0df4241863f07a31ee41e083a50cba35bc21e8141073a09bc7838e8121ad0eb60ec879081a700846b68f2f031207fc096877d219e016c088804d008a0df41a783ad07a208e42d584830866101c06c8415028209bc12b899319ee034c6964433874a0e8c2a0843c87a3402c6b6802100b601341d281ff03f60f4420a8fdb02823a04058836e87a30d3c010805b201601141d1852109960dbc0588eb91f5205021d6cf2f06fa008402d83a5201606240ff81fb008a08dc11a83ad073a105420981410d0209bc86b8e810a9e10cc3298f9907a10eb61a783a5074614842a184cb06de02c45e4843e825b062409680c9a19a3cec06481ff0f3104b62d48d6d025a0764121833709060eb431f46e5a02a33e231fcd651afe33d21d6c3a50cba43f421e412d8b520084096805b075a090c5d08032875b0084096805b201635b40c4804d074a16a40ff8045046a3cec0548141019a105414c863f09060eb421e8353073615347c0463f874a194c36a8f670d010f466c48d871716360a1d6c3a50746150c21e412da01635b40c4804d0b5207fc0fd8f2f004204b41218f710ca60e566738032825b0e4c1c3804d0b520dec11a812d090600cc21e86e92052195c28784cf0b920fb421c404d803235ec02686e50e9e35947bc8cf4825b0e541c983870ca6153c21f84a90a160fb409686d48313416c0c481bd1efa3cbc7b6823e83e335a40f88d568313416c01081891d060e541c38f7d1e5e3da41be418980e21dd46b58e291e7603240108e83078a3df43be90cd080601141c8839507260e1c1d680591e5e35b43ba80192016084c2d4823f048207641848347028201f400a83d10eaa1bac0c4804c87a30d641ab849707c2153c1ef864d0c8204d40bd85ca831305d403e868309a202147d180e11e8e153c7bb819b034a125c28583590da61d3c232847f0ec60f4420f8d570312062c13e81b90c7e1c343db879f1f9216645f1855d17d538a67be8f2f1c520df26c9c18509de1ec26c8c3d11b26362c77a8d909c53008482d85a91c5200ca374c393070e006424b854d06b210f43744ce98eaa1bac0268ce901da0414696505b8eea01c46b54f7b8eea37b23c8c5ab0f2135be32e90c883e33dec3a78d6f03e2359a81cc6530879192e325905aa0530a642419038953f40a454f50399e0618242f384369c53008402c8241174302a414a80cc973b0de47144aa189ba2e845ce84e315413f3e7e780e0953f2a7c6f044bb803e12ea0e4cd610392355a7cdccbf039232ba22ac5a90956115481c4f738b5215442a98f73048608fc2908e751cba143a330c5e30cc13e261d28f9b087e191c7c450c387c23d32852c39d087d407e033901ea05b0c14120501f8eea33727dac0f51a513e7e062910a9e6335942378d6e9c5f38bc0194f078cba0e942ab4e3b8cba40f2713c0371f3e00ea703c23f04860c1c74a8ce68f5301c43d44db99f1618242f281969b4b09dc10082411a770c2c2bb4d19a1da359a3d4c067194508060fe82008f230cdc121477da1e63ed23bac12500e2358a3b2c0710ec9080610082768ecb019c64f475fa14a016a396c9e30a5a276a374cd7b203d124624883a28acb3be433841298d823e2a092c75f0252418c01090fb0dd2016421081251e5e00cc0b382410a061592210c3410b5a0902092c12520c6402c3748421037a073c87c823c8dd3418c0fd802121f61ea2210c0191b4a164c7034125824a04a60949062870b0a2c81641258842049483186e9070a430c80587588dd3430c79086e2884304948318f212016430c87b877d224235fc68c862f003200f428d857f22321ba43c687910e5a1d3c21083568a77128429d4125824a1d7e1b88f2f20c51d661b98e2a8dc70dcc7134125a0c63cec8318125081b008487d8e6903f609040b38058824b0494831802121f63cbc281840d0acb1bbc734440d804243ec0fd8e68824b418c805912120c63c84861877d024a36f471d85911cf2) (ReplayFast.packedGroup 6 0x3b2c2fc46739a2e2acc33985cf1a5a3b3c4294d2d885231c470f80ff1b0119ce4848957110a252c44f84290ac20b4c711466d87121e941c882130522064409981450886345c559866d1212255c4a58937113e10a42b0852d1c9519b62e7866d10a6241c4878673112119b6214866c8ce70a2c339466d98e201c46c045418a0a389a0fdc291060a0a9c13b819b0b7e096c4f983430c46183c2e28fa11e521e6406c821319ce2e8475d8fb3035208d40d3823903f6074c0ca90b9028a0e441c48555087e12b4268854108861a0c3678d170cda2ace48688651566254a336c66d12122214214804b18e119b62e785f91d9e1eac42f886710b63be42ae866c9a2f1fd44058823103e176476749f9839e18d44d349f382ce1e6668b83050f32394c152479987260e641c5879892d325a44fc89f30896280a4fcc449088e27e24b4c96b12d211144bb4d19805607ec02c42a98c3a0aa268bc291060a096c67cc5bf054d302e80d8c0a99ef31840368bfa99eb01946484ced80560162674c1ad0f76131c8784cd989a21322635c367080116c628185b097ef029c145876897d718d408483e313dd2f464ce89a70846266a5e4c29104b617cc0ca4ba182ee09da5c5cfa721b11c463998e9a8a571cc4098442b85f2085c0fb829d0e661c421dac40908ce0f8c7bc874b0ea21d3c1da8e7b0ec610ac2958fde968b1dd46284b1f985e01ac5fb4b1d8ba2139c2fd46738ac21a3418085fb0f9219ca08cc38d1fad045608a8d2f0232326258ac5d51f923f0c3d64b0f9afa126c6ac4ad5891e05f2530c4511f7914ee73c853b0ea20e0c792453b803a14ea519c5bf146528fe52e8a3f0ac22982566c0a9156f114c0a04ab38ba63b3a541c4df157528a65598acd150628a42248eea94ff29fc55b8ab909aa2b0255bc4ef09c62f4253fc4f509b6139c55b4a5f893212746af4a338b8a12d2518c55b1cb927163cd87d093870a94186902c93830694249817c932f06146d04799854a0a9c03e841d0f311d1e35082b5063e1d1c85849938c2618e444dcb9f053d21fe0ce821d03710c96273855886430c240b5814484bf0c9412f832090d321a46f0862f1c3d21a631886331c69211e51c8b2f08962c4a421c5d51dda3f223cfc31f1d8e3f22291c5230f3e211c10c885c8f3f08a410a889a8a4721fc421821f10d113de27b8b0f1466112c58e44f789ee28c42228a3c89ef111c2248b1481f3040407c8d0c8387070c27b4441852e148a20bc07d1f890f062f0844082630bf41e0407f882e01fa03dc1311a2d008e011807a8f1f0a2c74f451d81621e3a056c0ad1f59127e24f851c8f33011c7d441ff80a2049c20c838703fe3ffa25cc4471bb90f0e25c83f30cee3ce41e18f5c8f232d1402b8a5e898b009c26244f789ee37823c7c45117911e1e0e38d408efb3e2c04c47618ada0c5433d475584fa1152375c1bf038e3702374cce11c26019463c46e58626082a32ed11f1b7513ce34c84f28caf38241f18d0889e713cc72046478932127462542a3883a0a8a31fc47b1d15164e01090de8b0f069424984cc8b0b001483145438496043437d87208a471b3428386068a4313d47e4451981560d9c7d684cd0062069400a44a9852e17943678608892305b46738349060e08fa234c16d052a42d222ac2491fba06da220c27f01160932219c4890f0d10b67b88576881b03cc0828c8c880f286450a868f13f90ac64c98997080e270415889c2880f0b0c15b89c4880731a460680f1183d0ffe23584671c6d0fee0338f9a87a30f44536821714fd0f4610e822715a90f1671e846f1c610c4e741831300b50f0630a829c87670e943298fe2875b179c30443a386160c14313437f800a0f1a1acc40f087d0d5e2a684b4854701f415180e0866717cc2e542ed9fba0922174c393087d093e22087611fbd090e1488f5683ff3e8423141f1878a3f320e4c5870f1e11a20ccc28b03650626268837c8277126c016413990da061443d40c98156100a002c00503a6366c064900b1bdd032601080c9026f0dc401b40c981920014884812c819303246f6412d803a164a069c47108ce30da002c00518a503260028fc118a5013682a803a807b31ac0748c38805b2c7c53784e3164100a60768d44800b3dec0028f2f00520df401090fb1efa07ec7ba40298b5200142068f3a803333b4079810b19e1001682d8071031207ec7978005037a00640648455007a01341e2802908aa3cec805837d019a43740169036809b0f1401481bd1e76402c70390ed06fa0a440cc802d8a7e151c016403d803200140de81890192115479d81ff03f63cbc01e837d0f7202a40968276807b06f406484551e7607fc0fd8021201601141be834f07821ee40548e07028209dc14881991d0214fc2a3836f07fe0e8a00cc005039206f40c481ff03f63cbc6b6802120160eb401e877d00320f1402d8137009a3cc466c848507d61b944f3404d80420f1402d81370efa402c022865d081e0e941be834f0746148429184cb05560dbc22883fb086e0fb42fa90d306660ba200ccd69009a07240de801901a6120c1e88d651e621b941ab87510e9e012c73d8763085a0dfc6c840d39ad201341d981f0809b16142ca8d94807b00140e481bd0b52090c199803d0886346201ec005039206f42d482430666402c1d6818903fe07ec6b68483007a)) (q (ReplayFast.packedGroup 6 0x8ec74a90ab1bc601647ac82bd15ae28d4068805719392ac658b8b67145627ea553cb79164628ac5064aa38616368a536d0ab1d2a05dc5e44a59852224f411d802d032a05dc6d1832d019924f642c8861005e00b4148823f031a064483284e90ce624f40d58a6d2172296454fc167154529660178861005a216411f8191052219cc0c6906509d224f40d58a6d2172296412d4a6d90ae13d449a4a59805a09542e1802f10c2216411f81911292063483284e90ce624f40cd817f04263ecc548816d0682090c6358a6d051613d40d88bab178229645e18703179a40d2536cab9154e2ac435284251c6d252650384f5130924f601684d10522368c1968031019a233604a817921720d3c266485990c200b414883070472250433985f304b6025442c885d834e368a42cc8cd10b2136c42e885f1f4d216642d88591715233627a84e3127e24f45c54861919a08e44a088610ce5250618381a91b45218601688cd0472134414885f304b6025453689f3006225044a484df10c2218c7d349499292252c7d349419282250c7d34a6d84023a024f9caa109ba2f7c2728ac8919b00bc01684d101ae0a444f9823f14da17cc12d8095153e23344678a971f4e00c45a884e5157a2dea54fc29101ae00b401789f314da17cc12d8095153e220c53a888515663e9a561cba102792afe184832d1eb242b255ec48b0c462aee73f859f09592ace26880250062009c57f8eb509ca2c9254fc29101ae00b401789f314da17cc12d809503a62acc0188a9e956728ac40f881d1f4d2a7e0e984d1006e00940138eb5145629be4f0898b09ca2842536cb7514da2c824f9c02f005a06340c881d50476419449b8a0909d22f644f9802f01ae2dd41488ee317b60b046f0858d1bc60d040664a6d83a62824515c2bd0096314206cc23906160cbc536402f945603640168a6f031a08ec3cc802f13e700c485c4799892e27cc3cc402f805e2a4614880cc94ff01ac5ff407f84721b44242848306fa3d1403f83bd1f1e118c2d78519220d29be0168497032a05dc0178e952156339c18384971e6a01640e9876494db15ec2d747658eca297e615806b17e528ae24b802d09d208ec491cf35006d191e3238923180603dc608492381de3b9a323c1050031165609d8e68805f00b41968497005e08ec215446f92fe13bc4f0442b9b4604ee0bb8194805f059c19680d9092e00b406b82910ce6368c0bb81ab005e0e441c98623002a037c06ac25b0b86020a017c02d092e19cc1968da3035208fc0ea81bd0356059c68c817709d20dc47d981d3068205b406c84d105220314674825b1dc6090c2e185bf0b8219ec264802f06ce020c06a842b027625a42378e4d1c8e2fac693446f8b2a101a215c4991bc104ee09d901f07f6126463e43fb821230540e48c128277447460b8c8117d6322a06cc497005a3ecc14880010016010c1c7839f01b206540ea8235047619cc09d825b1dc616fc21f90af02da0cb41a0811d1b4633a433d89231bc64474640413b87420e7c1c78397005a13447d9829104aa03148578439087e1b24673865f04e217146d284ca805b419401640d9903a13bc3f9402d852209642e09055012a425483590d909a2035c09d8da31d2a0c24185830701b600b40de80d9099a132c1a789c121720da4274859f009e3f5454f8647156503660de804f01b20fec5b98a0517a62f545eb82bd0d0a378a1fdc3fb09c62a444c28a81157a2afc30982bd0342158c21543fb96ea2f7455d8a0916862f6c30982bd0ac6067c21540d987f6378c06c84d909aa262c54b8a2b0096034460f40d981b213bc5628685158d03665088ac30096060c621402da0aa025418480db065a0c1c14882590b82425483590d909a23ecc01684cd09960d3c3df80d909d20da44e090b881b30d3c11d859f009e270485c836901b22c8453784f915f50366268864714be018c56f402d865a1344339823b009e00b406c846f14da378424d8b0f1886039c69b4a6da07a3d02237c9a509aa268209dc29104e23d4482a829121b241ac04a8fb301ae425412c85c114fe188c339823b009e09c409d8c6708de036653684d509de0362536cb2d134a0b04577446f847632cc0b6843b0682378c536846f1c3d29b653684ef163132ce11d84d119ce1b442d5843b1bc2126c5878daf188604045e84c6787f63f543e085ab19cd306650884d913152dde4e589d10d1e27521fdc3fb057e0b4c4be84ef13a10fee1fd82bd131a13bc50d43fb96fa136454c413b8ce608e411d813b02ce016401683fb15672a0c16982bd16ed0fee01683fb18cd04ee339823b19ce1b442d5843b000a2e845598de11faa04ec6594ba19f9e036a559cc191507282c4e682bf133d188e0d2862294ff004c0038a7f035a08e43394a7f8026001c1a784d1035233a426449f389de139c42f479990c6252c275893681af0a4418280d719f20962339ca7f1cb62f645418bd28cdb10a421389008c4706ac85c45418206072c31a853a81af0c141488f5101ad07ee0cc85cf156503664c38a7105a62b1206bc1fb1d760a4418282a704ee27cc1a18799054a035c2df825b005e066c31185c51f423ca406c8ce717423ecc85c81ad07220e2421f866d0aee33642a0466d847616b42d2904d03291506148834307121e941c8825b04263ecc2bb84c91ed2150433686729567) (ReplayFast.packedGroup 6 0x120c248850e82333ecc8638291019a035c148809500a22afc3778da2808f035c14885ef21263b8c0ea8095008e34c4070841d0cc9011e148909303a6063402381d503223b8c2f780091f6642b421c81190732186c7a2865f092a12463118e94808f3b8c004800100621b2485c90ab19ce0e441cc90610616009623184828013000401680d71f660a440228009072e010c023838f073e009411d849102da00bc857803d087e17bc84990670d9206440ea8ce70906143c32f830b08c6171c6354491804a0e7c1c7804700863ecc1488439215a0d04248909303aa40fa248c04700860e7c1c78fb3087242b408e80c5008e010c3238d0d1a8a03b46344025873e0e3c0238043008a035c7d98025087e1ffc856816d023a418c634402585223ecc000839f071e011c021802d21263b8c012816d0d9200f484385090921009621c80c5215900060128001006d0ece0ce8384839f06740cc828b0ba63b32012c7a905220ecc12d809501ae009412c802d1f6624f40e748d18d9a1e820e7c23b0472074c1098005006e00bc79a8f590882271c2d48a5f039e234407980ff1de1073e0e78cc8938f35a462b8063198d24f614883b310d123464cd89a50ba6076a3d4c3b30522096c0628291076609640e980050e5b1ea458f43b3804a08ec06b8fb30b8617bc2f9872d11a2025402780c5000a389c01b802f06162afc01383b31976279441046ef9eb203840b386ef005d0ece1d9853e91a308ec468472d8be6009411d872d11a3248c82a472d8be63ecc2f485ef0b8217340128239047600b410980d704aa34c4748903d087605b43688ce704e21cb401e85a30a26414c267472d94e2076c1d98fd489e70e3485243b395060d543e041db934a26447728978804b00b406b8fb3076617342f785e90be6009482a81db1a623a44279872d13be27ac1aa8a068f83266c4e482bf13dd1cb620f83cd12fe27844e389e30e5a1e3c34c861320e218da279c43b02da145c01e41db804a41543e089f9004a415404a83b30be617a42f7802d01ae3ecc0ed832f1c4d076e8558ce71eb20c2c468851709e6076c391893c91a30c2c0278abf080e378c29f88d1150529c629f8fd5133127e6012905513cb05b4713832f090921864f2868513c113ce002802f1eb200f4713830710c20cbc4688a09140e13cc5054025806e0a441d98255019a0cb40128da293af090c0b680cc87670ecc1488869818a096a1d9c29104b621a406b8d31012a09640168fb3000a074c01789d7007a0ecc11a8037004e2e74430c005135a25942c2886087670a4412d886904b23ecc4eb83b312460a4412c825b012a12b40bc823f034e381a4ebc29113e6275c28a8941047d27ce3048e750d9e10ea4ebc1911c4e145c197860887670ecc434403d93ae00f461349d793ae351c07f8d3293af03cc0738d7c87670a4412c81d5000a08fc01b8307034e339c1d9821090d30a4412c886919ce0c1c4eb866301ae339c148825b04b2074c55f8f8b060e0c2c01689f3090a101a4f9cf8b047e064428b8e4093bb0a2c053844b0ed107ee4ee82bf13a226ac0fd897c93bb25e44c889a503f706740fd49d9942e286c3468a1e880f101c4ec869f0d0e280a4ecca1b0d4a28024ebc1d5047d14962928576929f275c4f1842313b10dae1b583de8e471c8c6be8d4701d63882391c7231a6603dc6c6493d9c06101c2c88e0091a30d541e689ea90d30a441978e2704b5218602b8bfc90b33b2c0cc4723820603a46a9402d89a2182c01646ef87263eba29fc9e3138e0afc4cc44dd93e62a8426e84e109f22b02263c4c70a3e0efc551857681b30364253898709b62622253c4f5203103664c58a1509be284203fc55521fa3e52017c309158500b601684d101ae3ecc148893d005e17cc12d81d300fe036425390ab1eb2234429f8545018a42b46f88723052217cc12d809506fa00c41a78b8a8a7f3ecc49e802f0be601fc06c84a711a2218429f90ab005a074c148825b01ae216411d86ef154621a2468c43b129e17142098ff7087121a67ac866310d2378c7228e3718ee353c07b89f890d337644348acf09c6284c59382bd16f9208622e89691bb91bbe1388f510ddd14fe2f9829104b61344062853e8fff1ffc44388d1057a208229fc48b19ce09c455d44a7805e17cc49e84d10b563af419780d9005a216401886ef1b45123625384e109f2261a06cc02d005e074c06b893d0476218426880d9091600dc0d580270999036606c84e109f229c44c38a2b1525036606c848d1456129e4bf84e313b912365a784e31515036653384e315f901fe016802f0be60a4412d809501ae24f47d9807f0da205b4673827109a2009c75a80d90802171c2e483db129e121421f85470959036618586d109a20364256853f0a8a0f7c7a2848481b31b4426885c5091a129c32f80d914b30e1c1c98a35887e12121efc3df0c4e172a1dec545095901fe368816d19ce0c2c85582910be6096c04a84d11f6600dc2428483081e0df41a783bd1716118c1c783a106ce10fc2a280d8805f035c0168859127a08ec430802f09a23ecc8328f35001e296412a819502f2074c009817715462a9c51a816d0da242ac03f8036946b08ec558868f146a27345758e95009631da51ac68f09a2185451a8985136a27a414584e30ba617f450287ab09623be42ad8ff2946b)))) (q (q (ReplayFast.packedGroup 6 0x108c1e983e48c371fc4319895d20d6067410e8ecf12e50c960078da31e3a07247b0829101d20c241778aa30c3626f44df868300a2013c7e589b5022a110c197907b0da21b3c3e789b913761ebc192461b81d2003c807800103920354028804f07120a447e58f611f66079c319886f0c35276e50089750892287a4ecca1b12ea26344fb8bf713dd1ffe4e587ff140112362468a6e8e4713441488da301d20c240e480011ec2182c39190d9201e27644da896d130a21be10e886e93b3134456f89c109de25ec02b895c938325cc02b89ba904320842788f8c9043282427c89848e47134432e860b05223ecc02180e91546035c0278fcb031a19ac018861b010213e42788a088cbb3c745484633808600c400a818d009d186e4c0898506aa25fa007cda30612035c007839d01bd003e6d1830901ae003c1c580de88df11bc0368075195511be6bb806b199d10566ba806d1951003e6d1830901ae036c001800f006d0ea60b6911a85d317e43e48926810311bc4ed400f8392035c6d1830901be0e4c06d800300c20a447ac825b0be617a40409055082a3b8c7ff80e9154600041b88e55001e07842ab81bd019a0c240b68331104225a437480290c66286c3d48a0081e727fc4fd84ef1305003e06b8da3061200041488f5904b617cc02881eb001d03a66d1830901ae0a44079816d01d23d6406640e981e605b4174838d00a203a2174c291000203cc0b683490da21b2407482e9009e3f2c1d48e9113810ea61d4854e85d303cc0b680e9009e0004079816d01d23a4417482911f963ecc06b8001154603cc0b683490da21b2407480430d9e063439180310cd60332174c52903cd042e1c382e881e7368c18480d70216186c7ac865d01d327644ee80e901e630aa4eecc1b01fe34a24eccc511a7e039c6b049c19382378408180f71a69275e8758d80938f271c21284271759271e5d28429178927066f08d8f01d23552335c255012a42e40bc8399073641841ef465d8086035c6d183090c363d64000810b069207245518fb305223a44028804f070e0e241c68fcb00be197484986c7031a15dc33590b88e4713a428b87228cd739d4018802709d23d0c391465d8cba24f433580f7192a01b4695493d829a0574527842914ad197642e814d02ba291452b82c10cba372242ecd7300da329a335cdc900da328a30dc10b1521090e12190551ffe0cbc06a801900a6063400a83910732117a085cda30612072400080d7018a090c0858051070e0e2c02f80df083b1074248861b0cbb01b4669461b80da326a248cdc91a1603bc6a1441d883a01b46e4810901ee33aa20ecc9b192203c464b410b8486100c06d80df00060e4c7c38105083a042c0838cf51b911076604810918a1041662a841d00ca37240828d0a883b324c0828cd287ff3724685810518c10fee5e28a57179e2ea45e58bbf09de27721d5caa508522ad2197c3870716117a104cc251bb907261838da282fb08247d2820a82ef0a4482a8259217217040be402d82ce0c240a04009860e2172000c0010062002430d8389071e0a4485c802d04b2074c0bb8277065a0722016c61b071e0e2400490b902ea0a441fd80d5171600041b8802d048a17a412a832f0752013c0de823b1382143c32e8da0865f002412a83fb01aa0a4430d832f1f6617bc21d85e9071e0e2485c8b8b005a2704335850f0b520eaa06ac291012a03521e2c3ff078900be0b3802e865f1244368832f0c360e241c7829102da033404a841d09221b3c368861b07120e3c1488001006205b40668095171642e40ba8371005a09140de818d1d2a188c2878da10cd60ea432ec65d031512460b684851d220722203c40709211ffe15f899c8f531a3c50f47918d0a280a377c7fb033a1fd2335c58518ad191e4ec86990d0a286230dc00900a203140e4459580ae3302004c3fb0522096c2e180830be617a40008ee320aa002401682131f6600c4066832d0b2a39a40c6819b1a2e1256832801487f7035c1fd805103a60e2c7d5905487f7035c1fd80951eb2059c002802e87f70a441fd80cc880f01ac2034491800a16145fe44079956019c61c43fb8522096c2f985e90b7e170c771800900020dc406b816d065a059c1a08eab1ffe19f40078e55037a08ec4b484071c8e00a66418d7f1a4d002606b8291001200a41fd905504b629b42f9800e805300240278028883b0a446d18e3f047d100e1218018805300a408c83fb818a00241d3c04f039300142c28a5e832330040358c3c82330a444eb400f9eb2036c0079054805300a4856403d87120e6421c4009801205b408c803d018a090a08cc1d3018a415201ec0d700020dc411a823b00120cb40b38341007a00a606280198c8e046400c8107005104663238402807b06f475580df1eb23ffc1c9838b073a187c82a805f00a215dc0ea9063007a04640848de31bc20724636411997f631fc63c8c8118fa16443358790807b303460883fb182d002606b8291007a0e2c00480e1008f02540664009807a0e341c4838704760024000802d0522011c856872303a6415486c825920d6170428786231382369485c8369099d011e01e838900120e9c1d28001052200c406690b9031a07b201ecfb3008e046402890ad087e0e64023811904760024000802d1f660a4421d840f0062033402890b9012a00f40c68b8b20d6) (q (ReplayFast.packedGroup 6 0x3340b68331078a03ca0bcc115002e134400780d503922a8c06b8fb30062095433581790026161c258851906ca149208ac01701d2072400085ef0c6604541e480f320ca07246d180e9001e035400b85ef0522424c77180010c6604541e484e901b213441848aa3006205e402c88cd018a004c10385191292117427384ef14510f2626880d91d6a122c26584c71d7904560008ee30d8e110200bc0e900023ecc14880170bde18cc1e481150e461b1c33c89e70ba627fa33cc4150ba60a8220ac3cf13d50f263618608822b000400b863301d2368c18481c91546035c08a87231e3a1b1c3418291212617bc7d987bf07920f6e010805887930bbc237905307921e4420a832f08ba10042e385c907b619e421c84cf0cca12ac28747bf8a221efc829846e8fa315847f943c993960f24501479182aa258c17489768e47000400b84411dc518ce0b686c90691045607480171dc600044ff81150d0611060628348822b03a46d183091546035c0e48017000204546eb86c705430f3c50a411593a225cc50e8449022a26ea0fdc4490c65005e7d980d71546368c18480e9052207ec7e582a10882005c1f2c9cd12da28344f48a0913f611243e482e8802f110415080e91b460c2455180d71f661c8c00b8b77011e0f943c889fe8f53279c34d89ec8e4717442ee89ec8c6717e417487ab13a63be483d418d931e11244ae4115843a263c174898a802f110406b8aa30392368c074811503f60a840008017031a03140f783490da6169c63980711b09023e0478a1e802f003c08a8fb3054210ec0fd81bd01d2368c14880b5048a03341988016811f276c50082e91435005e6a78c771a3638dc03c8017011e3c8a0c6cfb3031a419433580c5004e0d24369818d05223f2c18485110c66117471c85a703d518ce1848fb3197603242e483db1dc2164c33c866b099e00c4289846e8a23110c064896888830a8414881fb1f9604540748da306122a8c00080d71f6617a4835825b031a182478e86cd0c16414c28880c912d21102288c3091dc211743358cbb006217241ed902f0a21110621d84411b1631e40378e128883110433580310dc6253a220c809101d0a8614881fb1f9603a46d1830905de0724551800101ae3ecc0b683a906921a0c3678441054226bc4b089bf137626d44dc85dd12f6429c3d58ef920f63fa4221844b0ab615744d889b71caa03242e483670a2e132a150c2911f660bbc7e584410c6627344b68a0d13d228243e482a1130918ce1488fb305de3f2c22085d70c6628544e7897114322624150c613033a0a2c85387ab0e623be4392907b02360a82319c2911f660bbc7e584410bae18cc50e898f033a0a2c853821f1dbd18ce29685611e261f443cd82230b3111064e98a1f137a27bc5058a17143618542ee85610cde1f3c3d790a7131907ee08a80e91b460c240e48aa30002035c0fd84970c661c8c22087a902da0ea41a485510d061ffc4d38a170a5e374a3ffc7c10a66070c63247c19352268c2b08f130a5a27142cc47a99f661f042ee849708761ffc3d484231b991ea614889d3143e276c4d382e9143617a46278dd1038635342a8444181ae0724074811500022a8c0fd86330e46085c22042e98d1e0ba2220c0e903921102319c4971f6618cc3d489a7133626a44ca89a50c261a146f1852b0f7a399c85889748f5327742a8886f07521ea24eecdc91e7e3782437c5a71bbd1ea66e48de3042e26fc4dd868f136518ce6e48497052217a42208f3f1bc2154436686088883264410e897883f7045407481c91546000406b81fb1b921ea42f4906b10de1104319899112f2087c4d147a99b923ecc14887a910df26d410b899e8f53436430d86339e7e37842558dde8c37269c4cd89a9132a26944bc85d90d0a14ac3d590a683f703a46d18aa301ae3ecc54187c103f605b4198843b0ffe3e2c319861b0f5237c20fdc0d7052243640748001069207ec36787ff0cba0f2c29f465d8a16182a0fdc001069205fc7d980d701d21f046d1830905de072455187c903f518ce4e88a1b057e26920fdc6830e4619740fd8a1b131a18cc4d341fb8d0607ec437895f135225e4224821f12eb3ccc4ce486f857e08544be4723935626f415f89908cbb197439189ab057e26f23e4c5d30bb2286a391c65d0e46274415f8a1a8e4717e431987ab12fa263c77c89268cbb269c4d489a520f61f242fc4633842a0eca08ace9102290f2630a83c8825f0a2c85b411581d2368c17781c915463ecc148812f0bde424c0f086630cca1a0c36486c30d8e183c08a83c9940626cc4f389ff13fa260c2e985611c0a0c9627a90a6822b04bc148909303c2198c36386c91b463c7400780e9061207245518051070e0cbc02f8115079e25c2103c9731382055464f412f81d2368c18481c915460004192834902da3ecc09789e7135e27bc4f886891bae08744c0412f869205b41e48f8b040e286c50f89bd1402276c34780571c7a04bc66f42079f16186c50189b313fe015c3428dd719be088c103900f0b6627f230dc4231c6e0f9634d868914390f264bb897512d61a242118e36864b003c06a80e91b460c2417781c9154600047d986830cba0214391832512ce25844ba85d90c3625941f285f912e61b343678971079225aa1f2c5d912ee1eac3d68ef90ece3c4c83d897108860ea44b4896b1caa) (ReplayFast.packedGroup 6 0xd0c0b3816d0292035c21481a716da292454b811504622dfc35d81e11709069e00b8429052200040078271068a1a0c1a1816702da052406b81a7151e28940f08a9b0d760f3c54a41e18c2211241818dfe834f10a41488001001e09c41a286830686059c0b681490336035c0f08215118a230c08a8227046208745748b6b16663f2c35d8941034e068c5b38b7116d242e427790a90606096c3d585c30f0a3be4121904120f60d74225840516c1045608a80cf018a124210ac0d700020a440078271068a0d0c0a4816d02ce10a40f08683025e1eac3da8bcd0ef640d423a8443089238241488001001e09c41a2834302ce035c0fdc3cf00da085435d81fb16c508565b281fb81921ee466b41e18d06291409787b50ef611d41e78443148e1aec52684451486032470487b9031f01b466b40db811e0a44000800f04e20d0c0b68fb30876005c06d84290582387a082c2fb1df5036e04782910002003c13883450d060d0c0b3816d0336036c5e58ab5125a295c49585d305160bec0828623178e138c85387ab0f661e143928709014e2efc0c7825902fe06da0c7c5c30be610045e2835d20810416145829120aa096c0bf85f3178a13bc85487b30e1206da06dc017011e0004148800f04e20d0c06280d700020a4400782710686059c0b68fb30876415406d840303c20f1c20e40db884a036c06f800307260e2c02d8051020904566a18f5901be0ffc1c58050811f005c1488001001e09c41a286830686059c0b680d71f66023c5d48bb916ba295455680d1022a0af45858fcb175a42a43d58ef920de2ef435d83cf176904563418dc904622ed435d8bbd20de3d547f6408f852200040078271068605b47d9843b002e0d14341816701ae023c5528ba7149e2d4c2e782fb01a20b04309829f1b921cd439d82270f5e1f1c58390a901d23f2c4e3408f802e0a44000800f04e20d14341834302ce035c7d98427011e294c5ad82fb01a20b04309829f1a8a1cec7ac87c704b61734074408f802e109c1488001001e09c41a286830686059c06b8fb30b9e023c145811509de138c0c780e903931f0c3d785fc831f3ecc14888c1117e2d545ab85f30c46096a08ac5cf084e1a0c0b390a70f561eb477c879501d2290408a86bb16be0636224830320f5045634184270b9e429c3d6879501d20f3c5ac40e9858242ca047ca27151a0bec06882c10c26226c8594017852200040078271068a1a0c1a1816702da035c7d9801701d2023c08a89c912ce279c4f689810b9e429c3d58ef920de27c435d8414822b0a44000800f04e20d0c0b68fb3011e18a421d80e9002e0d1434181670336035c3e481150d76063c0c682a1084617e43db83cf03920a2c4c441c988860f3c4e789712086111c08d89f51d72036c6a5418f833627fc4fe8983064a08c41458ede831b18a43e486830292108c15085f90ef211d208ac6290f921a0c369811512c627544e589d1060607ea08ac6290f920524309811512d627fc501898305f60a2c85387ab0f663be438486711fd2156c28887b9041a21fc4d94115884604544b98a1d08921ddc83741198ef611d208ac4230c2618a43e48fb3087617e43d587ad0f6a1edc3ca877b1cce18dc23a82bf0a52110c4b4818d07960a2c08a89772086395408d85c30b920f7482f8d4a822b25a42218ef90c2618a47d9829105fa11247f4895f12ca156c7e585b11caa0f944b783d309121b82047c0e9002e0a44000800f04e20d0c0b3816d068a035c7d981150232274c4f78a170f921aec04741198d661b1c4f58a15139e25c44fe8a190ba6112417441158002003c1488271068605b406a83cf140103a61488001001e09c41a180818bd221a200bc4d10c16005c1488001001e09c41a1816702da3ecc0bc894119da020406ac0c51dc50206079843b04aa063c4bd898d12ba2604211805719ad005e1488001001e09c41a185f310d1003e00b84d10c16005c268800f01aa03a46d1830903922a8c0008fb30522045408c8387071e0e241c68081171601840bc82150aee0ea421d80f3065e09540c7897b131a25744c0818d0846015c67042158522132c25885c12172096a040c2911f66035c55180e9001e035400b811502320e3c1c4838b071a0d9410a8031010108561488fb301ae2a8c074800f01aa005c08a800102320e3c1c4838b071a0d940e48fcb006225fc29f89ad133208546e4436589a20dc4410848d0be62e2c75a848b06d50cc6409849482ef201440380148233045400b80e91b460c240e480011f6604641d4843b02ee208407980810062016412a818f12f626344ae89810d36108c02b815519ca3c74653418f89de282c4da896d13d2108c02b818e84ab27b450d89bb1382262c211818f843a332a0bcc179183228220bcc179130a13544c3417989c613bc5024177801e04547d98119002e134406a80e91546035c148817702f2095401882910be6096c86c818f1f6619aa12ac81d102a1fca103c39120ad05e62f98eb5091639fc1a7836906ce159c5c5839f07bd05de14885f304b63f2c0008115002e1344074848d1d7a39fc7f184408233005c07481c9023217cc1e4411981d2005c06c84d1052213a4832811904b2170401884cd069e05da08cc0e9002e419427480d909a2368c18481c915460a440bc825b0232170426584cd077e0d9c2bb839d08c6))) (q (q (ReplayFast.packedGroup 6 0x2632014c0c50062084c1b883d1073e2f4404180df1ffe395430f84f70052036c1ee83a087a3084c03983c719ed0a8e15183d107a60f7453b821d15b50f7634d8689165d0f4e672806519010efe10980d3004a000417082d505c60ab4148834b00620bbc184830b060e013c02c808f077d0e76375839c811f085c1138a8914fa288c4bd8a87150229ec54285dd0d0a14cc04743bf80d21214151cbd1077e0f42034c069186a019465340d3804a017400082910672033404a803101a60a8a1cecc7d03823122151c2e1009e094c128832b066e0ce416a82e3073a0f241508bd1073e047408080f502f634ac7d582a31f090f2662f8c41073e070463a43ab8756260a1cfcbd1023a0e7c1dfc42707431094585439f87a221e47fd439d809e0da41c6cc6106df01d461a436980e201cc6b940d380020b841488339019a013c128809506560cdc341802500ba0b5417182ad0d7a1b441b7835d0ce60dec1c6839307323fec6d08e8317420114069836918c50e3600082e305c20dec14880cd06de09441ae8673009e094c04a802500ba0b541568fab008a0e34009836b06d2365c4c889a70f82267a1b4cda10c361e1c1b4438d82f2189c793801486f73c34784852286bb0004129809505c20b5417189411b46069406a81790c4e3c9c1ae436f8002094c04a82e105aa0b8c28789411b4613040d280d502f20f7c830835d8c460ba62918f0c82f30e8482740d5873e0e6400a402580020b54171829101aa05b40fd84f304aa00941ae83990822104c2078e551d320dbc04a825313e60ba436885170062143c00a849302f10ba606a816d05d20d721b7c0d506cf05b4548435d81aa05b400082d505220d747d580cc86bb000417180d502da07ec21f838904aa042c148836708ee033404a813d06ba0186010836b00c10d7600080d502da0b847b18764827b0c241ae813c86d70c1c7fd436780020b8c06a816d03f6009412a810b09e60a4406684830d7a0cac023c00104a6025416a82e3052205ec26280c907bd009606a816d0522011c012436586120c841aec00506950096148800105c603540b681fb04aa0094830860b00ba0d941ae80c90906009c368832b1ff600546d18f7d034a19cc237435d82da11dc228834b0b6e0c1c2c9846f06ba19cc1b3837c86d3070464243658522000417180d502da07ec12a802520c211a43058ffd05c23d8c08584f300ba0cdc19380051b463d443118ffb0af616bc3398368804b000406a816d004a0c2c55182e303f60954085836486d3418c62b436585223d440668e2706fa0d3c311836e804b000406a816d0522009412980cc86bb16dc274402580020b8c06a816d03f6095408584f305aa0a440bc817b06120cac01282e9881e120a150c7871b2d05ee1a98da31ea205ec00a4255871e0e7c21f41799e8a0f7a06ac00105c610ec80e82e1027600040bc800105c607ec21d40459d7e011461381011a65017600082e305c201740bc855101aa1b440fd8e3b090907ee14880970199078612880cc80df0784032806f195501160228ebe81a7034c0f0cd7700c6333a06ac00103c60b8c170805d1546368c184830706560c9c0f080971c76436c02f80d5078a0f4478541e18522000402e80cd02f30ca4734405d80020b8409d800105c20b8c2a8805d03c616a419a8005080e0174002800105c2407471d82d505c615440f185a911a20cd419b90e503f6035c12a80950c463eac017848502f223fc0f0821484ab0a4402e8001066a033210acc3500d62fea069c1bf0c35011607580f5187100ae0158044811f03444c9405d80020b8402e813b2039017600082e305c2154404788d103c60a44138808105aa38ec069805d0b3a147c1a5855702ce03141c580df042a09546a58cef020e045212ac2551a962f4417483e319dd09564c58a1b134a27b44ff82270846350a10ac5510b3a085415089ff078a09542b680d4854308541508bd105d20f8c7858073181d0ba64f389ef13021a6c1138dd6854333dc0398f0a842b085412180ed19ed090e60880731a15085607a80f1181507ee1c783a10aad0116138804481cf362c63c80e71aa10456607890b18e1034e00082e104e20a441718551011e16d406980f39c4e0332069c27105223d4406940d787120e6c2ab40d380020b8409d829105c6154404785b51dfe38ec46881e304e2020486d82d5019a0df404a834f01a600bc022c0451ff63a0a069d0db01ae03542378115034e078406980f283c3271c49e849d1851069e038807300ce328208ac85d00d201c4630408f8002078c14882e305c21544138808121b6169c2cd834b02ce04ec80e8e3b01ae3d4401b837b018a0dc465e825d0b8616fc65d867b01aa023c374851109ee012c67b408f878a036c5e8800f12d2260c0c1808e81b70eac1fd8429160e089c84c40d78056016a06ad0db065e438c22f408f9b8e37146df90451a0901a6037806917f502060b686d10695005e00b8427084a29542ca8b3e802f005c59d8595149d005e2148a570b2a2d02007ca0b13d2108c4fd4001852200040078271068603541488001001e09c41a18081052200040078271068605b47d9843b002e0d1434181670292035c04780db034e2dbc5c18a4b1532109409781150f561ed45e6877b206a11d4221844903f5069e00b82910002003c13883450d06) (ReplayFast.packedGroup 6 0x15741ae839f168e25045f1435d80020b8c5628941150d082e3988ef90755033e08d80470d7a1b44341816d03f60da400082d505c60ab41ae820b0f561cc477c80cf08522fa41d58b80819f2edc5ac86151fda249c08280cf088600b4528435d97ce10a45d9420b8236011c368800102da07ec171820b155610a4565420b80020b8c0b681fb0da2082c08d80470d7a0cac19b86830522033485384f909c60d742148b91073a2eba1aec6bd0da2000419583370d0605b40fd82e3073e2ed2105c5d30b9e2ed208dc6bd0da20004195868302da07ec1b482e105aa0b8c1568291077e0f4c40c8a191036046c4dc85790ac6283c6d186230199046e00082ad0d060cdc19586d105c60b54170836902da07ec35e83bf07a6285450c8a170c26046c3d585cf1282262425390a682370bf43988ef906ba3fb4493866f1372033c221855b005a082c4b8819b02362624145872487a7000415682e305aa0b841b4816d03f61a0c36886bd077e0f4c4d289a71352173c30982fd07be1eac77c866f1e2615744c8894113410f7e4d2832512f10f4e1e98001055a0b8c16a82e106d205b40fd86830da21af41df83e5143e0fec3d583df13190fee30a82fd0e623be41ae866f137a15744a08a1287cb184c29886390f92173c4f643d380020ab417182d505c20da40b681fb0d061b4435e83bf0f861ef43e287af0e621e6c1e983db07be184c3c7835d1376250406c83dc87bf1af4368800106560cdc341816d03f60da41718a1b073e27ba1eec2290f1e14c45088a1d0aba16621edc9a50f1e269a1e9c7bd0e62000415682e305aa0b841b4816d03f61a0c36886bd02620efe4ca89cf13a627544e489d10a6218443e486390f861ebc3c7897c826304c44c7435d85f20a720d5cda303560d7406641f7845213d4145839f0f561ecc387870903ee2cdc4a08b7d0603067c0dc41f7845215840ce830103ed0eae00082e3055a0bf430a81051fda249c33780cf088600b451f8a5d1282157452d439f80020b8c14885d3064a429c27c84e317462f84066839d80620d72085c6150e623be40828fed124e042c52a436f9fda249c085c0cf088600b2023c16d0522011c066406f8bb201ba023c00105c2013c1b780010d7a1b44195816d03f60b8417184f308ee106c00082e304aa042c2798251012a003c2f9829102f63d1402384ae86df0e740b6836e80ff418403f436f80e60dba1cec001066e37321b4c00f0cba0da20dfcc551b9a06fc6ce4393870e3b64618438d83c612d21c3c1011f6904ee2218e9709ed04d61d58c5482270c1c0048ffa80ff0d4c1c4807f0969039618586b70695024e00d8ec507c6024a06fc51f0859017637a839d184630440728c3480933f4c106400f80020b84007901d0276368c000800f012e0a4419480cc80530e344a7402587160e1c184830b08c5003e012800104a2012402e82e1009e00a4007837f14fe1284845402981be009400082e1009e0944024805d0052003a06fc0c5004900a661d84a11851003e00082e301be003c0b6802505c2013c014809500920b54797802f1eb230cc61080eb12da044c5fc402b9eb23eac017813507260e64015402585220094066439d873a3b0c602439d81fa03ac6014025804a0124014805d00020b84171816d066a037c0278059124607066cb81c11881037e0008049077d0096024802500ba000417082e3152205b406f8059009e31f206fc33505c20b8c02780de871b0e342148425172d0e365c984271719037e63e80df18c904be29587aa80df03a47f5861115e5018e184830707b50126024816d071a00a401280011e5e121419b86d10a2e13a4037404980020b84024802900c62bec1e58b1680c7000417082e3009201641c6802905aa0ab40318af915c62bd45808aff0c26177434d863b0f861ebc0978a6680c7000417082e300920e3416a806306aa01645838b0b15ca2c2434d85d70ab21ebc4cd87c301d1018e27684f114e901261c6802900020b541718049001e012c4a7835513de27244f687a909da428c8388558809300a4012805d073e0124012805d00020b840318923073a36a2031c02500020b8419a8005124635740318cb687a3184c0828b9f01d10f2602c899d134e26a43448e46871b00a41b4c5e900020a443048339065603ca014c02500ba000417082e3052200a42f4860906720cdc19586cf019a02541288031009e0e34150805906d10e3602783c907190e860c18da085470f1c66840d395b22504592408fa23e36aa014c08f01a6009400082e105c600a41518058805300a40128e09074200041dfc2e1009e009462a43ab9b3a0e7e0e68df6811f034c014839f011e00946e6800105c200940698029073e023c19a8005009e08541d0c05d1ef50e7e01282a382da1212047c05d00020b8416a82e30522023c066809504a2013c06d8d97000a00bc00781831ef631746148c4b0c5e11cc49e8a00801f271c007408f80020b840278001066a01746cb832905c210aa02ccbd100b20e8458d40598852109c583402980020efc194816702da084c069802505c20b5417182ad0062013c014813b02fa2a8c02c82a3042e089c0478a2305f629ea014c00105c20efc02780c50652059c0b680d3004a017416a82e3052209742e18029073a037e11380db81b60eac21384231301036e5568ab5084a)) (q (ReplayFast.packedGroup 6 0xa4410b8061143627444c582f91d3a067439b871503ea01544e08309005e0d2c00180eb006d018602f829100020b8c16a82e106d205b40fd8047042e033c08d8061009e03ac1a580631e1503ae000829102da03341288095008e07ec00785f305c20b8c193823f0a12121412a80ea80c3085c0b682ad00c2375c19380f28237033c00082e306d205b40fd810b00be0b54170800f008e085c156898d12fa04c44c786130e761a142bc87c71bae156c2b18639047e261c29484fb0b5d033e000816d05220b84023830b069608fc06780f282171f242e789ee819f011c0b681fb001e000417182910235018603089d313de278c50f87c9025e082a030c8610b9e1a144ea820b217a3a7202fc36900020b8402f89a512f20a2c17189a7008e01844d1869907b613d41188dd70f6608fc384894106022682030c00105c2017c4bc87f705c6269c0b681fb13360da44d28047001e17cc148806f13220874067832700c2266428480cd012a0944075c17b096501864d285d300c225e2067ceff1bae1a144d4406f860e08e41a5406189f2076a02fc04700020b54148805f03ee000417182e105aa2bc451d80d1029a000417182e114762224443804702da07ec16a8291019a296404a8f5900c2044c64a805715b5017e037804702da07ec1b4800105c20b541718291019e2ca4441888501d62c4c2348a59012a044c56c8aef005604f451c805f211903ae1b4800105c20a4402382d515de184c07582ad03ee0fcc59782fd108e28e40688105014e1ce437f814d024103ae0b682ad1ffa034c77f8b13147208e405380d105f6041410c8ad8819f033c2ec806f008e05b400082e105aa0a440758aed14ca06ac5798aa301a6042c77f823919da2b4c0a6909083570a2c00085d9055a1a1430881c91fd503ae06785d9085201bc023800105c20b5415682910c2603ac539822914f21a140d58feb0f7a1cc477c836e845305b41568ffd01a63bfc5358a210472029c06882fb020a298c10cc739029a015c37f811e81d7184c2ec8429008e05b40fd800f00020b8417182ad05220a2c07582fb020a1cd439d87af0f8e03a431e86850a52082c10c8aa31ffa066c39480a71622046c57b421982da003c00082e105222cac58180cd04a24142105c28b09f217fa075c5d9008e000417082d5055a0a4408580eb03ef05b409e84851a620332075c0eb1479042e023816d03f6003c00082e105c60a441858aa301a60d2c0cd8a370426042c516811b890a03341288483089a10fc2a39050821713e476740eb8c2605b43428feb0f7a3be449384430905033e023816d03f60da400082e105aa0ab41488a6916122b94145861302162c3434280cf083e046c0828fed145e03ac07a8309187e41241a5411b8e661f3449384430901042e0b681fb00020b541708ae5008e0ab41488aa31ffa034c0cd8b05145e0bec08280a71f71033e0b681fb00020b541708ae50c260da458485cf008e0ab414880e90f7a1cc408280cd145e02541b2813d1e3e00ba037c04702da07ec1b4800105c20b5415682910216033c0378a6916122b943c785cf0d3241c4074406f8522000415682d505c20da40b681fb008e042c067800f0bb201bc1858aa31ffa0d2c0cd821301a6046c34c81ab0f1e0a2c27a87b30f5a1c243b38795036603a40bf8ae71d4e021481541ab94ca0f44510411b80de2a8c0cd85d906d2003c00082e105aa0ab41488a7515de2c4c30983d51472041439a873b0e0e1d6c3e3848701d218f42c6852902363a9c0bf81b4823717cc12884b481a705b4229836480df17641b4800105c20b54156806f15de2cbc34382fd173615842ae80d280df1a6403787c30f7a1ebc3988ef90f1e29e4532861106de0414510410b8afa05b40fd836900020b8416a82e314ee2cb45858af1051613d42e9810b16621a3410587ab0bf5042e00082e302da07ec1708b0b06d22cb42e984f5008e0a441858aa30696066c1098ece819f15f40b6842914d22c24572878f0d32184c3d587311df20414517830906960dbc58684531d4608fa023c0470236042c21480cf0d7a000419583370d0605b40fd836905c20b541568da3033607dc2988219045206ac5468b5b0f1e0a2c27a8ede83570d742e78bbb03563fb45d8873312821f347898b3c86bb184c31c89930f860bf43d78bbb0f1e2aba114c0eb01ea30b40f18d78843308a410c8aaf151a29f44a085790aba2aa20fbca69161a2c24572878f051613d430885cf05fa1eac3d987ad1df21c243ca866f0372160c31c41ab85fa15747f68f551fd1042e000816d03f60b8c0d58aad00020ab4171816d03f61a0c08d81ab05aa2d7435e8bbd02161c0c1b48bb905c22c2c067832b04520a2c27a81b90336368a0d5c0cf0d7a1b44000832b066e1a0c0b6836905c20b5417181ab15e22e0c5c381f7153106ae06786bd0da20004195833702da06ac6d18291019a0004171895912b60b845988291012a188c0898be515a215cc5a4855f045237520d5c0cf0236011c35e86d100020cac19b868302da0ab417e861504161eac1ae866f0f9a1ccc7f680eb01ea06ac00082e10da21af4195833706f605b414880cd0002094404a86bd0da20cac0b681fb001e17cc17082e3052205ec03f838d022615cc61e41ab8d7a1b44000832b066e05b414881aa86bb0da400082e30ac2) (ReplayFast.packedGroup 6 0xa8462c41c393ba070c0e28c4e83830a840e041cd8bce4162076c0ed039a019c0028c98839b03b40398d3c839304946f040f59a2603d467741bf84de09ac0a241ab811a092a0d3c1750aa906960038036834705d40ef80d683170a04421417b8bda0fa20bcc6410c9a3c9a0bac6490cb23c9a048c7511cf61d4c23081090c6a10c41c1853480f301e420583e31ef21d2c3a886f90cce39ec04841638342158c728413d8ba23cb2090c2fb053e048437f873882770c240a24135833a086c0d941318b463d4c862412f8d6e19ea08ec6130209046e109806d078e32b2089c6352229042e2c78d68820f0bd473680da81e70c1436482d9068d03ae14b860681cf0a5c36783ac81bf174c1ea87a281b7176c163824881b3065483540d58bce42fa069c16305ee1a5c05c86711df21bc2063c00105c209d482a80c70e79033e2f4906c819317a4149825c817717442ff40958f061c7a041c0a507aa022c1fb8eb7017501fe2ef8185204e06da034c3410c7d018e21a83e880bf0dcc1da405982d6016a02ac4d9132d007e00f83768063067c22a402b8e1a1edc853402582fe079a007c4270c75002622b8317016219f42e3840480070bfc05187248003000c007800105c60a440048329018a3a9c0128f51087617cc1f6835108220f6421e838f1f4d009600480c507d6000400480c5001e0cd4170804f004a00ac24b80b5048a38246848c5f020e024a012c0010012000c19a82e1009e0b8c06d80251c1100ae00082e1009e000c171822700b200960398c708013000414881e100020024195800f0be60b841718291005241947a8802480530d4c1cd84b3096a169c01740258522003c7538095002a009424785f30965009600782911d4e025400a848f02ea407400180010012408c01283370be6125c17082e3048a00a41b58e6f06e212d47b88e830056016406d8227034e30b40358bf4805706fc034818b1b5100a62848e6e804b0004170804e80130a4400081e1001100861a88389087a0fba00bc00500c60d2a005c00b180a019c647400b80e201ac5f64009801e17cc01284b300020b54170800f0522002c03780251d4e002404a901d00060da417185c906a61714245848f005604f4014830b064e12540188021004e32ec22e8017091a14446fe40178876017c00b81be8053368c7a881ac804b002c00785091cde0a4400082e1074e0d2c03182910002002c1708003074e0d2c1848eff004a0cbc0298764804b0a4400082d5001e3a9c04a800b05c60b84001901d0a120e9c1a5802b06123bfc27d843b0be6009402a8027009e0324014805909ee039a014c50905c610ec0df83930051017e21d80590276039a02ac0d502f2189c7938015072e010c08e836d037e039c064813a804b407401240478c4e3c9a012c43b009e414c28883c9037e036c1138dce80170a440078ea7012a40741b485f300020b841718025064e015400585151b4601fc7a881a5002a05e41c78555019d002e000829105c60b8400785f306d23a9c80e8095004a00c411f800b02f2011c25a802f0aaa0e3c00a400b8016004c089405580020a440078ea7012a0b8c17085f306d2407401285f30966011e193906502f500961a5827106160c1c03f82e9004a011c0188021004e3ad426e846e808f09c4023402584e20154018802480ab145424584b501be414c7a1404780fe009656a80148007011c0b681fb001e000417180d300aa05b414880cd004a05b4023800300be000417082d504a2013c240808308323eaa012c16d008e034c0fd800f0be60004171836704a20364207843f20a212d41a68e270b92414c200802481b305b424140d382da0a44066804702da07ec00785f300020b84171825101a600c406c848504aa12d41a9848f2171036687e8a35074a1212069c00105c20b8c00785f306d205b40fd825101a6011c24240d389e6106c067cf190699020e09a83871db501867b784b480ab1214241854706b100be1c48555096900260f1834c8007017c023816d06d2003c00082d505c60a440018307128201bc1a580d9005e286c40f881d1316285402a8687143a2a8c0698ea3001208040d18fff0cf642e42e38ea701063e9a02ac00105c60da450d829102da011c0378a15103a207c16a89d1128207ec15683e50f861f143d7879b07ba2a8c00481a321720332017c36900020a440b68047000601bc4a080d900be07ec16a82e3055a042c017898d12fa262434c83e50f861ebc2fc402f80020b8c1b4816d03f6042c1488047000601bc4a080d900be0b54156802f13a6285c02a8647143e429c1fd87aa80ab05b4183834b1ffa034c751844313b100be145800105c60da40b681fb02160a440238307069601bc17082d5055a00bc5518ffd01a63a8c100819b088619ec30780550d3227ac4fa902512e101561458213055a429c3d987ad0e121e540d98639039a412462e402f8216191c85383bf0f5a1e541f28a1905fa1c42001c05f008e05b41b4800105c60a4400189bd137625ec01789ad01d60d2c113830b00aa375a017c00105c626f416a89ab0c260da44dd85cf02da011c156829104161eac398802f04260d2c177829c805f00041b489bb05c626f42e784f9008e00bc76740558d0a26fa017c2e3137a066c55189bf0d0a368c1938dd68007017c023816d06d2000416a82e3055a))))) (q (q (q (ReplayFast.packedGroup 6 0x23f448188a911d6214c482818506be34e22dac8ad011a2402018c219069e16dc85f8e870b9a17942688501006202342da8e248063240c4548853120a09ec01846658d3a22d404683eb1211086610c88a9010e1f8a330c907011a22ca32fc3eb0c3119762e188e90d26238a32cc09f01aa0262324c39907120d4421f85e707d9191e323894d0d5624b2323c6a10d462492320c4ef109d18fe101813e8b9317243cb46378c5e129a129c35306a239841298ea08c5f0e6400880e109d20372249c4930d3a1a444ad43ab875610fa311c5ed06a20fa230fd0c11d61186e416808d10651866487808d11710b762f7861d05ba197a303c3530dcd17f61a985e50a0e12b22e1c5c30d561a5449843d18bf20f4449245f98d561aa44a545c98b9224c434889288b931aa434b89568b8f215435488628b8b215434b88668b87254434b89248b8300dc2dbc34f0a1a0df209bc007026d10561a8834f082916d61a8834f115a22e445888a706be105445545b186a606040c188b7127217cc25a459d8152114c0a2459b800e0e4402d8e830ada2b822cac0b50ab1164e3c2857f0f25160e1a985828b0f004c7c581928b07179425a457982a642422b9c21507320e241a88011104610fc34e881f0ad703547c585e701320fb22b3c16d0ab3001c019455192962544342894c8a8f1a3c4a5453f8bda0d441f640218732179c01045398d3e2042295c2150022026404f816d01aa0fca292c013052e36e21d3c0130bd60e9a291c2e31cf9147e1cd8391060e34ea28cc3b70905145e296887a8a2b221434c88808a230e740038ef689f308ec1a444f3871213c602881ea89d3114c758446986a60d3c23444dd926a14cc4a641d98f320762269c4d309ba24c4342892c89bb1a3c34d895a89a7254c4ab868912510166003839100b1132e183817c898f1a3449b44c5916622d434688b889832424483868d121d0986113887283770d4c1a7856b1cb906d60dd8261036904e609c8181030622ba25fc8e7042a0d441a783d311c613f434f868711c22374474835f082a236a258c4b107a6142c47a44b18a12141c20144af895e256c34b892c895f1a8c3458930894f0c4476e447388e6254c354892c891f0c641ec848f110a152c4a5448f8d22123c4454495920e018e2f680628927255c345895289230e6c1c48353001a0e4430e8f3d0cc1123e34e869112b6152c4a8448d842a11cc34e868b15c2255a245c21511ce2394342869b11d22b8446e4487911e08cc44e448190be1a3423ace7510c511ae42f846b10c911ce34e86a3125111be3f5869d0fbd11ae34c886288d315a4264446384da3a4a20ac44f07f90ed61da84148877134c21d445d8c2e3c9a06dc27b01b5115647584d71205113647b88f90d0a23ea0edc1db111d1046208886488830d4c00990070bca12ca21dc4d910bd10c600987a1032510b64a1868d128d10ae44e889f0d32228220dc39b0712155411a83d288330e241a9835121c212cc30c44159296138c42f441386fa23d2203c40712891046427869d10c5101e4a1869d11c1100e46b88f70d3a23e21ffc50b006d0fee27f8036819b339c13980cc87470e6c1cc829707460d1a1e9c3d3129a252c34e88e287f3001c1c882351d050fce1f98929125a1a6449243f387e62534352895287e71a7c34d894a87cb23bc47c869f11e90efe1df881a87bf222c440868d11090f661ec86950d4e255a1eec68d11450f6e1ed86950d42256a1edc9510d1625321ecc8e90d1a23921e9c3d311ce1a6447243d38d4e1a844a943d18d4e24a21e4cae100b50efe4118699103d0ede1cc839120c2118a1dac4db09be218a1d3c5ef032d0e960f3805283b324d442b84f5126d068e25581a2834f0e6c1c481d9034d08561d383a51bae418c10a8fc118ed08561cf8214875717d41f64215874e0e9410a8dd6874f0e940028dd6874b01cc63b839f871201421cec34f000e43c2077c5d30bf101e6077801b00f10e5e003905c870f001c3e5426f900622ec16088e6842b407c63b40ff84de1d3203acc35042a01d40028c6081f734942358d1c81f30e1c07c80ff020603ec60840eb8d8603aa0eac4b303aa12b2007c5cf0c22003a1c9c28116390e3e0458228871b1afc80243879af603e4602810918690dee30e86648237046c6bc41db91421a7444f40f986f603e40ed8c6886f735ec6174377a21a06ea1b7ce0d000a336a1b6c4ff209902ae05580a908c5093613f85df030a13c4126807f0e42099c1b5c6dd016d0da6782825e86cf028c17a872485130a240db8fdd07810d962e7869b0bf90d762978de0812b092404a8e5886b31a84117831e865f02947f243278bbe0922174c5d10bf50a8611082f306450a7e14782e106850a7614383231d8e2c72112cedf0f1d04d61418489033e06142ef82490e321c7c3c287830e121e4c25f84a3036604d428d83b7044a3d3c3ae853884bb067c27281b6821b41fc08686fb0e710956134876d07f1045667880ed1845043e08680ed021d03d608a80ed01e90486068812080630614018422984fe426a10cc08d01121f6a10bc3731a9107ee2ef818508a907de2ea895483c73fbc76980b883c30a3c1708344817f02fc00041df8a120df20d4c571035215da0edc0fd0206303200ac587099a0d4c00a41c585e606741418f9c805b02a401641c18382) (q (ReplayFast.packedGroup 6 0x23b4200906114c202843f0883107820c0c7364159830a09f40cf82150d120d5447785d70c220f540e286df0e1a056412481b30fc20ab410983a8838b12242de415984fe0d5436f86f7213a0e3c1978875055a052427c414f80620854473868701b6238c02ac8d902a216dc46f835511ad00c610a80310cd21a2c24983db0b6e036c0a888f9121a0d5449c403186320854018895b00aa0f4c4a9814f1272056426884d508d2101a0acc03112b6085402a831912a60a1c0a789390ba205640e287850f5617fa0acc03112b6085402a84730632254c143814f1272105448d85d115c220fc17a80a702b21cbc8184159842a056420841c587a6156c2b6856903b6101c0d08e50817713b405d414f829e06920d1c4fb08d105661e9819f033a101c0dd81da829f015410a831907a60d3c0ef40558062256c10a835306a20d3c02a85e509fa05444328ea1128a191c4a68283045e067c46984df082a42fc178891b0fda02947ce40558062085449c8055129a036c48685dd06aa23e41cb84d10a0a21947c58945050608bc0cf88b7091206140d98fd90b261c0a06dc351002215aa02ac03112b604fc4a2893906a60d4402a850d10ca23e41aa890d0bce3a8406d88d280ab00c44ad813f128a1e8445b8939002621940cb8054827f140423441078a1a3eda06dc0d50fda0a1406d8f8b116d036e26c819f055e07ea018c2150d4600c44088107006204fc0f9815901b616dc0dd81a3082a0c542b6876115c219fc2df860f0c42110c85f81c5029e0bd410d8853120a1f8c10288fc84370d5442b89330fce244c102c283033e02941af8254838b214447588f10fc223b445e88f30506067c2ec80a507aa0bc410240db82b208543508353069e0f6c4838935082a397c2ec8917127e0f5421d848910be3e2c459818501b61c6438f86e10f0618ac2514159842a1a8418c835306a20d3c2f284fd217e05441ed890710be1fa449f84151d421764141819f122e232c1ea80a505e20ad439282690e321db477983f711660d7c25887a0820f00c409f8215020e05640f981c507b616dc0a881a2838b0854350839b07220d3c20a8ae100ca16fc30790bf0436071427e81510ae9086e1c883970b6e141429341c58ab6071447a885111d623c447685690bb20f5421988f2838b11bc2b4825306aa225c42b89330fce244c10d84e50389094e4488853120a1f8c22a88fd0436071605281c4834723ec49d8355121d056610a86a3069e12bc44a80091222085432384af10aa0564141819d0436134428085070a1a248448f88ef06be41043c5870d0371041e018813f042a1a8c08384af0c8e225441a885504a605660d1891f02a305640a842538436085432384d10a1a23bc33280d50fca028c0e241a3892e215400987a108d2065c45680551241041e01881a3020d07ce1a885e70ae60fa20a8c5070881041e09f82150d420d4c1a883db113a20ec20a82f3122e029c08389350bca217c85f8ea10506067410d87e91196054415a83671d49041e10a86a110be3e2c141819d1166061408341a38062144409f41598a9217f20a7c83706aa20ca09fc2150d3a207a091c0b70ad215b420381a103b502de0cd821506a60d3c2678407033e104204bc59b027d00c610a869d063200441658031010a0dac1e98473092618bc04b80990fd63e5c04d825302b2233c1788123107a0c5c2298fe7016d048e1a880d1021a107c1f44097842a0dac23984930c5e0c641e9808505961a741a780f1107a053c1ba82f5012e0f5c45a81a3123209ec84d88cf014e1c6438d86211d621c9437e87410ec2110c091831d03e6076a1bac14f010a0b2c008809f1212094c21488cf05e20344086436b80220dac06a8f8b013d0dae008877c816f101c05b821508e6124c317831907a60214165869d06a60d4420f83e71d42233c17881a3012e1fac1428159021a034441e848d0a3a15b448c81db014a06841b58268834702141658011116a026413d909b0e321cc408e883d01e30c5c0b48acc816f0854249847306320f4c34e835107d23a342fa83f10ec222d448c81db04f6426c17981a10e321c94053883d00cb0c5c3124031842a1a7418c839907120d3c0188667016e10fc48480650852344468f837506fa100a05bc2150d3a0fac05b83ab116902de10a8473092618bc18c83d305961a741a8834f01e20b2c13d909b0e421b7410a869d08e6124c1a8815907da0fc448c80a5016d019610a8473092618bc18c83d305961a741cc8389087e24242148d0d073e304402e866b1a06068c69081251a1601942cd8c928cd7304410a831907a61a743358d210b52090a335c17f042a124c18c83d30a5204942508d0b126e104410d8a330ec2076a333c031042a1a84009864907d63e2c1cb81a50a16143449a8197120e22cc42f81850852340a332c2150c8e2404283865f86aa247a237c93506aa241a018c0311f1608541c48473092618bc1d5805101e90eae1cc838906a20eaa018c2cb042a1a7418c839907120d441a78031087a10fc32483d3092622d4317808701e311bc1eb891907da16fc2f88761126e076c20882f304f606140ce821b01b61c6438d87250e820284053831d107a052418b8ab680630b2c10a86a30d42004c1a7865f0cca0fac3308219053216d431784150b6e42fc74380310bca36e4280842901e2) (ReplayFast.packedGroup 6 0xbec001803111d208541e9812315b902e610a80490d3602e42b3881081730854024869b0732004405c80bb0ace134c45682d101fe037405540bb860a0a3c16a834481730854024869b0172159c46240b980220e6407080b9058201240a48003042a001c05d84d302d605b442087ef05f6034408e828d01461ce439987270dfe066c08f80570996228a05dc2c1042a012434d800707220c2c0f0856707e622b407f805b01763b4444a40ff850205241a7816700121f9448880a503ed02ee1c48051106a05bc06280d100ae2fbc0768c8c81730b0410a80490d3605240018007017221e4445816b02da0c2c41487d905f6034408e828d01461cd439c87290dfe066c08f817d00ae21aa05cc011073203841c48051042a012434c800700963b2407f830b017602e41f9889d05d605ac231817c81ff001c84184d281770e24028804b1d920854024869b01fe089c42a8059017603440368bee81ff0e24028821500921a6c1cc8c1d01a202ec21e889518c21d84746866c817705ac02c8ed1105502e614783f302da3d7a024c00300620e6c1c488e512ae0c2c05c80bb03c22214059881f009601244a585550a6208ac6324049800e012c764889f0ada012483e40bb8062239419a800312ae085440f839f01760fcc0b580590c5e20f473088cf01a20b0464b8c1f00ae072420d842a81770e7c40f823b110a3e8451588ce817300c447288b50bb602e419a881f073e0b4405d881f116a000c4ab803111ca052410a83f30a5605ac0b6862f107a1fac730801904fe021c467841f01a2150a05dc8b5002608ec44288630326012c0c08c42817300c4472800312ae0c2c00380b9055a3c041a240b98062239445a80bb000e00cc494803111ca000c4ab814907320e240088167107a037440f843d00a2109c05588cf05f6034408a8085021902ae1858edc800700c410a8669029e134c0ac855101561a1447280b9116a000c05dc14902d605b441e87eb103e028c13f808705a21bcc84d4003842a1a1445a80ff0c2202ec00140ff8bb6084c11d8239110a227c43182cf033a09f40c082490e3e1c240d840bb860a22d42ed8389002600441a4834b055a0b5c14a888500a6207c43181930fd602640908181010e1b7c67f8cf3180e1f1c08081c70c79000e10a8685116a18441cc8011119e0bf405d881f01c2218c07f82bb0bb60d3c13e8205113e0674001834b061220f408280d10e6a34a438e8729029606ac05387eb12120f5c48c400384d60a543f5808721361c6400181410e49081613e82bb060e06ec0378943052a067c3f5808721361c643988725020a0506052883d123211440a0412184f209240c08862817722d40098007072208ec11c888503263a0c1cf88630302355c8448c408173053c018821501561a14472866902b21544269828f017201bc05d82150d0a233c1c4812105c2014c00383911d061d92090c81f069208ec1cf8a2b110902ee147830505aa0d1a05cc2150d0a0e64008814902d605b441e80dd0fd6207c05180b9119e0c1416a82a4817318441a8834f05820484221844b07fa2462055c215029e19a4269803107320e2400888e712a602ec102890d01561fb41468207029205ac028883f01ba10fc411809b0146022400c80b9055a0b5437888d30e6218540824207842a053c33484d3040a0e641c48a3481570e641c8816d000202ac241404787360e641828046840b02ec0e2c55902c70d443d340bb873a21940a78953116e1754140803111ce085433481590aa213440e28939030a02ec28189450912402438187050f0a1e040b18793094622842ad8529047216ca05dc865127213444a98281089a144c05d81bb0f6622840f9c70910fd07160e2890d029e00c447382150cd205642a884d307360d441c88011069e13ec28485f1128a11341f68099052a05b41eb806f123622842bd81f2838b053c4a982150cd205642a88007069e071410281df006d081643288b7002624e40cb835509de061447c85031b4107164a288b7042a053c33481590aa20d3c43281c503be11340a789530baa082c3d6871b0f661c240cf84e30502085433481590aa20e2412e8ecf02fe060410988890a92081412582ad00a207ba102c08d104507164a2886512a6138c45b85d5050224e40c28ecd20110566346868712a5053e10a8013029e05640e280db040e3e2c10d88b70bc23a3c25484d112720d5410288f8843708540ac81c501b6081c2ec8687029e004c74784a909a211bc47a82058a0a065c1024207921a1a1c48342058cd20e441cd8571042a081449c894d116e21944a281850aba36f2102c6870c2222cc49a885f127e09f40c28489033e0814830891707aa1b8438c877f049218c4251420591660a243f441c5838a1a1c3448924838b2534349892c82b3053c65e815102b224e40a7829711f20d541d6890c82b305440a782970cd208541cd8391069e1a240ac891f0b6e23c40e2816d1d0e01bc8308501112e15ec489893303e7158c1af8e2a838b16dc01c4159829e32f410a8689029e0a5c0ac81c503e60eb448041f3829e0a5c3348013069e036c7c588a9007205b4743806f20c236e428082071122214c47e89050ac606141af8db48073001c01c41c581b623aa0acc2150d12053c1a8834f06aa23bc74784d10a0223cc428819f1f16229c13e818502b2))) (q (q (ReplayFast.packedGroup 6 0xab40d283970a0a142c7c586090b9a16fc02a830b01ca01940978575046a037415582ea810704e442b884b030e211202ac95110ce251c49d88b90a5a09f40c280948073020c02a80d50071015610a805501060f940108009052e000c06c80e506160d1c0d383990712004c21b80ab0b06074482385e507320d4c1a880111d4203841cf805d0a72206a055c21508de1a7c32f8900810700840048297042a000c02a80d901ca0c2c1cd839906a20e441a780831d1e32ec30485050b7e3a5c33d845b0aea02a4100408380120a5c1d68021042a000c02a80d906160d1c0098011010602ac3d082e10a16026c0ca80c8815722b434f88b2810709140108009052e0854001805501b203941858347034e0e641c48011086e027404189010fca249404580ab0cda2042055cd210a5a163448f850b1a3d020e1228011013a1a7c48380b70fd101560048007197a00da023c19d033e2262004c003006208541a9835111d20024452804700aa237434f88e302a204fc05c88df11c21f7c13f808306aa135c46c85e71d4222ec42782bb012f067c0fd40838062011c10a805511ba1a7c47180b90fbe00241cc838911ae041c21b8161015501560238031001222942ed82150092238c02a88d7072e142c2688505109e237c470827d030a067c29684891fb216247c140558062012400188e9082a236c06d88d906aa237c2f284bf109e42fc13e80830fbd012606d8054808f0854018802111ca1a6c46e848300620854472869b11ba00244528281000623a4221844f08a6236c4178047014e00c4472821507a6000c474835306a218847508fc70ec2156c2b481db080e0bfc0d0872b04d21e243b68ff107ea237c2f888d8808f20bc472804910050026001803111d208541a983511f16239434d88dd1006011c7938ea10c1e22ec137800911b6025c2218453105e038c08280a702961cd43ef876b02c60fd446c40978062000c47480211f16239410a869b11ba18bc1e980bb012e20ba05dc35106a6000c01888e9008e3a847c588e510060444024c14d01c500261a88353000600c447480471d423e2c47282150d362374401834f089e002472a882f01c6052c3ef4047806200847c588e5042a1a6c46e8399071217d451a4021806208541cc838902920124010804711ba1a7c47180b9087a3e2c05540b982a2237c14c80d511b20d5446b850d0c1902ae45282150d3e238c00887df0156236404e80b78846022c68940ab82a2237c1a885e7020e0fbc46b8085049a213a023c0210062012406d88d907320e2400383910022200c21f8429008e3e2c0b488a5013e016c028808d20c63042023c80311b200443ef809b0112344a010c5670092000c1cc835107220d3c010827306160c241828047065224c446a884108be17a420288b9123a0aec25c4021816e012414b8345002202e405581e10cb20e7c024802100220b5c1cc80e102a202cc05b8013000e02ec05e833110160d5465e8176817b0d3c2138115197a090c076821918de059c1b9861b01a222f205dc02102a2247c4808355197a23ba059c399071210f2055c003009202dc0a880d701563e2c17540ab8166004405d90e10382222c30f80aa817302dc02480b90166085405e839b071215542c381c0817b21e434f8880817302dc0248297068a08541cc838905ae078421e852b004203fc05c80110732038449288b3119602f440d40ff800e421205ec9071daa20ea05cc69f102216d433685971a1502de1cf8215000602e406c832d00920a5c05b9003025d02de05c804907360e241c8834f016e08d42ba84fd0a9e012405b83350a4a07b205bc0bd016d03664a8869f126102f62c38048816f0cd4001839b071202e42aa804920d603647d08399087a14ac05b40b9866a012414b80030026054411d80d7032a02cc05c80bc81b3222c45c82cf1fa902f61cc8389002210f47c880b71f42222c41282d31fa902de1cc801101c202f405b40b98092054419a801304760364059819501ae0cb40b3804907320e2400880dd02de10f415280d5017a027c05bcfd500321fe2024c003042a0e6400880490d3602e405b832d066a165407f83f30fca08ec0b380b310f2204406e82a51456231207fc335042a1a641cc801102d605b41cf80dd0faa1fa43f7823b01561f6451587dc817b02f43fc82c110e102f616982bf100102de05c821500921a6c001803106a6001c1e988e911ba03fc3ef828d021a22ec05b848b062e114c032855b0ada15a42d1859f040618bc0a385bf03b6101c25680a105f2068446f872b0f123fc205bc0310092085434d88dd01fe1f7c08688bb051a000c47480b90426052441780a305f6043c05b82fb014602f2087c3d30ab615b42b481db080e015c389410d800600c4474821507a605243108fc709d21d842b4882f03b6101c05182ff034202f207fc21500921a6c01888dd000623a40a481690c5e129c07140b9842a012434d8003006202e447488dd0c6e03fa080c6210c5e0aaa05ec28d017903fe10a80490d3600c405c88dd000623a41e98149069e22ec07f848b001205a42b6856911b61f7c0ed8407014a0a3417c81a1017b09a436e80bc81ff02e4024814901c700441cc80e3006220bc45d8613100609bc08280d10e6a1ce438e86fb021e107c21488d901fe1f7c0b188a507d60a04042909a81ff) (ReplayFast.packedGroup 6 0x1d0438e87af0f2a040442985d908523fac074860f0c22213483c8867061a03740b4859c82031fd416580090d06058c425827b21363f2404288630c920faa078c0ed073a005c00483410d7a03c41cf8005000e00dc83180090b5a217c1cd8391017214b42c0885701ff3d2c0c840f1802e03b400486bd10ce00141ce8007006e0d0483185ad10be0e6c1c483911f82153c27f885b0ae215740c840ed873a005c00485ad01cb217c030c3cf10a900be42582c7109d005e1a9834f10ca018449c80e501da00bc6d084d909d625144a684c90b4a005a017c0ed00c224e4017895310ca061430588b681db03940308939005e254c432839b071203b444480530aae060c0d2850d129a14bc2c28c4a81db13440728061127200bc4a9886504260e6c1cc835306a20d3c0768185116e17a48358f8b0b960cdc16d86830b5a208c47382410c4e234c0ad8e5f05e225140cf8ff881db13440728061127200bc4a98865042606942828945033e03b445b906b1f160cdc16d86831046239c469815b05e23ab2076c21301d61c0c38287070f0a1e043a185df04260d4c1a8850d0a0a25344a290971cb21e4c450857f0aba08d410a895b11ce1804750879d11a503ae26881b481cb018401789530026065c14985e901ca18242d6802f12a6004c03081970bd20a4c432817f032a074412d80e50c1213441a983510b960e243d2821307360e640038391129a03ac473824101da256c31389c3079a04cc47c8505128a15c42ae80070f96418c0c840ed8d060d4c1a78e5f1f421ad44a288d3125a067c17881651d5903ae36783cf12590396017895300260184305819680c300bc4a9839b07120d4c2f2806101ca07542568fbb0861039601789530143001c1ff4061805e254c2f28353000e0ffc259402f90ca084c14580e500c21a0c01788a1033a02844a68241047e13d419b833d1f9622dc76f852081431a0c1098353069e16942d585ad209a12b41a689450b9a05fc2718859214d00be03080e5002600bc2d582370b5a181c0c9834c805f0184432828b0bee084c1a9834f129a13d401782350daa397c4a2819f1dbe21944a684f50d060a2c00385fb1f92174c45b80eb121900be432894d09ea018434180e50516084c1cd838906a622242aa80a101da00bc2e6837681db018443283890736155444480a1129a13d4341828b042643840e2890d0ba60dda075c163006501860728865051617dc109835306a2001c1a782150062000c473895b00c208e411a8e5f07e6253420d8889128a13d40cf80a103321c0c38687310f6e03ac87085f30b963a84411862f0c1e234c15e8105107e05ac229863f15c103ae1cd8353005e17342ff40a182fe16c2030c03111ce000c4ad830b01ca2194145821306a6004c00388a1002e06747e3867b11a616fc17c80eb00c208ec0d1817f21c206b44a28da309c60284735819881d72284001895b002e3f1c46982f90062239c185867f10ca067410a828b0bee0fcc4a68ae1089e13d441f891b014e07cc39540e590ca084c49c80e51142067409e40e590ca24e427785f704260d4c1a780e50d0642a43d9879b01d6066c0cf8945099e06ec72f855b129a1b542cc82350a5e2222075c93910ca17dc27780e50d0642a43d987090516084c0dc40e5927221941a98013069e00c400188e712b608e411a8e5f0a1e22240ca83a081c7042470540d988ca197206bc6b90b3503262f081aa80d316940344081852a020205ec689031902de14a8a9e812b0a5c07240658ba6082a01cc5e301d5008e185820e801318a400440218a36127a00bc009000e00c44738017129a0e6c1c4801307220d3c01085550a9e08d42ba83cd11f233a480b40218012008c45080070406008401888e7002e253410a8591203e0e7c5ff8a7f00ae30ec0b5883e8047001c1018009004200c44738017129a08541c4823500a6164480f8a7f187605b47174021802e002449683cf1299005e2d1839c8013002410a8039002e134c01083f30ab20a5477f80bb073e1d9200bc009004201942ac82950906005c11d8eff01020c241db401780ca00240108559052a01bc0d2834f000e004c1be8503035a0e7c00b84850906077c1a88cbb00060e641c480d7012a0c2c77f845304ee168c0118f650cf5025649d888b0a6602e2043c1851275019610a80870d32000c01c80650b2a1fa401080090c5e03c441d83bf029a34a406880b71195021e0048215000600e4032830b0042021c21580bd069609b404a8353069e13441da84cd128502f610a80390012000c032830b0042001c05e81a7072902f61cf8007010e0e4474180391296085401085910171021e01c894b042a000c032800900420e240038391010e08d420d851500a614c405c8203079102ee0038391052a1d7a05cd063211d021e01c8009042a000c032830b00420d2c14788b5069e0d4c72f894308d6067c14a87eb076a09e41a482ad1296207c04382290e3e1c2411881b8812b00e4004821500060194185802106960a3c45a82950fd611ac13c8349055a252c10f819d03721c1438d8095103d02de18581008157397c49f4095810e08a2032c9570d32254201cc0070b82002414b802100060d4c1a7803907460d1c138830b060a147c7938f8b1172235426785cd0bca0aec02a40398072002414b802100060e6c1cc83910022)) (q (ReplayFast.packedGroup 6 0x1d0c12f815b103d043602a8075073a04fc09b88f709fe250c4a5801707360e4408689570ae21574708410d80aa01d44a9800912961af407f4075873a134402a813f026e05840bb811d214e1edc76087b30e120a2c00381b904c6067c03a803709fe2384458893f058e0d6203ac39d09a20a2c00b8055027e04dc0b08177023a429c3d987090372066c0be87ab1df208541cd83910d7a01d427f8571008f0434023407584c6066c1a788fb00ea3d0a0bec39d00aa04fc09b816102ee047405cc4d1214e1ecc384828b000e06e41fd819f017105de1ce813f026e058414584d1129a22dc47c852109fe05a63d989450e120c020b0c4d10d06002445b88f90baa13fc4a2819f1d9d05660b68e72829f0b443fa413f802e04fc1c48051029d04fe009819707360e242a7813e829f004c0cb839b07123bf20a5c865046225320a0c7f50462206a017c02f10c903ae1da885b127e13d44a1405580aa02862f28007006e00cc2858e8480ab0154156801707360e24009854f032e028407581ef027f02ac0418daa81d7005c009819707360e242a78055055a0e92050c013032e0e6c1c4854f00aa0ab400b81e70026065c1cd83890a9e014c055808300e6312a02ac0a100a900561cd800d000e0e44008834f035200542b8406180c2217c11688e280c308c4119884e80ab001c1a7803706fa134428580eb0a0a04fc02a8009046208cc42786cf00c101560038037069e0df4268850b01d6141402a813f90be24d4459893f030a175c0cf875480ab001c01b834f06fa142c075801707360e242a7805510ae14b47074055800e00dc1a7837d0a1603ac004801707360e242a7850509a20e441e7813f116222bc45685d70a5a1ad402a85710aba386209fc13f0bb609f40048933123e067c35a86cf0372015446f870705ee1d0c1ac413f830a14b46d540eb90ca253445b8939046209f42ef818505da03aa050c39d002602840cb413b89a21384209410d800e0e44086413986a60d441994133826624941e588f482670f341e788ee825f121c110822311c502e605c893e81630e641a88391069e0ff420080b108bd048e19581ea82430a045a59032823f0d441a780b1080904762ed85cf1169045608a815f02c2237208ac7df02ca1f92086c6e5041903c64a982e9127103b614383230e861ebc2fd85cf0ba224e205dcec7064500c6018800911cd000e004800312b502e61e78920815702ac4448517110102ae26e85310a5e24e203ac55b1fd1005e2ac8017001203c41a0833701da0e742d684d10d060e641c8906100ea1b3c35b8459017604340558931122220d4181844b20f637743e7870700121b3c19b8213036a05fc83588ad04fa0b3c0dc8879033a08d444a40ab815602e2086c0a9027502e61e7883a8157055464f805720c60f3c1c48917113a111c11a8053186d01d600b8009073a16b403a86d3042603b426880ab017203fe1e789288173084c00b839d09a200242d680ed00ea1b4c05580f1017604540ce819f01720f3c44a40b9802e00240788341073a16b41cd838906a60d3c11a8e5f00a6155443e8531017102ae1a9834f1296173c767819d033e02ac44e4075a0c203c4076801700120e742d684d10d06084c35e800500ea252c4a8810d0516173c853861101521eac3d983211df21c2422181b904c619c203ac017073a03b4078800500120d042688007006e418c35e83370b5a084c1cd8389002603fc054832100a211dc39680750c6a02e42a7855509fe08d40d6811c81ff005c1ce80ed01e2002435e906109a21a0c10980ff04ea066c00081151232255c41e88b50c22029c181844b04fa3d6a07fc017073a03b4078800500120d042688007006e418c35e85ad04260e6c1c48391073e047411a8555017214c4296858101fe21ea08ec39b06a60e441a78577099e011c08a8191113e157c4a1411585160892088cecf12ad043e2af8946821b002434189171296254441d85cf214e1844181844b0aca1eaa082c17f0a5212d2078c01700120e742d6824101da1344341821306a60d3c07886d51cbe0414471894b127e0a0c2e7810d214d0416078839d002e00242d6834f06a6090436a8e5f0a1e1b6c07684d104260e641c483510022043c14181070e8604147d08ea10c420ab42f8907920ee10fc06e814908a611fa082c283020e1d0c0828111044a233a082c283020904461418263033e0d6415a88c8821f2394470828b0f1e04360cf8ede820f1ebc383878f0372067c4a1410585e20ad41ac40f1800e00dc109801700121a0c1ce85ad01da090407886b506a60d4430085cb07360e643138105061a13441c483910a161414002854f0ae208440cd810711c223a446f855d0a5a390a083c0090d6a084c1a983510b96183c341828303721c143ca810705ee24ec2eb852d0c720b2c41241078426002434183890026001c0088ff902b6418c0288a7f0a5a0cc2082c4d111c6254417b81a50a0a24fc0cf8ff90203056c40d40f1802e00241ce86010b5a090407684d10d06084c1a98351069e1b5c72f8ea101e224fc47189251196067c0b282f11ff103c61a9801700120e7430083510b5a1b5c75080ed04260f341e788ef11ba2314285828305e21d1c48f40ed802e00241ce85ad01e2090442780ed000e00cc00284d10d06084c1cc80110fea056c165825f0e86) (ReplayFast.packedGroup 6 0x78c42540318006001c008802900660a540798519005f0c240548ac28053000c00383911d0608e41a48175078d005e0a885b7002e215a010c6830d1e1a4c431885f02a200e442b850d002f0d54428400f8006085436386c901c900260bc81e68007003c0148007006e000c0108017073a14342848937001200c4023802e8063383c2508da6801300c4003803700520e74286800f0a1224dc24480090bae00cc830891910c6000c2688021002e0e24009835102fe065c3d380451212383c0da83d506fe1c0c3708f0b0c5a07746e44045802e089c10e822d110a227c472830700aa0a7a018c00f0052001c01b80030062008400b801310b6250c36680a10a1a2384499860b045a01140cb808e80630d3c281837c80570a2c0cf84e3005606e2007c00f002e00a40038037000600841c4837f0129003e01880090052001c01b8003004200cc1cc838900260d440078855222e142442b837f008e00bc0cb87a710a610dc211818e808f0dfc250806d19b900be036837f196900861a785a706f9003e116828b006200242e780030d06001c01980370052005c010839d09a2140c28490a70f661c24113821d001e21e4490891f017240240c2830702fe031c456400f80061a0c00485cf073a134485387ad0f2a1ecc3848007006e00a428485030b4e00c4010828b002e0874023819f036e05fc1cf800f03d221ea007c17f000600a435d85f700121a0c00b8185005e21b40f5800f1171011e0048003016e2262010c28b0062001c0198009000600dc014834f11ba0874447836503761ecc4708709033e138c0db837d033e418446d88dd06e215f41cc838906a2169c28488df030a22943d3843711b2108c1ea8e35004239c2018c0090b9e001c019906100061a0c01b8029069e1b4435c81df06fa13442d385a10a0600c4023828b214e1ecc3d68709045a23a446d88df11c218442449009030a22940b180df11b1011e00b884f044221241bf820c8063000c3418031109e219c17b810701d900c600485cf00061a0c00b828b214e1ecc38481b90336011a004c0030d06001c01b8029069e219400486cb0da2254c473837d03be0a2c11684d10a0605a40784009800e00cc01880c510ca0024473822d002e0e641c4843d07d6195c4864031925a0024473816510ca08b400b8d70801324b443280030d06001c0198029002e1aec366829512b6254c055800900620d0c15680810152000445b90330f561eb477c871b124e0ee4469818105ae2222040c009000600a435d892d12b602ac1cc839108be20fc0aa8d82806324b400180290d76256c0558865002e0e640038391060e0c4c18488a108be20fc10e805719990026496800300521aec4ad80ab000e00cc1cc83890722004419c816708be03741cf8823087a0822001c007006600a400b839900220024018800306160a54040839f1dfe03140b380b301ba03d441140b9912a1b4444740b78d0600a400b83890376238443e86bb0d9a251c4a185cf214e1eac77c80bd107202dc49388c905ae13c205bc443088a047c48a40ab88861124222883f023e246a007c2ad001e1ff2017c0ab10f2221444590a90f561eb477c8795017a20a401782ad001e1fe2055c2e103cd011624e84a11c2900be1848011051e096412b83430bea02fc04d40298052005c1c48351000e00cc3d3802f008a01441514045800e00cc830802905220d3c01b837d008a00c41cd839907120d4c1a8854f094a12ac0508ea70daa1b6c7c480c50cea11fa017c529002e0f1c00b802f071202560288f0a810b23640ad880a808b0e6c014808505c20b541cc839f002e0154022862707120e6c2aa82a3027202aa022c30b0052021416a839b05c20e242aa8011073203841cf828f002e0d2c35e843d008a208c444805d04a20702022c029010a0e641c4828f0616005c1a586bd087a1a0c04a839f05c20b5400880e1073602dc2aa802f01d2211444287f90546173c27a8045017202aa074c531023601c463240b787120e6c2aa83990026253440d88810012070419c86bd208e10f402e408580520154014828f002e0d0c13980010ab101d649483b311290156003803301860002017c029002e0e6c1c48061051e015442f822b005e211202ac02900c20a3c00b839b0712089c1188881005f0b847e5854f09e500a6017814b00ea00a41688140805300bc0308017073a13440a58055023a02141cf80090d0601d40a1817f005202dc42f822703ca220205bc0090d06050c0bf822b046207944224075909608c4459402980121a0c0c5814302fe01d416b8083005205042f8808d0cc208ac43b407580120ce403a8140810b218c118894a80eb00441cc80e100121a0c1c48fc903161eb4042879500ba107c21e863b01d21af430888d4805f04fc1ce805500ea21944258863023a00bc0a788650012217c24b801709a20d446e4839f067202dc61680fd0c1e184c252884d1af20b5c298884481fb1a640c582810bf61eb43ca863b162a14c429b40b790be219434c84d10316021400482810bf61eb43ca80b70d7a219c308863b01fa1fd205bc00710aa055401980b7104d00be1ce84d100aa01d4431885f10ca1a644258281023a17ec3db8ec1005e213c12f810782b61fd203ac13f073a134402a813700ea252c4a988b511ee09f427f810d11ca0b1c0048683020e)))) (q (q (q (ReplayFast.packedGroup 6 0xae0ae8a2b00960cd4615400f80220e640018017047600c4070800f071201441a98351102221e401588c4802f003c10a8039002e014c349868d1251014e2a389248073003c00180370bda117410a893112a21a9473a8956806f003c10a800b0006240401b89070d261a9448789090047178c22e400f87120144005800306a60d4400380110072003c037890f10160c2c0118fe10c5e014c101809f1152020419a80aa81030aa400c88c108f20ae4396406f8006018e1a880628073000c1a88063006f00441cc8003047600c4070838900a2002c1a983511016230443b802b9456012c19a864b1db5003e334821507120144005800307320d4c1a8801100561a3400782e305b20cd4070864b006e039c833880b013a017201bc3510071003e001800f006e198a01cc17b0981003e0058003086a003a01bc00307360e241a9800d07223cf41c480510016000c1cc8011005e242440590670922026c0708018805f188c001402b8016000c014c351092900560bc8122801f39d4484400b8006002c77183e10022026c0608000801700ac00a800f07c2000c01e802f00161b1c1f1801300de004c1728038801700dc01783e10022027c1c4805100061b1c014800a80df3b5c01cc1930042367201bc037005620441f08011013e00f41c480510732001c019816701ba03d201bc003005e1b1c1f0802b007a0e641a8800707220d3c01981670186100422d83c4805f0f84008809f005600f41c48051002a003c001800710361984492815d084a00bc608824319f6019c07d833b03e2324a017c3530d061b1c36188b312961784090817f0042061401c893480570f84001801100563b8c029809b04e60002015c3e1000e004404f802b0066000c364829502da0332015c3e10022027c1c4805100061b241cc82ad05b20b94070855920ce05b4015805d06a60d44325402b801e000c00a80210ab20a540098193000e0e44008881b0ffa20043fc881f00de09f411383b91d061fec3778719005e0be4392870f0fe207d408b8d568043004c0c98353010617ac25a8545116606044404015800639d400a84d1001e08c4001802b010200dc04388b5014200843f540a181460f02010c00f000600ac364801509a208c40408037010e22d4050857d04fa00841f0839906a60d44008816d19ce03741cf881f013e02ae325805c814309f411880a101471c7c38481b48143178412483c1055a42ac3f5402186a60d3c13882ef060e147c184830b113e133c41e819d0042015c87481b2810f000c01583e1000e014c13980010065014e77186c90022148c0b6809a806f000c007802b04621b2400a84d1010208542be83e10516174c3468053010e17bc771828f08ba073c1c2803703360c1c3808522810f1b2445c830b1fc239948008443010d014e001802b0d920854346800f0462005426880810afa0e6c1c48353069e02842f583a70a1e028c0de855300a6397c41282cd0f61014e1c481bd00a608fc0e040a389a21b24051830b00463f84800856f0886174c7f781cf070a1eac4498267179a0fd2051c21511163fbc0e787ad014600da050c6c9042a1a34040857d08ba3fbc0e780a10f5a00dc44580a38e360c1c11a83c102b21fba050c45d0d1a0d4c1a887b1056e2354047c61d0b95020636482150afa0d4c0bf909500aa02042f584b508ba1534262818107bd01560bf8353116a06140c08937110a00e62f58356802b003c001802b0d9208542be803900b200540bf909500aa17ac04088b5030a24da040c17f212a1b2410a857d05161a34040830b1fc239948008443010e061441b90251225021e41690251155020604384c480ab05fc2be835308ba12cc2628185098e24ea00ac003001e15f4118802b0d9200e402c821500aa005202cc35306a203ac0ec80450bd63aa200ac57d00061b2401c8215071236841d3845d12ae0054022842d0aba385c3d28c870006117400a86c9000e0e443ba90631c9e0c4c02c83f90a46106202ac2310afa13d42e98da1074e1174022842d033e0e12015c00f0462000c00b805509ea0a2c2e98081011e0ddc2be8003001e08c400b805501020284022808f0ba60d4c0bf909521a208c40158933030a22c2050c3cf001e01542e980030462005c040808f064a1ecc3cd87090f563be414584f506a624c405080a3015602cc490819f0aba06cc0828598816715f41a7836d026502ae2be839b072215c427f8132814715f41a98351069e143c2e5860f0c3a1f44462889505fa428472e40a1801e01542e980030462005c040808f051613d42f585ef123e22b404ac18506ed023e34686a5126102062e984f50d66008c22e82150bd617bc1d386a5123e22b40c28da10ade01d202ac01701fd01161a9834f002a132201bc3dd113900c630e830505b20a9a010c021021e2542010c5610ac624fa00bce750005003e007800306a60d4400b88670c2e008c01080370ad200c42e5885b0f0a17ac2f185ef0f56215c431884b09aa3fba01bc8550006217c35284748063156c30b835306a21abc2b485cb1092216c2f585e30342215c7f888628043000c00b88670616003c341835306a2001c019816d19ce192c2424017801e000c2408007069e43c400786830006008442a801710c619a41f0801109a200c40a4816d02d61f5c04d88270fea0a3404480a31dc6) (ReplayFast.packedGroup 6 0x3c00185ef08ba000446e800b0026005c10a86630b920b9c1c6881110f2247c42a81950096060c623401788ba24c417b821306a60d3c34185a50b5a1afc25684c91252247c0158920801f000c005800f042a000401c835106a6191400c8f2b0c3a183c0168017001600640078215000200e41a8800306a61914795860f0c3a00b401e83cf119500f6007821506a2000c1a986451bb20acc01e881a80a722e41a9834f0fa219bc446855b0aba3974458403d8016003c10a800100320d4400183530c8a00e4795860f0c3a0f3c016c0030426003c10a800106a20d4c322803911ba249449888c5006200b401e82b3102100f612f8de10e7e1604839402d80022374011c15b102100660058213001e085400080030d5a11742f585ef004600644948925115a247c1c987ad0f6e1c6c7608e570f3a21e44628f7f048100660018351001e08541a986450072185c25b802d00320202016c02302ca0e44003805b0046000c005821308ba17bc2f58351001e08541a980010c8a00e430b84b70d5a0e64008809f02e2037407c872d1cc234a440d881f1026200414d829c8033008c0b28003001611742f78351001e08541a986450072185c25b80110032027c01e80f9005900f600380030c2e0c5c340820306a2003c10a8353000219141cc801121ce0c3c0a340198046000c005821308ba17bc2f58351001e08541a986450072185c25b86ad08ae110c008809f007a03e40938018807b206c40f8813101a0a1c273829d04ca1da2011c00111ba005e1e788e2801f0004001800f0046005a01cc179000500de45a82c3110900ae14380bb005500c617b82f111a900be1a985450969005e1e888dd11ca1a94471401580020984427400f81b2170c46e400d8ab6157472e88e0801700040018011001604540b9800d0d06003c2e685ed0ca217ac2f185ef1f2e193407c87d51016204c40f87fd011633f42508120801f0054000800b022a05cc001845d001a0e641a983510022003c40187d50c8a05e42e5837b0c1e038469480b1050a20941cc839108b22034052844501a637741e580791b15003e0068001001605cc001835306a2003a00ac00d0002002c0b9800306a60d44408800f80a6005c2e5400d8002002c08a817300060e641a983510022085400688dd1022003c2e5861d01c22154694822d1e21003e408800102e6000c00885ed0bc617bc7cb8031055a03e2006c2150002002c0b9811500060044007802f013600342f185ef006e1722006c6970006005422e8039104a243c30c800c80730e6c1c4835306a20e44067845d0b9632e402e8824801f00040058173022a000c31187df1006004404d88d9084a022467d400d884a33ea005c0010006004400582ad001e17b432885e30bde08542e4809f006200dc40188d9114a109400640378022027c2fc86a90d5e242440f88b5113e109404682211a1500c600085c9000623744088901125222b40ad82870d4e0324492871b0d5e1d0444a82211dd100ae2e884d50bf5003e001800f042a3c0c00ac001000611742e4400f80a6002e005801100060e64187400d811a344a005c0010006002c06286230032202c40187f5045a195a005c001215a200c40887f5045a05946b8400180060e240098051001e00ac13983090062005401b81e503d61534005816f0002065a005c00d06a60e6c01583910712000c0288305001e00c401b81eb1e7a00441cc80e1001618cc01c40378062001c0078003006e18cc01940398c460044405809b003100de0158015060a0c24007838900a2002c001835102de021c2f6803c802b00c41cc802b06160c241c88273001e0e24028800306a20d3c1a486c9002a05e422f82a3080a070c3fc84f710f205746b3403180560c24182800f07120144005800306a60d44172864b013900ae007838900a2000c1cc835306a2004401b82d905ca038401880a3069600e4015864b00ba1fe2051c03700a7000c1a983510c8900c6001803705ca0b64171800f071201440058351067200c42ac816700a602760bd808780220e64070880b1066230443b80d100963074113885280a71564001839907120d4432d8439007b03141f6403180220e64070815902d600c404c880b1066230443b82191ddd00de0078003000e00dc3648159006500de0078007006e1cf40194037801e002c0018037120200f44878053068a1b1c040c3cf120d014e19f8297042a1a3c484403d806e00f4005880b001e000c00386b31fc20d1479b8fd3024e00e420e4037870e00da01cc0111e9100de29f8002806317b41a8801102b210d404c83ee80570b94171817521c2070200bc3990022187432180e12159003e001800f0d921b1c1a086b3071201440058007002e0fe411a8033005616141e7839907220d3c483895110360f5c0ae8459122e111461b402b87220e6c2bb8931124a22542b085850321005e001800f0d920cdc1a086b3071201440058399072200441a780171022240443c85ed009600c40ab814d0fca00ac41a403186a60d4461782bd0b96187446240178006003c36383410712014400b802d879e206a015c3d708b20c3c016401782ba30ac02583cf1101003e1c48051000600dc2f6845d002e08ec018800f00722094445802b11a900e60078003042a1a3c73a800f0006005c11d80310712014440f88cf110a)) (q (ReplayFast.packedGroup 6 0x2c00080030bde117400688e312a21a44094894a801b000c2f7845d00120854005800102520f62004c00300161b143608009001e17bc1da8023001a0064143868306a60d4400b82f7004a0c8c0ad815f00a6012c2e985fb0f563be4014855d0cde183c2e5402982020c8a012c73f1df21d0c3d7800d05ee006414380090006002c36286830bf616e42e9866f0aba00a2011c00300161b140114017801a0064143800b00061ac4362868312a208cc00b80250f6e3b04191815b1049009600c80090016000c35886c512a2136c00682870d0617ec2e98063121d005e001800f0bde003400586b106a60d440478030801f0064004800d0016000c35886c50d06005c4a888b909b608cc7e487b71d8220940ad800e802f000c00586c50046003417b8019050e0024001800b0d8a1a0c00b80250f9e1f4c3d78ec11f920c8c26d8100804b003417b8019050e002400580030d8a1a0c1a7802502020c8c3a187af02763f22012c019001a0bdc14380090d06157426d866f1f921e7c2dd87ab058a1e1425e819f0fe9005e0068019050e002400580030d621b1434188b309b600ac00b85b90bf600943db402b850e1f4c012cec100f20c8a00cc009001a002c00186b10d821b14341894b12ae08cc2ae82f7003222d401288cf0c2a41d43ce4025801a002c00186c1003222d413d86b112ae0bdc00486c512961574119868306a60d4430e80251efe227c0d085cb0bd624dc84b878b1d821c5c191806b03f1009630e88b504f60bdc341835306a200dc442831f0e861c7472b89370bd6172a00cc00b00061ac4360895700121b144a5855d001a08cc341835306a217bc00c808f119d006617b86150cde1f4c760802b0506218a004c00d0016000c35886c10d8a1a0c1a9834f0012252c4ab894304660bdc012860f0c3a233c4318283003200ae18f82b3103d009600580030d8200241a98351004a22d42f785ca804b002c00186c10012250c00686c5129608cc35889570d060d4c1a88245004a233c32281790b9617ac49b802b1efe00dc1ae88848057002400580030d8217ac49b800d0d8a252c11986b112ae00041cd83910aee227c2b083a70482218c0c28dac804b0bdc1a9834f0f3a185400cc73f1df242043378a31113d002600580030d621b143418025127e0114268802b116617547e487ad0f6e1c6c76080390006002c36288b3001a1a0c1a983510c8a05e42e585eb126a395c440801911963dfc0044039801a002c00186c50d06000430e88cb00c21e72015c00300161b14358804509a200344a882f7050e1a0c000835306a20d3c2f785cb0c1e187432188cb00721eac3db8ef91d8219bc015855b1cba04ba01cc5fb0ba63a34483402b863e0acc40d4025801a002c00186b10d0600940158039007a015402e88b905ee01d4457829d00f3056c3fe4075800e0fea02ec055001a0a1c001868306a60d442ea8fc90f6e3b043ce805d0bd605e42e584b50c3a05fc1bb884c80bb1a0c01e800d00ba020c0a182c3058a1fe202ec055001a1a0c7e487b71d821e742ea8287000600247bf884d012a231a004c013032e002c00186c500020d4c1a882410c8a002202ac233001900f6001800b0d8a0004030800b00061ac400685ef06a60d442e5861d00620a1c341803d0f561edc77c8ec1064617bc1a983510b96056c0af81530c1e20943ea87f10fa20a440548e770ff5014e0b187d480970004042403d800617bc1a983510b96190c00682870d06001c58e85fb0ba63a341fd89028073009400682870016000c3588683128e08cc17b803d06461d0c3d785fb0ba6018c482402b804a0034143800b00061ac43628683008a251c11982f7005622c42f780390f6e3b04191803d82b6205a01cc68306a62c742fd89330ba612b448286530c4500ae143879f058a205a012c00b00061ac436284d109ea011442d400d8016000c36086c50002238c472800d09ea213a006c0010d06000c00586c511c61ac447486c111ca0d4c1a8802b0b96187445d800d0f9e1ebc32180ef004900ae34180010016000c36088e50d8a238c2f788a50bd6237c14084e70b9a018404a884e801b185417e8353069e1f44337800d111d009631188d88017000c0058399071210e42f68001004a1a0c003845d0b92035401940258016000c1a98351042a193c32185ca80170e24028800a80470004030401984f60abc3ce82490426009200bc0531165003e162825e8017002c001800f002e006401585cd0bd6178c2f780390046085201cc2130002000c34185c90d5e08f476b82ad05be00e40b282830d522cd445a80551d6500e647288df1b262292015c00f00160004001800708ba008c10a85c91dee00aa016c001000618a44748947026a22e2015c001042a18142e440238b5a0e7200cc00f001600040018007069e006422e884f0b8a08542d690f08033000442780030bde212c00b81650006178c2f685cd0016084c13d88530fea171c162808d06d1005e00088dd0046000446e800f0016000c00c88ad002e17342f585e3123e21540c28929042613bc4978075046e21e200bc00111ba09ec109800306a60d4422e893105ee172c30e88c5055e0c743a1871d0056005c10a85c902a2215448f8185064d00ae2a5854510f2395c48f4019801e002c00080030bde117400c85ab0b5208543d085c88033) (ReplayFast.packedGroup 6 0x404a003c5910afa00ec748800700163172003ce9100760164003805a802337e47488c5a801f358c01d8011003636740268021209200542d1800f00aa0dc488a8e790c521d4c03484610091005601d9049002a388471691150c6218a40348e4880433c8401d8c7b17f631bc2d18373008e42ec0108465008a1d2a026c01b00763154824801d06f240843a98461002a44543148069009337640248dfa802b412402a40119ac6004400d8015007641246db8055003f007c0968df8803f0dcc7124015807631fc63d8c6f1892011c1b9812d004206f400a401b9d22314a008cd6309a20044268834d1ac63c8401d801f0036126c031904900ca06240268379169a091c70f40659a46324c25d8d1080c731fc5fd84bb18dd006e6e180191b66006c681401f89a20d346b18f210076110c7488479003e1284031818906f22e6457d8b950b5e08ec11b8683153a2e2459c81af054204643a240639d2213441a6803b037a072c5a2904b06fa0de45cc85af2196195487f401f989a2fc46228c070037006c8108f6b003d016e0f6805a800f169400340619ac601760358cc280b716947e840598b1e1644644402980523292028c1cb0775010628d8581081601043c6876f220614d2021c1cb222900060218051009e0e2c000405787c240ea02ac1cb1bb5014e08180f71a51012e31a84a106b6012c3a983832201012e808835a8093128429e4047875e0dcc78790ba808b1d5c1b183c306c100ee011803b1b9500f61bc8e3280770f1c0368cc08073038c3b98f78806f119c712403388ce379a006cfdf0ee20032003c47d0672001c0e690ca800f11f432a800680630f8c0488f78805f19dc23d86d8805b3c6c23389d68047403c6298073004600146e5402b848e024a014c47119ad00960358d628047403c8318c52801f39bc01d8f530186032c7348201001d0046062900c801701ec1a0800b0e92444409586030402434c2618010804341a46384019800a32da00bc4711ac500562d68fd08027001467140118b4a398a007cf510f7500362048467085d002e2078f928003000403e8fab01ba105c0a281bf015202bc7cb8f15013100260028cae800f0ce436d4003839604b2000c00d0016000400185b7000e419c01a400180320694006800900060d3c1be850309a2005410a80110002004c2f7800f0bba0084348881f002e0acc16488cf091e0b72010c867128e08b40cf8110802f255c4318943103e0bdc141822d033e056c7574013869e00341be850309a2077c00a8009042a004c00b8691126e218c4a188b50506025a00bc00d069e0df428184d103be15f449d802d10cd004e0068009069e0df428181df002a085418d80130d2224ec4338947033e04f2009c81f058a22d2000c00d00060d3c1be850309a2077c00a857d0c5219a422e85ef002e0084000893710c6250c40f801311690086001800d08ba17bc0058e650cd20d3c1be850309a2077c00a857d0c5220e441b88270fe2004c41640178006003422e85ef0d5e19a41a7837d0a0613440ef80150afa18a44468899112e21243fd8013858a04d2000c01505ea054c1438003001a0d3c005837d08ba0e9c2f785cd0a06001c00986af035a035c1c4803300a2134400082210af239a41888017063a1d0c3d785fe802f0ab484f82b08023002c006800900060d3c1be850309a2005410a8001002224244298905101602141438691045a067c48781b91cca1abc06b845d0c5e1c2c3838833112217bc376874305ea015c04f8077081a0c72007c015001a002410a800306a6003c34889370a8a3fd2007c00d0006117400785091275003e001845d001e24ea00ac00d0002000c00a85ed11b200242f588df06aa235c02488e50bde22941408017069e0df4281884f11c2067c401808d00fd005600680210002002402488e5004a142446f85d10a062384427819f0516005c00185ff027a1ecc00a87090a96011c0db40218002213c000802511ae008c470800d0012002c02488e500060a2c289802f02fe097438687b700ca0082011c001001a002c00184fb0046237a012d1170002003c46f800b0006235c011c3550043018c46c4017801a0004004804900060d4c26880170bd60ef200bc8e50c82237a007c00d00060d4c1de400d801e003426880590005003e00684d100120e5a006c00d0012002c00080030042008c45288df001e036c83388d90fbe018400b884e801f00040068023114a003c00482150016000c1ec88e50c2e39941408019105e236420a88db014e1da42218fef0cfa1eac17783150e4a223c0ce884e8047003c00482150d4e000c005800d0042008c732823308ba178c41e8937116a0e44003805b00020d4c1a783a710c606146d0850f1cbe227c12080571961008e1198009042a1a54005800100060f6449d88b901b6419c48787ef002e219a010c00f0012085400580010006001c2f5845d07b2419c019400f8002238c001800b00120854007894b0d222544732883b05ea054c30b800d116609ec00c8907082a245c05387691fde110c3db8eb10cfa3b044658315055e04bc18e401980de002a007c00d1166002400580010006036c83389070fd2003c49a806110be005e0c280a0801f000c00590670fd2002406d89070bc60034459800106a60d44030885f0142172c0bf80210a9a28ca006c009042a))) (q (q (ReplayFast.packedGroup 4 0x359a005c00b03a641246ef8f9f1b42003c0068d14801f3a446fa400d83960f8c084804a8017074c7cf800b20923a44007800d1bb1003e1bc858f0762344c23391131a0100361bc80391bcd002e6fe81d309320de42c790491bba3a447cf800b1a0a162c68e400b806237ca004c6350019001e01d8c5303a6314c0049053000a006c0038d630016005c007801100d63352008c00500d615048248cbe801f00140358cb48017001402e400798a6002482480071bb2366c829800f0c6a004400180430afa16446f7800b1be1004631a8371042e04c407b80410eb1003e093800f015a3c5a003c1490012414c003400998a6006c00880130012013c0eb8dd88013013c31a8005037a00240138471020614ec035910e804f009c1bc8d84804f042c88a4009801201ac6ad4021820633ca009c013009e075c6ed4013807a447c00c8e7903961d4c3a784610ec6004c0358d6480270014009858f00520e0200cc01900d6357200ac00500c10046629801b209200446ec804f1f3e06f41a6911f07d60054013802106e20de401a8d151b4202d4084802a8043447c010858f1bd5008608980311a01005688f8b9d06fa2e3c1f18d068023006c6f3400fa09207fa003cd630076003c2be85810b1e164400880071bea37ec005cf530682108401781fd0c06) (ReplayFast.packedGroup 3 0x3d341b880568017414c6f24009a0923a4401f83731b3600746ec8de70066102402f86352076430c68340038012160428d803f20a63a44824800300163a2470d8db10f1a0142005d0491d22156c8298e1d1b66072c00f40038b02146c01f8373049e36dc0018dd88013414c8248ddd0dc6000c6cf4001800e314c01d800b0002084c6b4806b06dd00060e983790b1e002c00783b100023a44824802d22263662000c00f07620de42c7800b06fe00447488013000200b4889801900a60022009c3b106f2163c00984670012444c010401387620de42c78d0319f611b4889401186f200e47488014801f002c1bf8cc500d6)) (q (ReplayFast.packedGroup 1 0xe0338001807600040028cc08003314c0e9800718a600040018de9004a414c7489049001200dc6d8800b1bb2102400e90530c6a00347158d0f0262) (ReplayFast.packedGroup 0 0x8c6f6800100e20004002837f00063292002c1250075))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27466 : (runProg 6 (evenMask 217) (s27466,get4 s27466 0) p27466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h44 h66 h68 h78 h84 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u34 := (R (R (R (R (R Z7590 u21 21) u44 44) u85 85) u98 98) u108 108)
  have u40 := (R (R (R (R (R Z7605 u21 21) u44 44) u85 85) u104 104) u108 108)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u38 := (R u40 (R u37 (R u34 Z1906 34) 37) 40)
  have good : Claims4 f s27466 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4144 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1183,(R Z5176 u78 78),Z1183,Z1183⟩,⟨(R (R Z2220 u108 108) u123 123),Z6899,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z3089,(R (R Z7627 u21 21) u85 85),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z450 65),Z4356,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1398 27),(R Z5334 u84 84),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2484 u108 108),Z7026,(R Z2484 u108 108),(R Z2484 u108 108)⟩,(R Z3263 u123 123)⟩,⟨⟨Z686,Z4596,Z686,Z686⟩,⟨(R u27 Z1571 27),Z5471,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2678,(R (R Z7208 u44 44) u108 108),Z2678,Z2678⟩,Z3495⟩,⟨⟨Z894,(R (R Z5079 u78 78) u84 84),Z894,Z894⟩,⟨(R u37 Z1880 37),Z5703,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u40 Z2862 40),(R (R Z7468 u44 44) u108 108),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4182 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u8 Z1209 8),(R Z5193 u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2336,(R (R Z6925 u44 44) u108 108),Z2336,Z2336⟩,⟨(R u121 Z3144 121),Z7719,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z512,Z4416,Z512,Z512⟩,⟨(R (R Z1473 u21 21) u25 25),(R Z5378 u84 84),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R u34 Z2560 34),Z7070,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3279⟩,⟨⟨Z747,Z4656,Z747,Z747⟩,⟨Z1630,Z5496,Z1630,Z1630⟩,⟨(R u101 Z2732 101),Z7280,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3569⟩,⟨⟨(R u27 Z954 27),(R Z5097 u78 78),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),Z5783,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2890,(R (R Z7497 u21 21) u85 85),Z2890,Z2890⟩,Z3833⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4252,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5249,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2381 u78 78),(R (R Z6946 u21 21) u85 85),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3186,(R (R Z7829 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u68 Z593 68),Z4480,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1510,(R Z5408 u84 84),Z1510,Z1510⟩,⟨Z2624,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2624,Z2624⟩,Z3302⟩,⟨⟨Z773,Z4698,Z773,Z773⟩,⟨Z1652,Z5570,Z1652,Z1652⟩,⟨Z2781,(R (R Z7336 u44 44) u108 108),Z2781,Z2781⟩,Z3615⟩,⟨⟨Z1108,(R Z5115 u78 78),Z1108,Z1108⟩,⟨(R u101 Z1997 101),Z5824,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2932 121),Z7554,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3875⟩⟩,⟨⟨⟨Z352,(R Z4302 u84 84),Z352,Z352⟩,⟨(R u27 Z1364 27),Z5312,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2433,Z6976,Z2433,Z2433⟩,Z3207⟩,⟨⟨(R Z669 u78 78),Z4536,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1537,Z5443,Z1537,Z1537⟩,⟨Z2655,Z7158,Z2655,Z2655⟩,Z3341⟩,⟨⟨(R u8 Z795 8),(R Z5059 u78 78),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1787 u33 33),Z5680,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2815,(R (R Z7412 u21 21) u85 85),Z2815,Z2815⟩,Z3690⟩,⟨⟨Z1140,(R Z5154 u78 78),Z1140,Z1140⟩,⟨Z2117,Z5864,Z2117,Z2117⟩,⟨(R u57 Z2956 57),(R (R Z7585 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4154 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1195 u85 85),(R Z5180 u78 78),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z6904 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7667 u44 44) u108 108),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z472,Z4364,Z472,Z472⟩,⟨(R u27 Z1402 27),(R Z5339 u84 84),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),Z7033,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3267⟩,⟨⟨Z690,Z4612,Z690,Z690⟩,⟨(R u91 Z1585 91),Z5478,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2685,(R (R Z7231 u44 44) u108 108),Z2685,Z2685⟩,Z3512⟩,⟨⟨Z906,(R (R Z5084 u78 78) u84 84),Z906,Z906⟩,⟨(R u101 Z1890 101),Z5711,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2868,(R (R Z7473 u44 44) u108 108),Z2868,Z2868⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4196,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1214,(R Z5204 u84 84),Z1214,Z1214⟩,⟨Z2348,Z6932,Z2348,Z2348⟩,⟨Z3158,(R (R Z7778 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z544 91),Z4436,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1496 u89 89),(R Z5385 u84 84),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2578,Z7077,Z2578,Z2578⟩,Z3283⟩,⟨⟨Z755,Z4664,Z755,Z755⟩,⟨Z1635,Z5503,Z1635,Z1635⟩,⟨Z2753,(R (R Z7294 u21 21) u85 85),Z2753,Z2753⟩,Z3575⟩,⟨⟨(R u91 Z980 91),(R Z5101 u78 78),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1941 101),Z5800,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2898,Z7506,Z2898,Z2898⟩,Z3854⟩⟩,⟨⟨⟨Z247,(R Z4260 u84 84),Z247,Z247⟩,⟨(R Z1329 u25 25),Z5255,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2392,Z6953,Z2392,Z2392⟩,⟨Z3193,Z7839,Z3193,Z3193⟩⟩,⟨⟨(R u68 Z605 68),Z4496,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1514,(R Z5412 u84 84),Z1514,Z1514⟩,⟨(R Z2641 u123 123),(R (R Z7104 u21 21) u85 85),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3306⟩,⟨⟨Z777,Z4710,Z777,Z777⟩,⟨Z1656,Z5586,Z1656,Z1656⟩,⟨Z2792,(R (R Z7363 u44 44) u108 108),Z2792,Z2792⟩,Z3620⟩,⟨⟨Z1112,(R Z5129 u78 78),Z1112,Z1112⟩,⟨(R u40 Z2028 40),Z5849,(R u40 Z2028 40),(R u40 Z2028 40)⟩,⟨(R u121 Z2942 121),(R (R Z7567 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4314,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5318 u84 84),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2438,Z6986,Z2438,Z2438⟩,Z3211⟩,⟨⟨Z674,Z4552,Z674,Z674⟩,⟨Z1548,Z5447,Z1548,Z1548⟩,⟨Z2659,Z7173,Z2659,Z2659⟩,Z3378⟩,⟨⟨Z810,(R Z5065 u78 78),Z810,Z810⟩,⟨Z1801,Z5688,Z1801,Z1801⟩,⟨Z2837,(R (R Z7419 u21 21) u85 85),Z2837,Z2837⟩,Z3716⟩,⟨⟨(R Z1144 u85 85),(R Z5159 u78 78),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5871,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2976 121),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4164 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1200 u85 85),(R Z5184 u78 78),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2307 101),Z6911,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3106 57),(R (R Z7671 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z484,Z4388,Z484,Z484⟩,⟨(R u91 Z1423 91),(R Z5357 u84 84),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2525 121),Z7042,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3271⟩,⟨⟨Z724,Z4624,Z724,Z724⟩,⟨(R u91 Z1592 91),Z5484,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2696 u84 84),Z7259,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3538⟩,⟨⟨Z927,(R Z5088 u78 78),Z927,Z927⟩,⟨(R u101 Z1894 101),Z5757,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u40 Z2873 40),Z7478,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3813⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4216,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u8 Z1220 8),Z5214,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2354 u38 38),Z6937,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3173,(R (R Z7818 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z557 91),Z4452,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,(R Z5397 u84 84),Z1502,Z1502⟩,⟨(R Z2590 u98 98),Z7083,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3293⟩,⟨⟨Z760,Z4672,Z760,Z760⟩,⟨Z1642,Z5508,Z1642,Z1642⟩,⟨Z2768,Z7301,Z2768,Z2768⟩,Z3589⟩,⟨⟨(R Z1010 u4 4),(R Z5107 u78 78),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5808,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨(R Z2908 u104 104),(R (R Z7532 u44 44) u108 108),(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z3861⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R Z4276 u84 84),(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z1350,Z5281,Z1350,Z1350⟩,⟨Z2415,(R (R Z6960 u21 21) u85 85),Z2415,Z2415⟩,Z3197⟩,⟨⟨Z621,Z4506,Z621,Z621⟩,⟨Z1519,(R Z5417 u84 84),Z1519,Z1519⟩,⟨Z2647,Z7115,Z2647,Z2647⟩,Z3310⟩,⟨⟨Z783,Z4720,Z783,Z783⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5669,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2801,Z7383,Z2801,Z2801⟩,Z3637⟩,⟨⟨Z1132,(R Z5135 u78 78),Z1132,Z1132⟩,⟨(R u40 (R Z2032 u38 38) 40),Z5853,(R u40 (R Z2032 u38 38) 40),(R u40 (R Z2032 u38 38) 40)⟩,⟨(R u57 Z2948 57),(R (R Z7574 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),Z4324,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R u91 Z1387 91),(R Z5322 u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u40 Z2450 40),(R (R Z7016 u44 44) u108 108),(R u40 Z2450 40),(R u40 Z2450 40)⟩,(R Z3234 u59 59)⟩,⟨⟨Z678,Z4568,Z678,Z678⟩,⟨(R u27 Z1554 27),Z5452,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2663,Z7182,Z2663,Z2663⟩,Z3432⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5069 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1818,Z5692,Z1818,Z1818⟩,⟨Z2853,(R (R Z7427 u44 44) u108 108),Z2853,Z2853⟩,Z3743⟩,⟨⟨Z1148,(R Z5164 u78 78),Z1148,Z1148⟩,⟨(R (R Z2169 u98 98) u108 108),Z6887,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2980 121),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4174 u78 78),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1205,(R Z5189 u78 78),Z1205,Z1205⟩,⟨(R u101 Z2317 101),Z6917,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),Z7685,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z4404,(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨(R u91 Z1430 91),(R Z5361 u84 84),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u34 Z2553 34),(R (R Z7061 u44 44) u108 108),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3275⟩,⟨⟨Z733,Z4640,Z733,Z733⟩,⟨Z1606,Z5491,Z1606,Z1606⟩,⟨Z2700,(R (R Z7276 u44 44) u108 108),Z2700,Z2700⟩,Z3563⟩,⟨⟨(R (R Z935 u66 66) u84 84),(R Z5092 u78 78),(R (R Z935 u66 66) u84 84),(R (R Z935 u66 66) u84 84)⟩,⟨(R u101 Z1898 101),Z5775,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2881,(R (R Z7490 u21 21) u85 85),Z2881,Z2881⟩,Z3824⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),Z4236,(R (R u68 (R Z191 u66 66) 68) u84 84),(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,⟨Z1236,Z5219,Z1236,Z1236⟩,⟨(R Z2377 u78 78),Z6942,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3180,(R (R Z7823 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨(R Z588 u44 44),Z4468,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1506,(R Z5404 u84 84),Z1506,Z1506⟩,⟨Z2594,Z7091,Z2594,Z2594⟩,Z3298⟩,⟨⟨Z768,Z4688,Z768,Z768⟩,⟨Z1648,Z5545,Z1648,Z1648⟩,⟨(R Z2777 u38 38),Z7311,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3595⟩,⟨⟨(R Z1014 u4 4),(R Z5111 u78 78),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1971 37),Z5814,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2915 57),(R (R Z7547 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3866⟩⟩,⟨⟨⟨(R Z347 u72 72),(R Z4294 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1355 u89 89),Z5299,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2429,(R (R Z6968 u21 21) u85 85),Z2429,Z2429⟩,Z3202⟩,⟨⟨Z660,Z4520,Z660,Z660⟩,⟨Z1530,Z5428,Z1530,Z1530⟩,⟨Z2651,(R (R Z7153 u44 44) u108 108),Z2651,Z2651⟩,Z3315⟩,⟨⟨Z789,Z4730,Z789,Z789⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5676,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨Z2805,Z7400,Z2805,Z2805⟩,Z3661⟩,⟨⟨Z1136,(R Z5150 u78 78),Z1136,Z1136⟩,⟨(R u121 Z2100 121),Z5857,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4344,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,(R Z5326 u84 84),Z1394,Z1394⟩,⟨Z2465,Z7022,Z2465,Z2465⟩,Z3257⟩,⟨⟨Z682,Z4584,Z682,Z682⟩,⟨(R u27 Z1564 27),Z5466,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2667,(R (R Z7195 u44 44) u108 108),Z2667,Z2667⟩,Z3441⟩,⟨⟨(R u65 Z866 65),(R (R Z5073 u78 78) u84 84),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u40 (R u34 Z1830 34) 40),Z5697,(R u40 (R u34 Z1830 34) 40),(R u40 (R u34 Z1830 34) 40)⟩,⟨Z2857,Z7431,Z2857,Z2857⟩,Z3760⟩,⟨⟨Z1173,(R Z5171 u78 78),Z1173,Z1173⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z6894 u44 44) u108 108),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R Z7621 u21 21) u85 85),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩,(R Z4132 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4148 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1184,(R Z5177 u78 78),Z1184,Z1184⟩,⟨(R (R Z2221 u108 108) u123 123),Z6901,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z3096,(R (R Z7629 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨(R Z455 u89 89),Z4358,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1399 27),(R Z5336 u84 84),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7030,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3264⟩,⟨⟨Z687,Z4600,Z687,Z687⟩,⟨(R u27 Z1572 27),Z5472,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2679,Z7209,Z2679,Z2679⟩,Z3508⟩,⟨⟨Z896,(R (R Z5081 u78 78) u84 84),Z896,Z896⟩,⟨(R u37 Z1885 37),Z5705,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2863,(R (R Z7469 u44 44) u108 108),Z2863,Z2863⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4184 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u8 Z1211 8),(R Z5194 u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2341,Z6926,Z2341,Z2341⟩,⟨(R u121 Z3149 121),Z7721,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4420,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1483,(R Z5379 u84 84),Z1483,Z1483⟩,⟨Z2563,Z7071,Z2563,Z2563⟩,Z3280⟩,⟨⟨Z749,Z4658,Z749,Z749⟩,⟨Z1631,Z5498,Z1631,Z1631⟩,⟨(R u101 Z2734 101),Z7281,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3570⟩,⟨⟨(R u91 Z973 91),(R Z5098 u78 78),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1904 101),Z5784,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2892,(R (R Z7498 u21 21) u85 85),Z2892,Z2892⟩,Z3835⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4254 u84 84),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5250,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2382,Z6948,Z2382,Z2382⟩,⟨Z3187,(R (R Z7830 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨(R u68 Z596 68),Z4486,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1511,(R Z5409 u84 84),Z1511,Z1511⟩,⟨Z2627,(R (R Z7101 u21 21) u85 85),Z2627,Z2627⟩,Z3303⟩,⟨⟨Z774,Z4700,Z774,Z774⟩,⟨Z1653,Z5574,Z1653,Z1653⟩,⟨Z2788,Z7337,Z2788,Z2788⟩,Z3616⟩,⟨⟨Z1109,(R Z5116 u78 78),Z1109,Z1109⟩,⟨(R u101 Z1998 101),Z5839,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),Z7555,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z4304 u84 84),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u27 Z1371 27),(R Z5313 u84 84),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2434,Z6978,Z2434,Z2434⟩,Z3208⟩,⟨⟨Z670,Z4540,Z670,Z670⟩,⟨Z1539,Z5444,Z1539,Z1539⟩,⟨Z2656,Z7159,Z2656,Z2656⟩,Z3372⟩,⟨⟨Z796,(R Z5061 u78 78),Z796,Z796⟩,⟨(R Z1788 u33 33),Z5683,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2824,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),Z2824,Z2824⟩,Z3691⟩,⟨⟨Z1141,(R Z5155 u78 78),Z1141,Z1141⟩,⟨(R u34 Z2135 34),Z5866,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2973 121),(R (R Z7587 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4156 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1196 u85 85),(R Z5181 u78 78),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2285 37),Z6905,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7668 u44 44) u108 108),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z475,Z4368,Z475,Z475⟩,⟨(R u27 Z1403 27),(R Z5353 u84 84),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2516 121),Z7035,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3268⟩,⟨⟨Z691,Z4614,Z691,Z691⟩,⟨(R u91 Z1586 91),Z5479,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2687,Z7232,Z2687,Z2687⟩,Z3514⟩,⟨⟨Z908,(R (R Z5085 u78 78) u84 84),Z908,Z908⟩,⟨(R u101 Z1891 101),Z5737,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u40 Z2869 40),Z7474,(R u40 Z2869 40),(R u40 Z2869 40)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4200,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1217 8),(R Z5205 u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2350 u38 38),(R (R Z6933 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3160,(R (R Z7780 u44 44) u108 108),Z3160,Z3160⟩⟩,⟨⟨(R u91 Z548 91),Z4440,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5386 u84 84),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2580,Z7078,Z2580,Z2580⟩,Z3284⟩,⟨⟨Z757,Z4666,Z757,Z757⟩,⟨Z1636,Z5505,Z1636,Z1636⟩,⟨Z2755,Z7295,Z2755,Z2755⟩,Z3577⟩,⟨⟨(R u91 Z982 91),(R Z5103 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5803,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2900,Z7509,Z2900,Z2900⟩,Z3858⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z4264 u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1330 u25 25),Z5256,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2401,Z6956,Z2401,Z2401⟩,⟨Z3194,Z7840,Z3194,Z3194⟩⟩,⟨⟨(R u68 Z608 68),Z4500,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1516,(R Z5413 u84 84),Z1516,Z1516⟩,⟨(R Z2642 u123 123),Z7112,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3307⟩,⟨⟨Z778,Z4712,Z778,Z778⟩,⟨Z1657,Z5587,Z1657,Z1657⟩,⟨Z2794,(R (R Z7377 u44 44) u108 108),Z2794,Z2794⟩,Z3632⟩,⟨⟨Z1113,(R Z5131 u78 78),Z1113,Z1113⟩,⟨(R u40 (R u8 Z2029 8) 40),Z5850,(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,Z3881⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),Z4316,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u91 Z1379 91),(R Z5319 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u40 Z2443 40),Z6988,(R u40 Z2443 40),(R u40 Z2443 40)⟩,Z3219⟩,⟨⟨Z675,Z4556,Z675,Z675⟩,⟨(R Z1551 u78 78),Z5448,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2660,Z7176,Z2660,Z2660⟩,Z3380⟩,⟨⟨Z813,(R Z5066 u78 78),Z813,Z813⟩,⟨Z1811,Z5689,Z1811,Z1811⟩,⟨Z2839,(R (R Z7420 u21 21) u85 85),Z2839,Z2839⟩,Z3719⟩,⟨⟨(R Z1145 u85 85),(R Z5161 u78 78),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5872,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2977 121),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4168 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1201,(R Z5185 u78 78),Z1201,Z1201⟩,⟨(R u101 Z2310 101),Z6914,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3112 57),Z7673,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z485,Z4392,Z485,Z485⟩,⟨(R u91 Z1424 91),(R Z5358 u84 84),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2529 121),Z7047,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3272⟩,⟨⟨Z726,Z4628,Z726,Z726⟩,⟨(R u91 Z1596 91),Z5485,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2697 u84 84),(R (R Z7272 u44 44) u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3539⟩,⟨⟨(R (R Z930 u66 66) u84 84),(R Z5089 u78 78),(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u101 Z1895 101),Z5759,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u40 Z2875 40),Z7482,(R u40 Z2875 40),(R u40 Z2875 40)⟩,Z3816⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),Z4220,(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84)⟩,⟨(R u8 Z1221 8),Z5215,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2358,(R (R Z6939 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3174,(R (R Z7819 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z560,Z4456,Z560,Z560⟩,⟨Z1503,(R Z5399 u84 84),Z1503,Z1503⟩,⟨(R Z2591 u98 98),Z7084,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3294⟩,⟨⟨Z761,Z4676,Z761,Z761⟩,⟨Z1643,Z5525,Z1643,Z1643⟩,⟨Z2771,Z7303,Z2771,Z2771⟩,Z3591⟩,⟨⟨Z1011,(R Z5108 u78 78),Z1011,Z1011⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5811,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨(R Z2909 u104 104),Z7533,(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z4280 u84 84),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1352,Z5282,Z1352,Z1352⟩,⟨Z2418,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z2418,Z2418⟩,Z3198⟩,⟨⟨Z640,Z4508,Z640,Z640⟩,⟨Z1520,Z5419,Z1520,Z1520⟩,⟨Z2648,Z7122,Z2648,Z2648⟩,Z3311⟩,⟨⟨(R u8 Z785 8),Z4724,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5673,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2802,Z7384,Z2802,Z2802⟩,Z3639⟩,⟨⟨Z1133,(R Z5136 u78 78),Z1133,Z1133⟩,⟨Z2064,Z5854,Z2064,Z2064⟩,⟨(R u57 Z2949 57),(R (R Z7575 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u40 (R u8 Z369 8) 40),Z4328,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u91 Z1388 91),(R Z5323 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2451,(R (R Z7018 u44 44) u108 108),Z2451,Z2451⟩,(R Z3236 u59 59)⟩,⟨⟨Z679,Z4572,Z679,Z679⟩,⟨(R u27 Z1558 27),Z5453,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2664,Z7188,Z2664,Z2664⟩,Z3433⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z5070 u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u40 (R u34 Z1819 34) 40),Z5693,(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,⟨Z2854,Z7428,Z2854,Z2854⟩,Z3746⟩,⟨⟨Z1154,(R Z5165 u78 78),Z1154,Z1154⟩,⟨Z2170,(R (R Z6888 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u121 Z2981 121),(R (R Z7618 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4126 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4176 u78 78),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1206,(R Z5190 u78 78),Z1206,Z1206⟩,⟨(R u101 Z2320 101),(R (R Z6919 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),(R (R Z7698 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z4406,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨Z1450,(R Z5362 u84 84),Z1450,Z1450⟩,⟨Z2554,Z7062,Z2554,Z2554⟩,Z3276⟩,⟨⟨Z737,Z4644,Z737,Z737⟩,⟨Z1621,Z5492,Z1621,Z1621⟩,⟨(R u37 Z2703 37),(R (R Z7277 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3564⟩,⟨⟨Z936,(R Z5093 u78 78),Z936,Z936⟩,⟨(R u101 Z1899 101),Z5776,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2886,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z2886,Z2886⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),Z4240,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84)⟩,⟨Z1242,Z5220,Z1242,Z1242⟩,⟨(R Z2378 u78 78),Z6943,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3181,(R (R Z7825 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4472,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1507,(R Z5405 u84 84),Z1507,Z1507⟩,⟨Z2600,Z7092,Z2600,Z2600⟩,Z3299⟩,⟨⟨Z770,Z4692,Z770,Z770⟩,⟨Z1649,Z5552,Z1649,Z1649⟩,⟨(R Z2778 u38 38),Z7314,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3596⟩,⟨⟨(R Z1015 u4 4),(R Z5112 u78 78),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1972 37),Z5815,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2923 57),(R (R Z7549 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3868⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z4296 u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1356 u89 89),Z5305,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2430,(R (R Z6969 u21 21) u85 85),Z2430,Z2430⟩,Z3203⟩,⟨⟨(R Z665 u78 78),Z4524,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1531,Z5429,Z1531,Z1531⟩,⟨Z2652,(R (R Z7154 u44 44) u108 108),Z2652,Z2652⟩,Z3316⟩,⟨⟨(R u8 Z791 8),Z4732,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5677,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2806,(R (R Z7404 u44 44) u108 108),Z2806,Z2806⟩,Z3663⟩,⟨⟨Z1137,(R Z5151 u78 78),Z1137,Z1137⟩,⟨(R u121 Z2102 121),Z5860,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2953 57),(R (R Z7582 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1395 27),(R Z5328 u84 84),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2471,Z7023,Z2471,Z2471⟩,(R Z3259 u123 123)⟩,⟨⟨Z683,Z4588,Z683,Z683⟩,⟨(R u27 Z1565 27),Z5467,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2674,Z7196,Z2674,Z2674⟩,Z3456⟩,⟨⟨(R u65 Z872 65),(R (R Z5074 u78 78) u84 84),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u68 Z1854 68),Z5699,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2858,Z7438,Z2858,Z2858⟩,Z3762⟩,⟨⟨Z1180,(R Z5172 u78 78),Z1180,Z1180⟩,⟨Z2207,Z6895,Z2207,Z2207⟩,⟨(R Z3074 u59 59),(R (R Z7622 u21 21) u85 85),(R Z3074 u59 59),(R Z3074 u59 59)⟩,(R Z4136 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4150 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,(R Z5178 u78 78),Z1193,Z1193⟩,⟨(R Z2222 u123 123),Z6902,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7630 u21 21) u85 85),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z459,Z4360,Z459,Z459⟩,⟨(R u27 Z1400 27),(R Z5337 u84 84),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7031,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3265⟩,⟨⟨Z688,Z4604,Z688,Z688⟩,⟨(R u91 Z1580 91),Z5473,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2681,Z7210,Z2681,Z2681⟩,Z3509⟩,⟨⟨Z898,(R (R Z5082 u78 78) u84 84),Z898,Z898⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5706,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u40 Z2865 40),(R (R Z7470 u44 44) u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4188 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1212,(R Z5196 u84 84),Z1212,Z1212⟩,⟨Z2342,Z6927,Z2342,Z2342⟩,⟨(R u121 Z3150 121),(R (R Z7776 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4428,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5383 u84 84),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2568,(R (R Z7075 u44 44) u108 108),Z2568,Z2568⟩,Z3281⟩,⟨⟨Z752,Z4660,Z752,Z752⟩,⟨Z1632,Z5500,Z1632,Z1632⟩,⟨(R u101 Z2738 101),Z7282,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3572⟩,⟨⟨(R u91 Z977 91),(R Z5099 u78 78),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1939 101),Z5796,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2894,(R (R Z7500 u21 21) u85 85),Z2894,Z2894⟩,Z3837⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4256 u84 84),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1307,Z5251,Z1307,Z1307⟩,⟨Z2388,Z6950,Z2388,Z2388⟩,⟨Z3188,(R (R Z7831 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u68 Z602 68),Z4488,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1512,(R Z5410 u84 84),Z1512,Z1512⟩,⟨Z2630,(R (R Z7102 u21 21) u85 85),Z2630,Z2630⟩,Z3304⟩,⟨⟨Z775,Z4704,Z775,Z775⟩,⟨Z1654,Z5583,Z1654,Z1654⟩,⟨Z2790,Z7347,Z2790,Z2790⟩,Z3618⟩,⟨⟨Z1110,(R Z5127 u78 78),Z1110,Z1110⟩,⟨(R u101 Z1999 101),Z5841,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2939 121),Z7559,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3877⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z4308 u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1372 27),(R Z5315 u84 84),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2435,Z6979,Z2435,Z2435⟩,Z3209⟩,⟨⟨Z672,Z4544,Z672,Z672⟩,⟨Z1541,Z5445,Z1541,Z1541⟩,⟨Z2657,Z7162,Z2657,Z2657⟩,Z3375⟩,⟨⟨(R u8 Z797 8),(R Z5063 u78 78),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1797,Z5686,Z1797,Z1797⟩,⟨Z2830,(R (R Z7417 u21 21) u85 85),Z2830,Z2830⟩,Z3694⟩,⟨⟨(R Z1142 u85 85),(R Z5156 u78 78),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2140 u44 44),Z5868,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7599 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4160 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1197 u85 85),(R Z5182 u78 78),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2291 37),Z6906,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7669 u44 44) u108 108),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z478,Z4372,Z478,Z478⟩,⟨(R u27 Z1404 27),(R Z5354 u84 84),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2519 121),Z7037,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3269⟩,⟨⟨Z694,Z4616,Z694,Z694⟩,⟨(R u91 Z1590 91),Z5480,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2690,Z7242,Z2690,Z2690⟩,Z3515⟩,⟨⟨Z914,(R (R Z5086 u78 78) u84 84),Z914,Z914⟩,⟨(R u101 Z1892 101),Z5754,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2870,Z7475,Z2870,Z2870⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4204,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1218 8),Z5212,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2351 u38 38),Z6934,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3167,Z7783,Z3167,Z3167⟩⟩,⟨⟨(R u91 Z554 91),Z4444,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,(R Z5388 u84 84),Z1500,Z1500⟩,⟨(R Z2588 u98 98),Z7079,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3291⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨Z1640,Z5506,Z1640,Z1640⟩,⟨Z2764,Z7296,Z2764,Z2764⟩,Z3578⟩,⟨⟨(R Z985 u84 84),(R Z5105 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1958,Z5805,Z1958,Z1958⟩,⟨Z2903,Z7510,Z2903,Z2903⟩,Z3859⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4268 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1331 u25 25),Z5257,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2411,Z6957,Z2411,Z2411⟩,⟨Z3195,Z7847,Z3195,Z3195⟩⟩,⟨⟨(R Z614 u108 108),Z4502,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1517,(R Z5414 u84 84),Z1517,Z1517⟩,⟨(R Z2644 u123 123),Z7113,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3308⟩,⟨⟨(R u8 Z779 8),Z4716,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1658,Z5611,Z1658,Z1658⟩,⟨Z2797,(R (R Z7378 u44 44) u108 108),Z2797,Z2797⟩,Z3633⟩,⟨⟨Z1114,(R Z5132 u78 78),Z1114,Z1114⟩,⟨(R u40 (R u8 Z2030 8) 40),Z5851,(R u40 (R u8 Z2030 8) 40),(R u40 (R u8 Z2030 8) 40)⟩,⟨Z2946,(R (R Z7572 u21 21) u85 85),Z2946,Z2946⟩,Z3882⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),Z4320,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u91 Z1380 91),(R Z5320 u84 84),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u40 Z2444 40),Z6990,(R u40 Z2444 40),(R u40 Z2444 40)⟩,(R Z3232 u59 59)⟩,⟨⟨Z676,Z4560,Z676,Z676⟩,⟨(R Z1552 u78 78),Z5450,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2661,Z7177,Z2661,Z2661⟩,Z3397⟩,⟨⟨Z822,(R Z5067 u78 78),Z822,Z822⟩,⟨Z1814,Z5690,Z1814,Z1814⟩,⟨Z2841,(R (R Z7421 u21 21) u85 85),Z2841,Z2841⟩,Z3722⟩,⟨⟨(R Z1146 u85 85),(R Z5162 u78 78),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6884,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4170 u78 78),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1202,(R Z5187 u78 78),Z1202,Z1202⟩,⟨(R u101 Z2311 101),Z6915,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3118 57),Z7682,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z488,Z4396,Z488,Z488⟩,⟨(R u91 Z1426 91),(R Z5359 u84 84),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2537,Z7053,Z2537,Z2537⟩,Z3273⟩,⟨⟨Z728,Z4632,Z728,Z728⟩,⟨(R u91 Z1597 91),Z5487,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2698 u84 84),(R (R Z7274 u44 44) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3540⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R Z5090 u78 78),(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u101 Z1896 101),Z5768,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u40 Z2876 40),Z7488,(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3818⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4228,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1229,Z5216,Z1229,Z1229⟩,⟨Z2367,Z6940,Z2367,Z2367⟩,⟨Z3178,(R (R Z7820 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨Z565,Z4460,Z565,Z565⟩,⟨Z1504,(R Z5401 u84 84),Z1504,Z1504⟩,⟨(R Z2592 u98 98),(R (R Z7088 u44 44) u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3296⟩,⟨⟨Z764,Z4680,Z764,Z764⟩,⟨Z1646,Z5529,Z1646,Z1646⟩,⟨(R Z2774 u38 38),Z7304,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3593⟩,⟨⟨(R Z1012 u4 4),(R Z5109 u78 78),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1969 37),Z5812,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2910 u104 104),Z7537,(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z3863⟩⟩,⟨⟨⟨Z300,(R Z4288 u84 84),Z300,Z300⟩,⟨Z1353,Z5283,Z1353,Z1353⟩,⟨Z2421,(R (R Z6965 u21 21) u85 85),Z2421,Z2421⟩,Z3200⟩,⟨⟨Z643,Z4512,Z643,Z643⟩,⟨Z1527,Z5424,Z1527,Z1527⟩,⟨Z2649,(R (R Z7138 u44 44) u108 108),Z2649,Z2649⟩,Z3312⟩,⟨⟨(R u8 Z786 8),Z4726,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u34 Z1726 34),Z5674,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2803,Z7385,Z2803,Z2803⟩,Z3641⟩,⟨⟨Z1134,(R Z5137 u78 78),Z1134,Z1134⟩,⟨(R u57 Z2067 57),Z5855,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),(R (R Z7576 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u40 (R u8 Z373 8) 40),Z4332,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R u91 Z1390 91),(R Z5324 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2458 u44 44),(R (R Z7019 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3240⟩,⟨⟨Z680,Z4576,Z680,Z680⟩,⟨(R u27 Z1559 27),Z5464,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2665,(R (R Z7189 u21 21) u85 85),Z2665,Z2665⟩,Z3437⟩,⟨⟨Z830,(R Z5071 u78 78),Z830,Z830⟩,⟨(R u34 Z1821 34),Z5695,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2855,Z7429,Z2855,Z2855⟩,Z3756⟩,⟨⟨(R Z1169 u21 21),(R Z5168 u78 78),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6889,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2982 121),(R (R Z7619 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R (R Z4128 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4178 u78 78),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u8 Z1207 8),(R Z5191 u78 78),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2322 101),Z6920,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),Z7699,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z509 u66 66),Z4408,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z5376 u84 84),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u34 Z2557 34),Z7067,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3277⟩,⟨⟨Z739,Z4648,Z739,Z739⟩,⟨Z1627,Z5493,Z1627,Z1627⟩,⟨(R u37 Z2708 37),Z7278,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3566⟩,⟨⟨(R u27 Z941 27),(R Z5095 u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),Z5779,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2887,(R (R Z7495 u21 21) u85 85),Z2887,Z2887⟩,Z3830⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4244,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5221,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2379 u78 78),Z6944,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3183,(R (R Z7826 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4476,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1508,(R Z5406 u84 84),Z1508,Z1508⟩,⟨(R Z2616 u59 59),(R (R Z7095 u21 21) u85 85),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3300⟩,⟨⟨Z771,Z4694,Z771,Z771⟩,⟨Z1650,Z5556,Z1650,Z1650⟩,⟨(R Z2779 u38 38),(R (R Z7320 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3613⟩,⟨⟨Z1095,(R Z5113 u78 78),Z1095,Z1095⟩,⟨(R u101 Z1995 101),Z5816,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7550 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,Z3873⟩⟩,⟨⟨⟨(R Z349 u72 72),(R Z4298 u84 84),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1357 u89 89),Z5308,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2431,(R (R Z6970 u21 21) u85 85),Z2431,Z2431⟩,Z3204⟩,⟨⟨(R Z666 u78 78),Z4528,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1533,Z5431,Z1533,Z1533⟩,⟨Z2653,(R (R Z7155 u44 44) u108 108),Z2653,Z2653⟩,Z3337⟩,⟨⟨(R u8 Z792 8),(R (R Z5057 u78 78) u84 84),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1765,Z5678,Z1765,Z1765⟩,⟨Z2811,Z7405,Z2811,Z2811⟩,Z3666⟩,⟨⟨Z1138,(R Z5152 u78 78),Z1138,Z1138⟩,⟨(R u121 Z2106 121),Z5861,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2954 57),(R (R Z7583 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1396 27),(R Z5331 u84 84),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2477,Z7024,Z2477,Z2477⟩,(R Z3260 u123 123)⟩,⟨⟨Z684,Z4592,Z684,Z684⟩,⟨(R u27 Z1566 27),Z5468,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2675,Z7199,Z2675,Z2675⟩,Z3460⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z5076 u78 78) u84 84),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5700,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2859,Z7440,Z2859,Z2859⟩,Z3763⟩,⟨⟨Z1181,(R Z5174 u78 78),Z1181,Z1181⟩,⟨(R (R Z2217 u108 108) u123 123),Z6897,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7623 u21 21) u85 85),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩,(R Z4140 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4152 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1194,(R Z5179 u78 78),Z1194,Z1194⟩,⟨Z2276,Z6903,Z2276,Z2276⟩,⟨(R Z3100 u123 123),(R (R Z7632 u21 21) u85 85),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z471,Z4362,Z471,Z471⟩,⟨(R u27 Z1401 27),(R Z5338 u84 84),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2488,Z7032,Z2488,Z2488⟩,Z3266⟩,⟨⟨Z689,Z4608,Z689,Z689⟩,⟨(R u91 Z1584 91),Z5474,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2684,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2684,Z2684⟩,Z3510⟩,⟨⟨Z901,(R (R Z5083 u78 78) u84 84),Z901,Z901⟩,⟨(R u101 Z1889 101),Z5707,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u40 Z2867 40),(R (R Z7472 u44 44) u108 108),(R u40 Z2867 40),(R u40 Z2867 40)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4192 u84 84),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u8 Z1213 8),(R Z5199 u84 84),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2345,Z6928,Z2345,Z2345⟩,⟨Z3155,(R (R Z7777 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u27 Z531 27),Z4432,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5384 u84 84),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2574,Z7076,Z2574,Z2574⟩,Z3282⟩,⟨⟨Z754,Z4662,Z754,Z754⟩,⟨Z1634,Z5501,Z1634,Z1634⟩,⟨(R u101 Z2740 101),Z7286,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3574⟩,⟨⟨(R u91 Z979 91),(R Z5100 u78 78),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1940 101),Z5799,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2896,(R (R Z7505 u44 44) u108 108),Z2896,Z2896⟩,Z3841⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4258 u84 84),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1324,Z5254,Z1324,Z1324⟩,⟨Z2389,(R (R Z6952 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3192,Z7836,Z3192,Z3192⟩⟩,⟨⟨Z603,Z4492,Z603,Z603⟩,⟨Z1513,(R Z5411 u84 84),Z1513,Z1513⟩,⟨Z2639,(R (R Z7103 u21 21) u85 85),Z2639,Z2639⟩,Z3305⟩,⟨⟨Z776,Z4708,Z776,Z776⟩,⟨Z1655,Z5584,Z1655,Z1655⟩,⟨Z2791,Z7349,Z2791,Z2791⟩,Z3619⟩,⟨⟨Z1111,(R Z5128 u78 78),Z1111,Z1111⟩,⟨(R u101 Z2000 101),Z5845,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2940 121),Z7560,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),(R Z4312 u84 84),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u27 Z1374 27),(R Z5317 u84 84),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u40 Z2437 40),(R (R Z6985 u44 44) u108 108),(R u40 Z2437 40),(R u40 Z2437 40)⟩,Z3210⟩,⟨⟨Z673,Z4548,Z673,Z673⟩,⟨Z1544,Z5446,Z1544,Z1544⟩,⟨Z2658,Z7167,Z2658,Z2658⟩,Z3376⟩,⟨⟨Z809,(R Z5064 u78 78),Z809,Z809⟩,⟨Z1799,Z5687,Z1799,Z1799⟩,⟨Z2833,(R (R Z7418 u21 21) u85 85),Z2833,Z2833⟩,Z3708⟩,⟨⟨(R Z1143 u85 85),(R Z5158 u78 78),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2162,Z5869,Z2162,Z2162⟩,⟨(R u121 Z2975 121),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4162 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1198 u85 85),(R Z5183 u78 78),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2304 101),(R (R Z6910 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3105,(R (R Z7670 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z480,Z4380,Z480,Z480⟩,⟨(R u91 Z1421 91),(R Z5356 u84 84),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2523 121),Z7038,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3270⟩,⟨⟨Z695,Z4620,Z695,Z695⟩,⟨(R u91 Z1591 91),Z5481,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2695 u84 84),(R (R Z7258 u44 44) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3536⟩,⟨⟨Z918,(R (R Z5087 u78 78) u84 84),Z918,Z918⟩,⟨(R u101 Z1893 101),Z5755,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u40 Z2871 40),Z7476,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1219,Z5213,Z1219,Z1219⟩,⟨(R Z2353 u38 38),Z6935,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3172,Z7789,Z3172,Z3172⟩⟩,⟨⟨(R u91 Z555 91),Z4448,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,(R Z5389 u84 84),Z1501,Z1501⟩,⟨Z2589,(R (R Z7082 u21 21) u85 85),Z2589,Z2589⟩,Z3292⟩,⟨⟨Z759,Z4670,Z759,Z759⟩,⟨Z1641,Z5507,Z1641,Z1641⟩,⟨Z2766,(R (R Z7300 u44 44) u108 108),Z2766,Z2766⟩,Z3579⟩,⟨⟨Z1004,(R Z5106 u78 78),Z1004,Z1004⟩,⟨(R u40 (R u37 Z1959 37) 40),Z5807,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨(R Z2906 u104 104),Z7516,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3860⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R Z4272 u84 84),(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z1344,Z5278,Z1344,Z1344⟩,⟨Z2414,(R (R Z6959 u21 21) u85 85),Z2414,Z2414⟩,⟨Z3196,Z7849,Z3196,Z3196⟩⟩,⟨⟨Z618,Z4504,Z618,Z618⟩,⟨Z1518,(R Z5415 u84 84),Z1518,Z1518⟩,⟨(R Z2646 u123 123),Z7114,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3309⟩,⟨⟨Z780,Z4718,Z780,Z780⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5667,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2800,(R (R Z7382 u44 44) u108 108),Z2800,Z2800⟩,Z3635⟩,⟨⟨Z1115,(R Z5134 u78 78),Z1115,Z1115⟩,⟨(R u40 (R u8 Z2031 8) 40),Z5852,(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩,⟨(R u57 Z2947 57),(R (R Z7573 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4322,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1381 91),(R Z5321 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u40 Z2449 40),Z7003,(R u40 Z2449 40),(R u40 Z2449 40)⟩,(R Z3233 u59 59)⟩,⟨⟨Z677,Z4564,Z677,Z677⟩,⟨Z1553,Z5451,Z1553,Z1553⟩,⟨Z2662,(R (R Z7181 u44 44) u108 108),Z2662,Z2662⟩,Z3417⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z5068 u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1817,Z5691,Z1817,Z1817⟩,⟨Z2850,(R (R Z7422 u21 21) u85 85),Z2850,Z2850⟩,Z3742⟩,⟨⟨Z1147,(R Z5163 u78 78),Z1147,Z1147⟩,⟨(R Z2168 u98 98),Z6885,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2979 121),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4172 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1204 8),(R Z5188 u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z2313 101),Z6916,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),Z7683,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z501,Z4400,Z501,Z501⟩,⟨(R u91 Z1427 91),(R Z5360 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,Z7057,Z2541,Z2541⟩,Z3274⟩,⟨⟨Z729,Z4636,Z729,Z729⟩,⟨(R u91 Z1598 91),Z5488,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2699 u84 84),(R (R Z7275 u44 44) u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3543⟩,⟨⟨(R (R Z933 u66 66) u84 84),(R Z5091 u78 78),(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨(R u101 Z1897 101),Z5772,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u40 Z2879 40),(R (R Z7489 u21 21) u85 85),(R u40 Z2879 40),(R u40 Z2879 40)⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),Z4232,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84)⟩,⟨Z1231,Z5218,Z1231,Z1231⟩,⟨Z2376,Z6941,Z2376,Z2376⟩,⟨Z3179,(R (R Z7822 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R Z586 u4 4),Z4464,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1505,(R Z5403 u84 84),Z1505,Z1505⟩,⟨(R Z2593 u98 98),Z7089,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3297⟩,⟨⟨Z765,Z4684,Z765,Z765⟩,⟨Z1647,Z5530,Z1647,Z1647⟩,⟨(R Z2776 u38 38),Z7309,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3594⟩,⟨⟨(R Z1013 u4 4),(R Z5110 u78 78),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1970 37),Z5813,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2911 u104 104),(R (R Z7546 u44 44) u108 108),(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z3864⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z4292 u84 84),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1354 u89 89),Z5296,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2427,(R (R Z6967 u21 21) u85 85),Z2427,Z2427⟩,Z3201⟩,⟨⟨Z656,Z4516,Z656,Z656⟩,⟨Z1528,Z5425,Z1528,Z1528⟩,⟨Z2650,(R (R Z7152 u44 44) u108 108),Z2650,Z2650⟩,Z3314⟩,⟨⟨(R u8 Z788 8),Z4728,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z5675,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨Z2804,(R (R Z7398 u21 21) u85 85),Z2804,Z2804⟩,Z3642⟩,⟨⟨Z1135,(R Z5148 u78 78),Z1135,Z1135⟩,⟨(R u121 Z2093 121),Z5856,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),(R (R Z7577 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4060 u84 84)⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),Z4336,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5325 u84 84),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2464,(R (R Z7021 u44 44) u108 108),Z2464,Z2464⟩,Z3245⟩,⟨⟨Z681,Z4580,Z681,Z681⟩,⟨(R u27 Z1560 27),Z5465,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2666,Z7191,Z2666,Z2666⟩,Z3439⟩,⟨⟨(R u65 Z859 65),(R Z5072 u78 78),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u40 Z1824 40),Z5696,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2856,Z7430,Z2856,Z2856⟩,Z3758⟩,⟨⟨(R Z1170 u21 21),(R Z5170 u78 78),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6890,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z3052,(R (R Z7620 u21 21) u85 85),Z3052,Z3052⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4180 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1208,(R Z5192 u78 78),Z1208,Z1208⟩,⟨Z2329,Z6921,Z2329,Z2329⟩,⟨(R u121 Z3143 121),(R (R Z7712 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4412,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨(R Z1470 u25 25),(R Z5377 u84 84),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u34 Z2558 34),(R (R Z7069 u21 21) u85 85),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3278⟩,⟨⟨Z745,Z4652,Z745,Z745⟩,⟨Z1628,Z5494,Z1628,Z1628⟩,⟨(R u101 Z2729 101),Z7279,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3568⟩,⟨⟨(R u27 Z945 27),(R Z5096 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),Z5780,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2889,(R (R Z7496 u21 21) u85 85),Z2889,Z2889⟩,Z3832⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4248,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5233,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2380 u78 78),Z6945,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3184,(R (R Z7827 u44 44) u108 108),Z3184,Z3184⟩⟩,⟨⟨Z592,Z4478,Z592,Z592⟩,⟨Z1509,(R Z5407 u84 84),Z1509,Z1509⟩,⟨(R Z2618 u59 59),(R (R Z7096 u21 21) u85 85),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3301⟩,⟨⟨Z772,Z4696,Z772,Z772⟩,⟨Z1651,Z5557,Z1651,Z1651⟩,⟨Z2780,(R (R Z7321 u21 21) u85 85),Z2780,Z2780⟩,Z3614⟩,⟨⟨Z1107,(R Z5114 u78 78),Z1107,Z1107⟩,⟨(R u101 Z1996 101),Z5821,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2931 121),Z7552,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3874⟩⟩,⟨⟨⟨(R Z350 u72 72),(R Z4300 u84 84),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1363 27),Z5309,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2432,(R (R Z6975 u44 44) u108 108),Z2432,Z2432⟩,Z3206⟩,⟨⟨(R Z668 u78 78),Z4532,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1535,Z5432,Z1535,Z1535⟩,⟨Z2654,(R (R Z7157 u44 44) u108 108),Z2654,Z2654⟩,Z3339⟩,⟨⟨(R u8 Z794 8),(R Z5058 u78 78),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1773,Z5679,Z1773,Z1773⟩,⟨Z2813,Z7408,Z2813,Z2813⟩,Z3689⟩,⟨⟨Z1139,(R Z5153 u78 78),Z1139,Z1139⟩,⟨Z2112,Z5863,Z2112,Z2112⟩,⟨(R u57 Z2955 57),(R (R Z7584 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4354,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1397 27),(R Z5333 u84 84),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7025,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R Z3262 u123 123)⟩,⟨⟨Z685,Z4594,Z685,Z685⟩,⟨(R u27 Z1570 27),Z5470,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2676,Z7203,Z2676,Z2676⟩,Z3465⟩,⟨⟨Z883,(R (R Z5078 u78 78) u84 84),Z883,Z883⟩,⟨(R u37 Z1879 37),Z5702,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2861,Z7459,Z2861,Z2861⟩,Z3775⟩,⟨⟨Z1182,(R Z5175 u78 78),Z1182,Z1182⟩,⟨(R (R Z2219 u108 108) u123 123),Z6898,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7624 u21 21) u85 85),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩,(R Z4142 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27466 ok27466)
