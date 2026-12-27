import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 130849266434084) (lf 57349)) (node (lf 88521357631641) (lf 136354743648356) (lf 88521357631641) (lf 88521357631641)) (node (lf 103915996946589) (lf 16576446476) (lf 103915996946589) (lf 103915996946589)) (node (lf 66527500738633) (lf 1071941381091704844) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 110512261111943) (lf 3195211) (lf 1153043558988234820) (lf 110512261111943)) (node (lf 101716705222793) (lf 8264916056523206393896) (lf 101716705222793) (lf 101716705222793)) (node (lf 811075) (lf 135800424333344) (lf 811075) (lf 811075)) (node (lf 140203907735727) (lf 1153049056546455564) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080579607) (lf 3424633) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446957) (lf 9150611975841031946284) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 2023516) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 792714904452071444) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129505521685) (lf 116559507521576) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543145) (lf 9372062992111659581512) (lf 4362543145) (lf 4362543145)) (node (lf 70925010313249) (lf 87970057289736) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841377) (lf 1071944679626670112) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1204359) (lf 3227941) (lf 108863462883376) (lf 1204359)) (node (lf 1335331) (lf 8855193843688383250456) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 140754065293324) (lf 8523341883) (lf 8523341883)) (node (lf 136904835915945) (lf 127550328438796) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1206988891270258698) (lf 3195229) (lf 14898937948) (lf 1206988891270258698)) (node (lf 12483657890) (lf 8412670153098246389800) (lf 12483657890) (lf 12483657890)) (node (lf 126458200121478) (lf 122057803939876) (lf 126458200121478) (lf 126458200121478)) (node (lf 70926084153393) (lf 9529753614) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 18143619768341) (lf 13422362691) (lf 18143619768341) (lf 18143619768341)) (node (lf 864788446912544936) (lf 8412553066105004310580) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951382) (lf 17180917879) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 140747421515796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1302559) (lf 136350985551916) (lf 1302559) (lf 1302559)) (node (lf 9150449853405299277976) (lf 9372081013107238862932) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 126459139874978) (lf 103363220307976) (lf 126459139874978) (lf 126459139874978)) (node (lf 70926620958785) (lf 9445624766435030515744) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1105927) (lf 3424567) (lf 103360267583548) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 8855473066865280729112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738222010401) (lf 98416223092756) (lf 35738222010401) (lf 35738222010401)) (node (lf 8255283307) (lf 1044938474622779404) (lf 8255283307) (lf 8255283307))) (node (node (lf 1812127763) (lf 3391845) (lf 1071984262045827164) (lf 1812127763)) (node (lf 26941189316623) (lf 7822230229749414133804) (lf 26941189316623) (lf 26941189316623)) (node (lf 647179) (lf 103366106251324) (lf 647179) (lf 647179)) (node (lf 2056437) (lf 9530212366) (lf 2056437) (lf 2056437))) (node (node (lf 101715631349897) (lf 131951596797976) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538661720085) (lf 9150485886046581620800) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057749) (lf 140749501890668) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732019293) (lf 792718201376342042) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606352326811) (lf 109964048269376) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026797) (lf 9298276031209849946212) (lf 35738222026797) (lf 35738222026797)) (node (lf 15571132642) (lf 74774039199752) (lf 15571132642) (lf 15571132642)) (node (lf 9482770504547611443392) (lf 846773490995822628) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 1044943972181000260) (lf 13355835527)) (node (lf 26940786663461) (lf 9371954881531346681884) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728441) (lf 1112519960179884058) (lf 141300197728441) (lf 141300197728441)) (node (lf 1957999) (lf 753676) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 3244399) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131404458762415) (lf 8412616112101741101100) (lf 131404458762415) (lf 131404458762415)) (node (lf 16107962568) (lf 12013371460) (lf 16107962568) (lf 16107962568)) (node (lf 8121131109) (lf 720657308803399700) (lf 8121131109) (lf 8121131109))) (node (node (lf 86871888846994) (lf 139648446742556) (lf 86871888846994) (lf 86871888846994)) (node (lf 2023609) (lf 9298239982621621616704) (lf 2023609) (lf 2023609)) (node (lf 105784551419033653416149022) (lf 8190993954647226564616) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457138711704186634747966) (lf 10335518746) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8191210140627843072142) (lf 125358553464916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714830349899919622172) (lf 12013600776) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076870068535266164902) (lf 9932275724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195149) (lf 122052099473444) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548869) (lf 3195163) (lf 127550597431332) (lf 548869)) (node (lf 123705863954585) (lf 136355548954736) (lf 123705863954585) (lf 123705863954585)) (node (lf 7084401006900703232156) (lf 1466380) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66528037642281) (lf 87965493886988) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110512261243017) (lf 3342667) (lf 140746079174724) (lf 110512261243017)) (node (lf 828759099802173576) (lf 8412499016312405999656) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953940565910645915652) (lf 98418102239268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139654084812974) (lf 81373390077966) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 5838725143) (lf 3187075) (lf 5838725143) (lf 5838725143)) (node (lf 11216124826914795126824) (lf 9371981911925203976236) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134154714497172) (lf 15570722920) (lf 134154714497172) (lf 134154714497172)) (node (lf 991351) (lf 846758099980615700) (lf 991351) (lf 991351))) (node (node (lf 33537050976269) (lf 131952670539816) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639529) (lf 9298167936022699835476) (lf 8120639529) (lf 8120639529)) (node (lf 15101321377) (lf 74771354386440) (lf 15101321377) (lf 15101321377)) (node (lf 70927023808577) (lf 846764698124124192) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1089541) (lf 3359023) (lf 127555160834096) (lf 1089541)) (node (lf 1859747) (lf 9150395792063801491480) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 78073311821838) (lf 12953575611) (lf 12953575611)) (node (lf 136904835899593) (lf 846773490995822604) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593097067773902854) (lf 3342685) (lf 17180917852) (lf 9961593097067773902854)) (node (lf 26941055082509) (lf 9150611973642008690728) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 7986839588) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192074417) (lf 78072573624334) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31338296188949) (lf 1080980466318344203) (lf 31338296188949) (lf 31338296188949)) (node (lf 1080969475564880040) (lf 9298023803242437673012) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6241869907) (lf 127555362160732) (lf 6241869907) (lf 6241869907)) (node (lf 1153058410315284664) (lf 9445804903823055896596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52229017165847) (lf 131953073193006) (lf 52229017165847) (lf 52229017165847)) (node (lf 11585104751533025091634) (lf 9371981940512506298464) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 59930162520101) (lf 8781496930589865377800) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304359002353) (lf 10738303008) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 12617220156) (lf 4764803079)) (node (lf 6912548903) (lf 7084324429206577840156) (lf 6912548903) (lf 6912548903)) (node (lf 35737953509409) (lf 891811142442729492) (lf 35737953509409) (lf 35737953509409)) (node (lf 68726792478821) (lf 557068) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10134659219) (lf 3408231) (lf 1153052355081388124) (lf 10134659219)) (node (lf 61026184060943) (lf 9150395803058917769260) (lf 61026184060943) (lf 61026184060943)) (node (lf 876555) (lf 108859637678148) (lf 876555) (lf 876555)) (node (lf 2056439) (lf 130851414065166) (lf 2056439) (lf 2056439))) (node (node (lf 828750302635278472) (lf 94568469331996) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93091568007182266614972436) (lf 9150539929242110165056) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492374438441861204) (lf 74769206706184) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329366109) (lf 103364428267546) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122608365609119) (lf 126456722931776) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504349) (lf 9298276037806919712880) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 8781650052977196253192) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 1044931877552914468) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666164743) (lf 3293509) (lf 15570108484) (lf 22541666164743)) (node (lf 31339370061861) (lf 9371702681051725103134) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115288670369) (lf 98417028661280) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856897071) (lf 15972810764) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86321931657363) (lf 3441009) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226767) (lf 9371846803936382615596) (lf 12819226767) (lf 12819226767)) (node (lf 102157552558725185994768402) (lf 13289021510) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566549) (lf 8560009907512451268628) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286173) (lf 105563719991326) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 9372081002112122585152) (lf 1564839) (lf 1564839)) (node (lf 123710025162911) (lf 6936642379230459625480) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358887615) (lf 130852219371546) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 35736342749213) (lf 139652204838996) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187741) (lf 74774777397256) (lf 106115557187741) (lf 106115557187741)) (node (lf 66527500755045) (lf 1071938082556772364) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326221) (lf 108857825738788) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 140746079174692) (lf 155659)) (node (lf 123708011454621) (lf 139654620758136) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808193998979228) (lf 16576643084) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 108807456308923179341512744) (lf 1153009474127265804) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793297612932) (lf 3359063) (lf 127556637229126) (lf 7379454317793297612932)) (node (lf 8560118009301034123400) (lf 8412580081105698816040) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 98530627489893313900199942) (lf 135802302988324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856946281) (lf 84671925010446) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 3416479) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783085) (lf 9298276000423524368428) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 1466476) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040055) (lf 1044916484390289428) (lf 2040055) (lf 2040055))) (node (node (lf 88521223397525) (lf 98967589650476) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622745) (lf 9150611997831264501844) (lf 12416622745) (lf 12416622745)) (node (lf 1859683) (lf 1044909887320260616) (lf 1859683) (lf 1859683)) (node (lf 70926889590897) (lf 87967104794656) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4630585349) (lf 3260721) (lf 1044931877553274928) (lf 4630585349)) (node (lf 55528357404707) (lf 8855301930079440338968) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819325103) (lf 12013649934) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579048063176) (lf 96763197653004) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10604372102) (lf 3318163) (lf 140752387571806) (lf 10604372102)) (node (lf 59926672416781) (lf 9150620980841263448104) (lf 59926672416781) (lf 59926672416781)) (node (lf 1477237857281687560) (lf 11811577904) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 17248952553) (lf 103363622961166) (lf 17248952553) (lf 17248952553))) (node (node (lf 10330428896601853558792) (lf 85772107743256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417827) (lf 7379562422871689527354) (lf 417827) (lf 417827)) (node (lf 8255168603) (lf 140746079043635) (lf 8255168603) (lf 8255168603)) (node (lf 8389615723) (lf 720660608948895770) (lf 8389615723) (lf 8389615723))) (node (node (lf 34636696870927) (lf 125356405981236) (lf 34636696870927) (lf 34636696870927)) (node (lf 105016045559963) (lf 9298276029010826690656) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 9127559176) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358772929) (lf 1044923081460252704) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764917767) (lf 3178813) (lf 130854501072956) (lf 4764917767)) (node (lf 15503532199) (lf 6862999529118679597084) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 16577101844) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129722662957) (lf 130849266237452) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14161240211) (lf 3309929) (lf 14161240211) (lf 14161240211)) (node (lf 11142328850567594819598) (lf 8855274919476792344620) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302181903) (lf 974916) (lf 5302181903) (lf 5302181903)) (node (lf 2056419) (lf 1044913186124136462) (lf 2056419) (lf 2056419))) (node (node (lf 32437673615379) (lf 116558702215196) (lf 32437673615379) (lf 32437673615379)) (node (lf 1098981675520925874) (lf 9150593972437638709312) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839492374438441811996) (lf 74772964802568) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224768189) (lf 84668569911322) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606218076303) (lf 139650862661696) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977645) (lf 98415417589768) (lf 35738221977645) (lf 35738221977645)) (node (lf 128108608643271) (lf 9529573388) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326211) (lf 891816085010481188) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098481635332) (lf 3227975) (lf 122052099670084) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 8412490003615593103390) (lf 57727112224777) (lf 57727112224777)) (node (lf 7121298999747529801888) (lf 16577200160) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808201775) (lf 130849266434060) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 99516071190661) (lf 3391859) (lf 99516071190661) (lf 99516071190661)) (node (lf 131404458745999) (lf 9298113870836938735660) (lf 131404458745999) (lf 131404458745999)) (node (lf 117661972979858) (lf 1044943977214443590) (lf 117661972979858) (lf 117661972979858)) (node (lf 7852433461) (lf 792714901499183124) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521691) (lf 131951999451166) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023591) (lf 8486529204579442917448) (lf 2023591) (lf 2023591)) (node (lf 123160269340830) (lf 8781316786604770230280) (lf 123160269340830) (lf 123160269340830)) (node (lf 9445881521099734106334) (lf 1071941381092245530) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 35736342732825) (lf 125359358771296) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399599773) (lf 98415418376200) (lf 103916399599773) (lf 103916399599773)) (node (lf 62129454243913) (lf 792718200033984524) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260687) (lf 1153030364848504868) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457315) (lf 846773494217146416) (lf 77978150488493595035746308)) (node (lf 8265006124671624773784) (lf 9297861658262689251352) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592287) (lf 12013371404) (lf 4362592287) (lf 4362592287)) (node (lf 128108608659625) (lf 108856349065228) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 122891) (lf 3490135) (lf 1153030364848685126) (lf 122891)) (node (lf 12550791331) (lf 8412616109902717845544) (lf 12550791331) (lf 12550791331)) (node (lf 127008023060679) (lf 974884) (lf 127008023060679) (lf 127008023060679)) (node (lf 70926084202545) (lf 87970459942926) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671546503) (lf 3441023) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607919) (lf 9150611976940543574062) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 15973376110) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 122055723565076) (lf 2039929) (lf 2039929))) (node (node (lf 87971467575444) (lf 117659287601196) (lf 87971467575444) (lf 87971467575444)) (node (lf 16711688377) (lf 9298239993616737894484) (lf 16711688377) (lf 16711688377)) (node (lf 106993846205060452603936802) (lf 96766150443016) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70926889525313) (lf 1153009474127560736) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 1044931877821808688) (lf 2483200005)) (node (lf 55528894308389) (lf 8855392002071987912728) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 1044933529370951694) (lf 17114325167) (lf 17114325167)) (node (lf 9150666052579047833768) (lf 103358656905228) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1204243) (lf 3514795) (lf 15972810860) (lf 1204243)) (node (lf 59927477723149) (lf 9372080988917983051816) (lf 59927477723149) (lf 59927477723149)) (node (lf 15638012041) (lf 1044933531652653104) (lf 15638012041) (lf 15638012041)) (node (lf 1153054011731804336) (lf 1044913185855406094) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 88520954929289) (lf 102264782405656) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466531) (lf 8855392020763685584954) (lf 1466531) (lf 1466531)) (node (lf 68725987057755) (lf 127555362193512) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114833147) (lf 84668569649178) (lf 17114833147) (lf 17114833147))) (node (node (lf 86441664369572064459407374) (lf 116560715481146) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16845856923) (lf 9150621013826612281444) (lf 16845856923) (lf 16845856923)) (node (lf 107598678076773038304280612) (lf 130851011411976) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9482770506747171700960) (lf 9445777888822361391136) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 1071960072789917756) (lf 11208302727)) (node (lf 15503581351) (lf 8855392004271011168284) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 16577151002) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429734148749317144620) (lf 999907975236206604) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 29139004497941) (lf 3260781) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 8412580083304722071596) (lf 16040468655) (lf 16040468655)) (node (lf 1843401) (lf 7986708548) (lf 1843401) (lf 1843401)) (node (lf 1859763) (lf 84672327663636) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957988797898440714) (lf 126454307012636) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515699) (lf 9150611986836148224064) (lf 1515699) (lf 1515699)) (node (lf 69825498701855) (lf 5460875831733246869512) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105000128700) (lf 1071941381092048922) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 7010483411371519295630) (lf 131954818023496) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311917) (lf 806241099449761800) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407143526599) (lf 81366276538380) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211529) (lf 103361341259812) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152083657170950) (lf 3424585) (lf 140746079043652) (lf 9740205152083657170950)) (node (lf 89464347826477860678582308) (lf 9371720695450234617886) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602263833815416992) (lf 1112511164489383968) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 110621361578709332567638062) (lf 1071978764487606284) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230218758660702340) (lf 3539315) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 8486511174787770613804) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 1153030368271532102) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114357) (lf 81370034765844) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237069837) (lf 95668786282536) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543157) (lf 9150666034429723279432) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 8559982879317617229832) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 10737713184) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625612834976808796184) (lf 138553498501216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472885) (lf 12012781580) (lf 139101174472885) (lf 139101174472885)) (node (lf 57731273269289) (lf 10334978060) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391763) (lf 884772) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 140746079043620) (lf 90117)) (node (lf 106113677910173) (lf 138553766936676) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971885) (lf 108863664209932) (lf 139100905971885) (lf 139100905971885)) (node (lf 66527500738601) (lf 1153006175592333324) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 92919001325701) (lf 3244363) (lf 127550597431364) (lf 92919001325701)) (node (lf 128105521225897) (lf 8412490009113151242280) (lf 128105521225897) (lf 128105521225897)) (node (lf 55531042054213) (lf 1071955128343183392) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203773452463) (lf 140746079174668) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910023) (lf 3449251) (lf 1677910023) (lf 1677910023)) (node (lf 62126769446953) (lf 9298185928430976794668) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308434414017740820) (lf 14899634270) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 8560081965106489327636) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477261) (lf 123156577386536) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543129) (lf 9372081006510169096264) (lf 4362543129) (lf 4362543129)) (node (lf 1585337444088922204) (lf 720650714417987592) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023841345) (lf 96767761055776) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335431) (lf 3309861) (lf 891809490490933296) (lf 1335431)) (node (lf 6644080675) (lf 7822194189957278826520) (lf 6644080675) (lf 6644080675)) (node (lf 4228243487) (lf 720654013691068430) (lf 4228243487) (lf 4228243487)) (node (lf 128108608430249) (lf 7248052236) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9887652997285959254020) (lf 3244381) (lf 15570108508) (lf 9887652997285959254020)) (node (lf 12483674274) (lf 8412724196293774934056) (lf 12483674274) (lf 12483674274)) (node (lf 1646665) (lf 135804584968228) (lf 1646665) (lf 1646665)) (node (lf 13577380161132323209264) (lf 78071499882510) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855301943827497320616) (lf 9297996781644673400884) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108003719927611542) (lf 17181892736) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956185273) (lf 1044916484390486036) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18144022454287) (lf 138550008840236) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 9150612004428334268512) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 846751502910849032) (lf 1876069) (lf 1876069)) (node (lf 70926084087873) (lf 10738171936) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1006706695) (lf 3473719) (lf 1044938474622844988) (lf 1006706695)) (node (lf 88255274414894044227608580) (lf 8412471988117571960860) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738221944865) (lf 81371846705172) (lf 35738221944865) (lf 35738221944865)) (node (lf 8255299691) (lf 103361341259788) (lf 8255299691) (lf 8255299691))) (node (node (lf 5570224147) (lf 3457381) (lf 1153049056546455644) (lf 5570224147)) (node (lf 61026184060967) (lf 8264952087519248678956) (lf 61026184060967) (lf 61026184060967)) (node (lf 745539) (lf 135802303250492) (lf 745539) (lf 745539)) (node (lf 2007267) (lf 122055320911886) (lf 2007267) (lf 2007267))) (node (node (lf 720660063086346376) (lf 136349643374616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 64324987297813) (lf 9371846814931498893376) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555767837) (lf 1153052358504087662) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492573) (lf 96767358402586) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357582479) (lf 116561118134336) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026781) (lf 9372063007504822370404) (lf 35738222026781) (lf 35738222026781)) (node (lf 134155989721314) (lf 1071931485487595528) (lf 134155989721314) (lf 134155989721314)) (node (lf 9482761497348356702400) (lf 96761587040292) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 1153030364848504900) (lf 13355901063)) (node (lf 22542605918217) (lf 9298275991627431346204) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557105825) (lf 87964353069088) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856929895) (lf 14898937868) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403519221903) (lf 8486403088396713525292) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 130853897093188) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 87970862596116) (lf 8121131093) (lf 8121131093))) (node (node (lf 102265185861787) (lf 92369580261406) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564851) (lf 9372026958916594040896) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664186910) (lf 8781289765007005958152) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 115457138711704186634616894) (lf 122056126218266) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140077751713934) (lf 131955623329876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714816837451367415836) (lf 9127780360) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9076870067985174806694) (lf 81370034634764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244301) (lf 130849266237476) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3277083) (lf 1071984262045827108) (lf 155655)) (node (lf 123708011454623) (lf 138554572243056) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697964) (lf 974860) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129453998121) (lf 10737680396) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 756688309476966532) (lf 3277139) (lf 1153052355081388100) (lf 756688309476966532)) (node (lf 1044936280432255142) (lf 7084360464600666636328) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1630279) (lf 103358119960612) (lf 1630279) (lf 1630279)) (node (lf 1144046262788341934) (lf 8559955861018387841038) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124835161333678124) (lf 9150666019036560490540) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16376307860) (lf 15570231400) (lf 16376307860) (lf 16376307860)) (node (lf 1040503) (lf 891794094777991188) (lf 1040503) (lf 1040503))) (node (node (lf 51129237020685) (lf 136350717116456) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639513) (lf 9371954912317672259668) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490593) (lf 9127100424) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023743073) (lf 8781496943784004911136) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 872488965) (lf 3440943) (lf 11812044848) (lf 872488965)) (node (lf 24741763391523) (lf 7822257240352062128152) (lf 24741763391523) (lf 24741763391523)) (node (lf 12953575599) (lf 806241099852414990) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803273) (lf 96761587040268) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961593105863866925062) (lf 3162463) (lf 127558247841886) (lf 9961593105863866925062)) (node (lf 59926672416805) (lf 9298185926231953539112) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 130853897093156) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248952559) (lf 1071934784022020110) (lf 17248952559) (lf 17248952559))) (node (node (lf 31337759285257) (lf 1035951066443415563) (lf 31337759285257) (lf 31337759285257)) (node (lf 1080969475564863656) (lf 8412616116499787612212) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8255152219) (lf 12013371484) (lf 8255152219) (lf 8255152219)) (node (lf 1121531563521933496) (lf 720660605190799386) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 34636831121423) (lf 105565196386356) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 9150666047623862812768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 55531981545509) (lf 9127362568) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358969585) (lf 130852622024736) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 122058407919676) (lf 1543626759)) (node (lf 3154436131) (lf 7822194192156302082076) (lf 3154436131) (lf 3154436131)) (node (lf 70922862469153) (lf 9932529684) (lf 70922862469153) (lf 70922862469153)) (node (lf 59930565189677) (lf 6174572556) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10403094675) (lf 3424615) (lf 1153049056546488424) (lf 10403094675)) (node (lf 61026049777679) (lf 9297969755648862617644) (lf 61026049777679) (lf 61026049777679)) (node (lf 12175328519692063621130) (lf 135802974158916) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2023651) (lf 140747018862606) (lf 2023651) (lf 2023651))) (node (node (lf 828750302635262088) (lf 98966515908636) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103916265447573) (lf 9298113881832055013440) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839366271999406669852) (lf 846751500762972168) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727329366077) (lf 846761398515499034) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87421577519247) (lf 131954281152576) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 9372063014101892137072) (lf 68723570860085) (lf 68723570860085)) (node (lf 61029942616135) (lf 1044909887589253128) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227907) (lf 96764271394852) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852209159) (lf 3342661) (lf 884804) (lf 40133852209159)) (node (lf 26940786647049) (lf 7084324430306089467934) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197695665) (lf 135800424005664) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856700463) (lf 17180917772) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516071190675) (lf 3457393) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 8412670155297269645356) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 13288529990) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 720657311487754260) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888236565) (lf 117658348077086) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564823) (lf 8412670170690432434248) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 81372987424776) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358756543) (lf 140747824168986) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 35736342749209) (lf 123159664394326) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472891) (lf 999897532694511624) (lf 139101174472891) (lf 139101174472891)) (node (lf 57731273498697) (lf 1153002877057400844) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162383) (lf 1044943972181000228) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 1153052355081388068) (lf 286739)) (node (lf 123708011454617) (lf 139654889193596) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 135804584968204) (lf 1564735) (lf 1564735)) (node (lf 108807751456828358694338600) (lf 96760244764684) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 900812294652502150) (lf 3408215) (lf 13288439878) (lf 900812294652502150)) (node (lf 1044936280432255112) (lf 8855301938875533361192) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 98531217785703672605851654) (lf 12013043748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 70926084202605) (lf 693632414114856974) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 9372062976718496792620) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248672278) (lf 974956) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089207) (lf 81371108769812) (lf 2089207) (lf 2089207))) (node (node (lf 103914654638235) (lf 105564659515436) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 9298185950421209350228) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 74774038741000) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590881) (lf 1044923081460056096) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 96764271755312) (lf 1409392645)) (node (lf 55528894275619) (lf 9371810764144247308312) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325087) (lf 9530433550) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579048063144) (lf 1044931877552914444) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11678113926) (lf 3342687) (lf 15570141288) (lf 11678113926)) (node (lf 33538124849165) (lf 9371981909726180720680) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 12013928496) (lf 15638012103) (lf 15638012103)) (node (lf 141303419314353) (lf 8560136005003482988558) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10330428900450345598984) (lf 92369177608216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 417811) (lf 8855301948771138011194) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 140746079264860) (lf 6376087579) (lf 6376087579)) (node (lf 8389615707) (lf 720660610022637594) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882915343) (lf 131953475846196) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 9372063005305799114848) (lf 12685107355) (lf 12685107355)) (node (lf 64328745918533) (lf 122054918258696) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304224751857) (lf 87968178733088) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4765048839) (lf 3277117) (lf 140750105870396) (lf 4765048839)) (node (lf 11745419427) (lf 7084360458003596869660) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421857) (lf 135800021352474) (lf 106115691421857) (lf 106115691421857)) (node (lf 68727060930605) (lf 140746078846988) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 9297996777246626889772) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 2023492) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 9445777878926756741134) (lf 2056403) (lf 2056403))) (node (node (lf 50029859659795) (lf 117658213859356) (lf 50029859659795) (lf 50029859659795)) (node (lf 9002857885867424759956) (lf 9298167925027583557696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826911) (lf 999873890375270408) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 999883785980379162) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122608365592731) (lf 116561655005256) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738221977629) (lf 135798812934152) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407277777095) (lf 78071499702284) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 12616957988) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143286557491204) (lf 3293511) (lf 127550328897604) (lf 9740205143286557491204)) (node (lf 31339370061833) (lf 8486276979910565527582) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595545776) (lf 87967104655392) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110621361578709332567834702) (lf 140746079043596) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6641530511650192507012) (lf 3424627) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715618958) (lf 9371900847131911159852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 108863664521286) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 81368424153108) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 136350046027806) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023575) (lf 8855464086054305038408) (lf 2023575) (lf 2023575)) (node (lf 139653010940062) (lf 84671522357256) (lf 139653010940062) (lf 139653010940062)) (node (lf 9445881521099734106302) (lf 8781695098869074690074) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53328528777241) (lf 126458870415456) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021037) (lf 1071955126732570632) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454243881) (lf 846761396367736844) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293455) (lf 753700) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1106053) (lf 3522851) (lf 11811717168) (lf 1106053)) (node (lf 1008911880453079196) (lf 7822131139562495524888) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523358271) (lf 130853897093132) (lf 8523358271) (lf 8523358271)) (node (lf 136905372803303) (lf 294924) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 221195) (lf 3539287) (lf 8781650087062056714310) (lf 221195)) (node (lf 102266259734690) (lf 8486403086197690269736) (lf 102266259734690) (lf 102266259734690)) (node (lf 126458200129735) (lf 2023460) (lf 126458200129735) (lf 126458200129735)) (node (lf 70926084186217) (lf 720654011879129102) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429708439) (lf 3539327) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 9371972905825460846638) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211661586583) (lf 15972884590) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 127553281785876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103364831715482) (lf 123156845821996) (lf 103364831715482) (lf 103364831715482)) (node (lf 12416524441) (lf 9372026969911710318676) (lf 12416524441) (lf 12416524441)) (node (lf 15504023779) (lf 792708307382304776) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 108862389141536) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 8781695110963702595632) (lf 4630683653)) (node (lf 88253503491431971867082756) (lf 9298113859841822457880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 98415821029390) (lf 17114325151) (lf 17114325151)) (node (lf 9150666052578913616040) (lf 891816085010481164) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1543675923) (lf 3539297) (lf 17180917868) (lf 1543675923)) (node (lf 12685025453) (lf 8412499018511429255212) (lf 12685025453) (lf 12685025453)) (node (lf 127556839325832) (lf 98418102730800) (lf 127556839325832) (lf 127556839325832)) (node (lf 1007733) (lf 78072573886478) (lf 1007733) (lf 1007733))) (node (node (lf 88520954912905) (lf 105563317338136) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466515) (lf 9150539925943575281722) (lf 1466515) (lf 1466515)) (node (lf 68725718605909) (lf 1071984266676387944) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114816699) (lf 84669643391002) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357615255) (lf 125356808634426) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227824150620029082) (lf 9150666049822886068324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678058756990325784612) (lf 140746616209416) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9482770506747171700928) (lf 1071944679627259936) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 8781695117560772362300) (lf 13355786375)) (node (lf 15503515783) (lf 9298113862040845713436) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744801) (lf 999897533902471194) (lf 141300197744801) (lf 141300197744801)) (node (lf 13429788193594314407980) (lf 1044943972181000204) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524477583) (lf 8855301941074556616748) (lf 97318524477583) (lf 97318524477583)) (node (lf 1974473) (lf 16576643140) (lf 1974473) (lf 1974473)) (node (lf 1728691) (lf 720657306655916052) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 131951865233436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564857) (lf 9298185939426093072448) (lf 1564857) (lf 1564857)) (node (lf 52232909938719) (lf 639585916293333000) (lf 52232909938719) (lf 52232909938719)) (node (lf 140754468896956) (lf 1153006175592677402) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 8191075032088930599054) (lf 138551887888456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311901) (lf 846775145363636232) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407143297191) (lf 792714901499052044) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227913) (lf 1071960072789655588) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152083657170948) (lf 3457353) (lf 1044957166320730180) (lf 9740205152083657170948)) (node (lf 97318121824393) (lf 9371783745845017919518) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 1044933530578911264) (lf 565315) (lf 565315)) (node (lf 110621361578709332299202606) (lf 1153043558988234764) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957683957892) (lf 3252619) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 9150593961442522431532) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045637) (lf 753715) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549861) (lf 1071938082556903444) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569883) (lf 98967321215016) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639465) (lf 9298239987019668127816) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329693) (lf 693629116653715464) (lf 70925010329693) (lf 70925010329693)) (node (lf 2105473) (lf 87967104532512) (lf 2105473) (lf 2105473))) (node (node (lf 10625756950164884652056) (lf 139653010145376) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557073053) (lf 98418102239244) (lf 106115557073053) (lf 106115557073053)) (node (lf 66528037642341) (lf 84668569567244) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227925) (lf 15972810788) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 122053039210532) (lf 155653)) (node (lf 123705863954589) (lf 139653278580836) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971869) (lf 135802974158860) (lf 139100905971869) (lf 139100905971869)) (node (lf 57731139051561) (lf 87963346403340) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 110511187370117) (lf 3260747) (lf 1071984262045827140) (lf 110511187370117)) (node (lf 128104984289417) (lf 9150359772062875484200) (lf 128104984289417) (lf 128104984289417)) (node (lf 11953868501719538221060) (lf 1112519960582537248) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139654084813030) (lf 1153052355081388044) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 5838675991) (lf 3506553) (lf 5838675991) (lf 5838675991)) (node (lf 11215908654132681343016) (lf 9371972904725949218860) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16376307922) (lf 16577708126) (lf 16376307922) (lf 16376307922)) (node (lf 16443416757) (lf 846758098370002964) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129505521677) (lf 125355600674856) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120705081) (lf 8412724220483030745172) (lf 8120705081) (lf 8120705081)) (node (lf 1585337444088922144) (lf 792708304429416456) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 70927023808625) (lf 103364830920736) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1335443) (lf 3326245) (lf 11811913776) (lf 1335443)) (node (lf 10699552943005363372067) (lf 9371720692151699734552) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523341871) (lf 78068748419086) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803301) (lf 130849265975308) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1171471) (lf 3277149) (lf 884828) (lf 1171471)) (node (lf 1417261) (lf 8486529186987256873000) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 7248175140) (lf 57729259987013) (lf 57729259987013)) (node (lf 141303419363561) (lf 999877188910350350) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 18143619768329) (lf 16107044931) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080961229026328744) (lf 7822284277342989189172) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108007568553853078) (lf 122057803939932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284712) (lf 81371108966420) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52229017165851) (lf 139649520484396) (lf 52229017165851) (lf 52229017165851)) (node (lf 67624193450011) (lf 9298185957018279116896) (lf 67624193450011) (lf 67624193450011)) (node (lf 59930430972003) (lf 8191201120230085984264) (lf 59930430972003) (lf 59930430972003)) (node (lf 116061638510497148659695712) (lf 122056528871456) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 1153024867290349628) (lf 1543577607)) (node (lf 2751782947) (lf 6641602571436743295004) (lf 2751782947) (lf 2751782947)) (node (lf 70922862567473) (lf 81368424275988) (lf 70922862567473) (lf 70922862567473)) (node (lf 68727060930667) (lf 1071960072789655564) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570256915) (lf 3539301) (lf 130849266565212) (lf 5570256915)) (node (lf 34637904994319) (lf 8412526040109193527340) (lf 34637904994319) (lf 34637904994319)) (node (lf 876611) (lf 1071960077420576828) (lf 876611) (lf 876611)) (node (lf 2007251) (lf 127552879132686) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635278484) (lf 138548666662936) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93091568025198314593337380) (lf 8412670166292385923136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057693) (lf 1153057310265835630) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492541) (lf 8560081968405024210970) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014166282383) (lf 123158187999296) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 9372081021903331885156) (lf 68723839311931) (lf 68723839311931)) (node (lf 16376439010) (lf 8560289124092278980616) (lf 16376439010) (lf 16376439010)) (node (lf 3162371) (lf 11811553316) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 753732) (lf 13356032135)) (node (lf 26940786663433) (lf 9372062967922403770396) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728433) (lf 98417028399136) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129856929839) (lf 15570108428) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 83418980840616371454885892) (lf 3309935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11745419407) (lf 8855337969871575646252) (lf 11745419407) (lf 11745419407)) (node (lf 6107603027) (lf 140749501890628) (lf 6107603027) (lf 6107603027)) (node (lf 8121131061) (lf 720657310414012436) (lf 8121131061) (lf 8121131061))) (node (node (lf 102265051635858) (lf 94568603549726) (lf 102265051635858) (lf 102265051635858)) (node (lf 1466535) (lf 9298276011418640646208) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664121374) (lf 666607514057605128) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358985951) (lf 127553684439066) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 74772965122056) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1908841) (lf 1044916484389896204) (lf 1908841) (lf 1908841)) (node (lf 3260685) (lf 140746078847012) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286727) (lf 3326235) (lf 1153049056546455588) (lf 286727)) (node (lf 106113677893785) (lf 139654083887216) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697948) (lf 2023436) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500509225) (lf 87967104499724) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900803497552822404) (lf 3342675) (lf 13288308806) (lf 900803497552822404)) (node (lf 1044931881915957384) (lf 7822284270745919422504) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 56630687899719) (lf 103366105989156) (lf 56630687899719) (lf 56630687899719)) (node (lf 139654017630382) (lf 693632410356760590) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10268893331) (lf 3375485) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333661736) (lf 9298239971626505338924) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1761367) (lf 16577790056) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 9932668948) (lf 974951) (lf 974951))) (node (node (lf 51131384569877) (lf 138549740404776) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526453) (lf 8486529211176512684116) (lf 12953526453) (lf 12953526453)) (node (lf 17248821409) (lf 74772964999176) (lf 17248821409) (lf 17248821409)) (node (lf 70927023743041) (lf 891800691847757856) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 130853695766576) (lf 1409359877)) (node (lf 29139809902627) (lf 9371783742546483036184) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575583) (lf 78073312083982) (lf 12953575583) (lf 12953575583)) (node (lf 136905372803241) (lf 891809487940616204) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961593105864873598986) (lf 3211615) (lf 14899052638) (lf 9961593105864873598986)) (node (lf 33538393350157) (lf 9371972902526925963304) (lf 33538393350157) (lf 33538393350157)) (node (lf 1477237857281687620) (lf 135805658841124) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 141303419363505) (lf 96766553096206) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31338296188937) (lf 1144037459110920203) (lf 31338296188937) (lf 31338296188937)) (node (lf 434227) (lf 8486529193584326639668) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 130853897093212) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315186360) (lf 6936696432321592819738) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 52229017165839) (lf 116560312827956) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751532957909018) (lf 9298240000213807661152) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930430971973) (lf 74772965261320) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358969569) (lf 140748226822176) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 2617368583) (lf 3440955) (lf 127555966140476) (lf 2617368583)) (node (lf 6912598055) (lf 8855211860285916020764) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241712) (lf 12013699092) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68726792478765) (lf 122052099473420) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 3457383) (lf 14161191059) (lf 14161191059)) (node (lf 11142112670088899641358) (lf 9371756731943835041836) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989319) (lf 557107) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1044913185855602702) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 134702859460757) (lf 9371900858127027437632) (lf 134702859460757) (lf 134702859460757)) (node (lf 12839492374438441861148) (lf 891787497707765768) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68726792364093) (lf 8781496940485470027802) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606218076311) (lf 136352327729216) (lf 122606218076311) (lf 122606218076311)) (node (lf 33539064438813) (lf 9372081028500401651824) (lf 33539064438813) (lf 33539064438813)) (node (lf 108203214782563847118798886) (lf 8781695088973470040072) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3252619) (lf 1153018270220419108) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134925950983) (lf 3162439) (lf 15972810820) (lf 40134925950983)) (node (lf 57727649128485) (lf 7379472335485979164702) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695649) (lf 12013797408) (lf 141300197695649) (lf 141300197695649)) (node (lf 61030076833839) (lf 127550328897548) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452239) (lf 8855392013067104190508) (lf 16040452239) (lf 16040452239)) (node (lf 14295916691) (lf 16577511494) (lf 14295916691) (lf 14295916691)) (node (lf 7852564565) (lf 8781370836397368541204) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236557) (lf 123155906297886) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 8855392028460266979400) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 666607517815701512) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 1044919782925369370) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53328528793625) (lf 138552827412566) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665325) (lf 1044933528968298504) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273498665) (lf 720660604922314764) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211535) (lf 108858899480612) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 846773491532791856) (lf 548883)) (node (lf 864779649745649816) (lf 7822122132363240767512) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592315) (lf 127555362160652) (lf 4362592315) (lf 4362592315)) (node (lf 108807751488355205487591464) (lf 103358119837708) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 900812294652502148) (lf 3424599) (lf 130855172161606) (lf 900812294652502148)) (node (lf 11745468579) (lf 9150449844055423057960) (lf 11745468579) (lf 11745468579)) (node (lf 98531217821732469624815622) (lf 108863664209956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856946225) (lf 8559982882616152113166) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 8412580084404233699374) (lf 106114751783081) (lf 106114751783081)) (node (lf 12618104419007622332438) (lf 2023532) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 108861583835156) (lf 2023655) (lf 2023655))) (node (node (lf 103914386186389) (lf 109962706092076) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526441) (lf 9150621005030519259220) (lf 12953526441) (lf 12953526441)) (node (lf 7181475939) (lf 1071931485487136776) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590849) (lf 87968178536480) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483134469) (lf 3326257) (lf 1071953475720151088) (lf 2483134469)) (node (lf 29140078370853) (lf 8412616101106624823320) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 16577052686) (lf 17114325179) (lf 17114325179)) (node (lf 8855486620552901755048) (lf 96764271394828) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11678236815) (lf 3440993) (lf 130857453863016) (lf 11678236815)) (node (lf 59927477723173) (lf 9150666016837537234984) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512009) (lf 11812134960) (lf 13490512009) (lf 13490512009)) (node (lf 16175145137) (lf 9530015758) (lf 16175145137) (lf 16175145137))) (node (node (lf 88520954929301) (lf 94568200896536) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482931) (lf 9150449853951027707962) (lf 1482931) (lf 1482931)) (node (lf 104576584825608357357961242) (lf 140754065293404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 891797393312612378) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550798358) (lf 139650057355316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325083) (lf 9372081019704308629600) (lf 12819325083) (lf 12819325083)) (node (lf 59930162274341) (lf 127552476479496) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224751841) (lf 1071944679627128864) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9597689991) (lf 3309885) (lf 1044938474623041596) (lf 9597689991)) (node (lf 15503515811) (lf 7084387479601361141788) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744829) (lf 12013748250) (lf 141300197744829) (lf 141300197744829)) (node (lf 68726792429613) (lf 13288128524) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 7379562415175108132908) (lf 12819243183) (lf 12819243183)) (node (lf 6375989263) (lf 6174572595) (lf 6375989263) (lf 6375989263)) (node (lf 2056371) (lf 6936669407425293664276) (lf 2056371) (lf 2056371))) (node (node (lf 85232590831888008332066826) (lf 123155772080156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098979476296319124) (lf 9371954901322555981888) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701911) (lf 1071931485486940168) (lf 69825498701911) (lf 69825498701911)) (node (lf 140754468946164) (lf 1044919782925172762) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 122606218043535) (lf 125357748158536) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311925) (lf 806232303356608520) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777063) (lf 693635708220506124) (lf 131407277777063) (lf 131407277777063)) (node (lf 3383707) (lf 103360267517988) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152082650513412) (lf 3375433) (lf 7248511044) (lf 9740205152082650513412)) (node (lf 57728186064937) (lf 8855211861385427648542) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933595480224) (lf 98417028857888) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 110621361578709332567834670) (lf 1044957166320730124) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7822122132367603810436) (lf 3473779) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 8412679162496524402732) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 135802974470214) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114405) (lf 891794094777729044) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069845) (lf 139648580960286) (lf 51129237069845) (lf 51129237069845)) (node (lf 9076653869361316282518) (lf 9150611991234194735176) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621446814) (lf 693629115579973640) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099733975230) (lf 846764694902702112) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53330676293661) (lf 131956428636256) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021021) (lf 98415820259340) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500755017) (lf 84666958954508) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326223) (lf 14898937892) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 96763197816880) (lf 1204357)) (node (lf 1008911880453079192) (lf 8412471985918548705304) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341807) (lf 135805658841100) (lf 4228341807) (lf 4228341807)) (node (lf 132506789404841) (lf 6174310412) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1206980094170578948) (lf 3490139) (lf 9445777909713082318918) (lf 1206980094170578948)) (node (lf 11678351522) (lf 8855337967672552390696) (lf 11678351522) (lf 11678351522)) (node (lf 117661167575174) (lf 12013240356) (lf 117661167575174) (lf 117661167575174)) (node (lf 62129722695729) (lf 78069889269774) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7895918115861830975622) (lf 3178881) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 7084387492795500675124) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976533143) (lf 16577839214) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872528070710259515448) (lf 9932996628) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103364630364308) (lf 125355869110316) (lf 103364630364308) (lf 103364630364308)) (node (lf 16711622825) (lf 9298276022413756923988) (lf 16711622825) (lf 16711622825)) (node (lf 15369789603) (lf 8191147077034557440008) (lf 15369789603) (lf 15369789603)) (node (lf 70926621089889) (lf 891800693324169248) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 1071953475720282160) (lf 4630814725)) (node (lf 88255274414894044227608610) (lf 8486529178191163850776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 806232304161914900) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 12616957964) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812111379) (lf 3342691) (lf 140753461313646) (lf 1812111379)) (node (lf 12617908397) (lf 6862999537914772619308) (lf 12617908397) (lf 12617908397)) (node (lf 745551) (lf 12617932860) (lf 745551) (lf 745551)) (node (lf 111830139851395718072385586) (lf 108861181181966) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715631349909) (lf 116558433779736) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482805) (lf 8265042170506912530496) (lf 1482805) (lf 1482805)) (node (lf 51133398294557) (lf 1153049059969204328) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 1071941381091786778) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615247) (lf 131953878499386) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 9298240002412830916708) (lf 1548349) (lf 1548349)) (node (lf 134155989721314) (lf 999873890375925768) (lf 134155989721314) (lf 134155989721314)) (node (lf 9482770506747171569856) (lf 1153009474127888416) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 10134610055) (lf 3440961) (lf 13288128580) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 9150593952646429409308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 1044933530176258074) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429788191944845590572) (lf 108858899480588) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46732801155093) (lf 3342701) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221927) (lf 9150449846254446313516) (lf 131403519221927) (lf 131403519221927)) (node (lf 1974497) (lf 122057803939908) (lf 1974497) (lf 1974497)) (node (lf 9224480056518695862450) (lf 6493974571253223391252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008792731) (lf 136349911810076) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515687) (lf 9371972915721065496640) (lf 1515687) (lf 1515687)) (node (lf 69825364451359) (lf 78074452492296) (lf 69825364451359) (lf 69825364451359)) (node (lf 2089087) (lf 108861986488346) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104918) (lf 139651399532616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33538661785629) (lf 891811141637423112) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870068535266394278) (lf 846758097832804364) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326217) (lf 557092) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325703) (lf 3490121) (lf 122053039210564) (lf 92919001325703)) (node (lf 128104984289447) (lf 8855464062964560855070) (lf 128104984289447) (lf 128104984289447)) (node (lf 581699) (lf 87968178397216) (lf 581699) (lf 581699)) (node (lf 140203907735783) (lf 127550597431308) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957885309060) (lf 3375481) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446959) (lf 8486529189186280128556) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995510293) (lf 1466460) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549845) (lf 1153002877057531924) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143888187405) (lf 102265856147496) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825639449) (lf 9372026963314640552008) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051105) (lf 8781343808202534502408) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841401) (lf 1044923081459793952) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10625756967207516225564) (lf 126459138850916) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472877) (lf 103366105989132) (lf 139101174472877) (lf 139101174472877)) (node (lf 62129454227529) (lf 1044919782924828684) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277077) (lf 17180917796) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 1153043558988234788) (lf 286725)) (node (lf 106113677910169) (lf 138553901154406) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905906333) (lf 417804) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642313) (lf 846764694902669324) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110512261111941) (lf 3293515) (lf 1153049056546455620) (lf 110512261111941)) (node (lf 128105521160329) (lf 9371720700947792756776) (lf 128105521160329) (lf 128105521160329)) (node (lf 11953940559313576148996) (lf 1153057305031344160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131957436235950) (lf 6936642382528994508814) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2080563219) (lf 3539321) (lf 2080563219) (lf 2080563219)) (node (lf 91882494649641645491191848) (lf 9150620983040286703660) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295908500) (lf 15570108467) (lf 14295908500) (lf 14295908500)) (node (lf 9298276040562678857908) (lf 103364025614356) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51131384602653) (lf 126455112319016) (lf 51131384602653) (lf 51131384602653)) (node (lf 3825541145) (lf 8855446078252865290324) (lf 3825541145) (lf 3825541145)) (node (lf 17248821471) (lf 846751500763168776) (lf 17248821471) (lf 17248821471)) (node (lf 70927023808609) (lf 846764697050382368) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 89070240841860) (lf 3375401) (lf 122057602613296) (lf 89070240841860)) (node (lf 1368227) (lf 7822230218754297856024) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 98415820439566) (lf 8523341855) (lf 8523341855)) (node (lf 132506789388457) (lf 140746078584844) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448981879698046982) (lf 3293533) (lf 15972810844) (lf 9961448981879698046982)) (node (lf 33538393350181) (lf 8855464068462118993960) (lf 33538393350181) (lf 33538393350181)) (node (lf 40136939708425) (lf 12013371428) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194345) (lf 1044913185855143950) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143619751945) (lf 1080947480969371672) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080969475564880044) (lf 8412580087702768582708) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376104027) (lf 135804584968284) (lf 6376104027) (lf 6376104027)) (node (lf 9445854497302812360888) (lf 1153002877057990676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18144022421519) (lf 105564793733166) (lf 18144022421519) (lf 18144022421519)) (node (lf 11584834534455804051482) (lf 9371972933313251541088) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 59930162520133) (lf 8560136001704948105224) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304359002361) (lf 127554087092256) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 108864268189756) (lf 2617319431)) (node (lf 3154452519) (lf 6862963500321660567580) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567457) (lf 98416223354900) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129722712109) (lf 108856349327372) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 82814444134824463330082835) (lf 3359079) (lf 140746079174748) (lf 82814444134824463330082835)) (node (lf 61027123601455) (lf 8855247897879028072492) (lf 61027123601455) (lf 61027123601455)) (node (lf 876635) (lf 108863664209988) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 9530343438) (lf 2007219) (lf 2007219))) (node (node (lf 828746454143238280) (lf 92369446043676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93091568025198314593337364) (lf 8855392024062220468288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718556701) (lf 666607512983797768) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889361469) (lf 846761396904886298) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606352326799) (lf 125357211287616) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504365) (lf 9150666050922397696102) (lf 33539064504365) (lf 33539064504365)) (node (lf 16376463589) (lf 999873891315466248) (lf 16376463589) (lf 16376463589)) (node (lf 3187075) (lf 96763197653028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3260741) (lf 14898937924) (lf 1122313)) (node (lf 57727112241161) (lf 9372080982320913285148) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728417) (lf 87968916471840) (lf 141300197728417) (lf 141300197728417)) (node (lf 69826572574823) (lf 884748) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83418980840616371656237060) (lf 3342703) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040452263) (lf 9150485875051465343020) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 13288128563) (lf 5704933395) (lf 5704933395)) (node (lf 8389566565) (lf 8191075026037589147668) (lf 8389566565) (lf 8389566565))) (node (node (lf 102265185853586) (lf 98966650126366) (lf 102265185853586) (lf 102265185853586)) (node (lf 1466519) (lf 9372062987713613070400) (lf 1466519) (lf 1466519)) (node (lf 140202833862871) (lf 6493920521460625080328) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358887647) (lf 10335649818) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18144022470681) (lf 138552693194836) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187757) (lf 98415418245128) (lf 106115557187757) (lf 106115557187757)) (node (lf 62129454243941) (lf 81371108376588) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293453) (lf 13288128548) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3440927) (lf 130849266565156) (lf 548871)) (node (lf 123705863938201) (lf 138555109113976) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401632412) (lf 12013240332) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 108807751488355205487820872) (lf 1044923081459761164) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 900812293645844612) (lf 3424597) (lf 122059079008326) (lf 900812293645844612)) (node (lf 1044936279962468488) (lf 8265006128515753967656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 98531217821735768226848834) (lf 103362079457316) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1974385) (lf 6936669404126758780942) (lf 1974385) (lf 1974385))) (node (node (lf 10671562903) (lf 3391869) (lf 10671562903) (lf 10671562903)) (node (lf 97318524526761) (lf 9372026947921477763116) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232641470535) (lf 884787) (lf 52232641470535) (lf 52232641470535)) (node (lf 974935) (lf 81370035027988) (lf 974935) (lf 974935))) (node (node (lf 51131384569869) (lf 139649252048936) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622761) (lf 8855464092651374805076) (lf 12416622761) (lf 12416622761)) (node (lf 140752589668512) (lf 999873890375467016) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023611969) (lf 10737975328) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 140749300564016) (lf 2483101701)) (node (lf 55528088969251) (lf 7822284261949826400280) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114341567) (lf 9529876494) (lf 17114341567) (lf 17114341567)) (node (lf 136904835670185) (lf 11811553292) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81605370723245044522893318) (lf 3277151) (lf 130856782774366) (lf 81605370723245044522893318)) (node (lf 59927477755949) (lf 8855473075661373751336) (lf 59927477755949) (lf 59927477755949)) (node (lf 1477220814650114056) (lf 140749501890596) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194289) (lf 8560081961807954444302) (lf 16175194289) (lf 16175194289))) (node (node (lf 10330428900450345598996) (lf 1144037459110920259) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 483379) (lf 9298185932829023305780) (lf 483379) (lf 483379)) (node (lf 6376087635) (lf 135805658841180) (lf 6376087635) (lf 6376087635)) (node (lf 8523849851) (lf 87971265249306) (lf 8523849851) (lf 8523849851))) (node (node (lf 17044242358287) (lf 123157382692916) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819341499) (lf 9372026976508780085344) (lf 12819341499) (lf 12819341499)) (node (lf 59930430971941) (lf 108860778528776) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358969537) (lf 999887084515459104) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 12617351228) (lf 4764852231)) (node (lf 11745435815) (lf 9150359765465805717532) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288241696) (lf 9933086740) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930661) (lf 127550328700940) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (node (lf 11142328850567662002214) (lf 7084387488397454164012) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449731143) (lf 1466436) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1152999578523107342) (lf 2023603) (lf 2023603))) (node (node (lf 17044376608787) (lf 105563585773596) (lf 17044376608787) (lf 17044376608787)) (node (lf 846777897163571348) (lf 8855446067257749012544) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12839492372788973043740) (lf 9126903816) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658288700) (lf 10335322138) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014032031887) (lf 138551351017536) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 9372081032898448162936) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214755541699262988326) (lf 9445804897225986129928) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3318163) (lf 103358656905252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3211591) (lf 17180917828) (lf 40134926082057)) (node (lf 57728185999397) (lf 7822194193255813709854) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197630113) (lf 10738393120) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826438291503) (lf 7248510988) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86321931657349) (lf 3359091) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384938639) (lf 9150539918246993887276) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 108863664390214) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 9445453623052120358932) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477275) (lf 125354929586206) (lf 33537319477275) (lf 33537319477275)) (node (lf 1368215) (lf 9150593976835685220424) (lf 1368215) (lf 1368215)) (node (lf 139653010940118) (lf 8559955857719852957704) (lf 139653010940118) (lf 139653010940118)) (node (lf 140203773386943) (lf 84669643849754) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293663) (lf 139652339056726) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021045) (lf 1112516660436992008) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642343) (lf 84664811470860) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244303) (lf 1071965570347876388) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3391779) (lf 103365904662576) (lf 548899)) (node (lf 1008894837821505688) (lf 8855139800492854706200) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592303) (lf 135805256138764) (lf 4362592303) (lf 4362592303)) (node (lf 108807751488355205353373736) (lf 4563697676) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 106507) (lf 3473751) (lf 140750776959046) (lf 106507)) (node (lf 12550791341) (lf 9371810772940340330536) (lf 12550791341) (lf 12550791341)) (node (lf 98531217821735768159698950) (lf 1466404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856913457) (lf 720654008121032718) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 8486529190285791756334) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248573974) (lf 15972810803) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023639) (lf 9932865556) (lf 2023639) (lf 2023639))) (node (node (lf 103914654638229) (lf 116559775957036) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526425) (lf 9150666041026793046100) (lf 12953526425) (lf 12953526425)) (node (lf 6778806307) (lf 1152996279987765256) (lf 6778806307) (lf 6778806307)) (node (lf 70926889525345) (lf 1071944679626932256) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 8560289146082511536176) (lf 4630618117)) (node (lf 55528357437477) (lf 8265096191712208519192) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 999877190588547086) (lf 12819226783) (lf 12819226783)) (node (lf 9150634525732254580904) (lf 1071953475719790604) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95668115988614) (lf 3490145) (lf 140753058660456) (lf 95668115988614)) (node (lf 59926403915789) (lf 9372062974519473537064) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 16577331248) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248952497) (lf 78071500144654) (lf 17248952497) (lf 17248952497))) (node (node (lf 84122774184073) (lf 98966247473176) (lf 84122774184073) (lf 84122774184073)) (node (lf 1532083) (lf 9298023806540972556346) (lf 1532083) (lf 1532083)) (node (lf 53332555817045) (lf 1044957171353976926) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523833403) (lf 10335059994) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550765582) (lf 105565599039546) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16845889723) (lf 8855473108646722584676) (lf 16845889723) (lf 16845889723)) (node (lf 64328208785445) (lf 9127690248) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304224751809) (lf 1044923081728786464) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 103361341521980) (lf 10134560903)) (node (lf 11745419399) (lf 8412616103305648078876) (lf 11745419399) (lf 11745419399)) (node (lf 106115691323553) (lf 10335739930) (lf 106115691323553) (lf 106115691323553)) (node (lf 13429788193594314408036) (lf 108857825738764) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 46730922074131) (lf 3244397) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702671) (lf 7822284272944942678060) (lf 11879702671) (lf 11879702671)) (node (lf 7449731087) (lf 12013240388) (lf 7449731087) (lf 7449731087)) (node (lf 1859795) (lf 693635711039127572) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 125354795368476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93696104730989123072213014) (lf 8855464081656258527296) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690001951) (lf 1152996279987568648) (lf 53332690001951) (lf 53332690001951)) (node (lf 140754468946108) (lf 84669643653146) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 122608365592719) (lf 126457259802696) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221912093) (lf 98415417786376) (lf 35738221912093) (lf 35738221912093)) (node (lf 128108608413863) (lf 720657306387382284) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178761) (lf 1044938474622779428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869319544422404) (lf 3408201) (lf 130849266434116) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 9150359766565317345310) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933327044768) (lf 87968916930592) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 110620845065368920025317422) (lf 122053039210508) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957885309074) (lf 3506547) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189365801) (lf 8412724198492798189612) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995624981) (lf 1071965574978715718) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114389) (lf 9932406804) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537051025421) (lf 94569274638376) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515577) (lf 9150620998433449492552) (lf 1515577) (lf 1515577)) (node (lf 139652943757470) (lf 8191047997842755108872) (lf 139652943757470) (lf 139652943757470)) (node (lf 9445881518900173848766) (lf 891800691847495712) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 53330676293657) (lf 136354475212896) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138605) (lf 98417028366348) (lf 106115557138605) (lf 106115557138605)) (node (lf 66527500754985) (lf 891797393312530444) (lf 66527500754985) (lf 66527500754985)) (node (lf 3358995) (lf 15570108452) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1044931877553078320) (lf 1335429)) (node (lf 1008911880453062808) (lf 8486258962213521129496) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341791) (lf 140749501890572) (lf 4228341791) (lf 4228341791)) (node (lf 136904835915977) (lf 122052099211276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1206988890263601156) (lf 3178845) (lf 1071965570348187718) (lf 1206988890263601156)) (node (lf 12483674284) (lf 9150485872852442087464) (lf 12483674284) (lf 12483674284)) (node (lf 126457260597382) (lf 16576643108) (lf 126457260597382) (lf 126457260597382)) (node (lf 70926084186161) (lf 891790796242845710) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1253401) (lf 10469531676) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 7822257255745224917044) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553951430) (lf 17181335680) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872496543863466164280) (lf 130851816718356) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 103364831715476) (lf 131952938975276) (lf 103364831715476) (lf 103364831715476)) (node (lf 16711622809) (lf 9372062998708729348180) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 792708308456046600) (lf 15504007331) (lf 15504007331)) (node (lf 70926621089857) (lf 891800694397911072) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 12617023548) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 8855464059666025971736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356162593) (lf 81367283302420) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315742819) (lf 103360267517964) (lf 7315742819) (lf 7315742819))) (node (node (lf 5570207763) (lf 3375461) (lf 127550597431388) (lf 5570207763)) (node (lf 1433647) (lf 7084360466799689891884) (lf 1433647) (lf 1433647)) (node (lf 876623) (lf 16577429564) (lf 876623) (lf 876623)) (node (lf 2023669) (lf 891790797719519246) (lf 2023669) (lf 2023669))) (node (node (lf 101715094446217) (lf 125354526933016) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538930286629) (lf 8855337980866691924032) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605853) (lf 1153057309863182440) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889607261) (lf 1153006175592415258) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 105014166282395) (lf 138550948364346) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026805) (lf 9372026978707803340900) (lf 35738222026805) (lf 35738222026805)) (node (lf 134155989721314) (lf 1044909887320719368) (lf 134155989721314) (lf 134155989721314)) (node (lf 9482770506746634698944) (lf 9445804910420125663264) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 108857825738820) (lf 11208351879)) (node (lf 1384489) (lf 9298167905236374257692) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 1071955127940530202) (lf 106115557171361) (lf 106115557171361)) (node (lf 13429788193594314358828) (lf 1153030364848504844) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 46732801187861) (lf 3211631) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015240155279) (lf 9298023798844391161900) (lf 105015240155279) (lf 105015240155279)) (node (lf 16175079625) (lf 127555362160708) (lf 16175079625) (lf 16175079625)) (node (lf 8389599349) (lf 6936696429023057936404) (lf 8389599349) (lf 8389599349))) (node (node (lf 837756402579759250) (lf 138548935098396) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515671) (lf 9150666030031676768320) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 639585920051429384) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726687) (lf 891797395863027738) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8191210140627843104910) (lf 123159530176596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810925) (lf 9127223304) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076843046387410583718) (lf 81368424022028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178765) (lf 6174572580) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370119) (lf 3162443) (lf 1071978764487606340) (lf 110511187370119)) (node (lf 128104447402121) (lf 7379472340983537303592) (lf 128104447402121) (lf 128104447402121)) (node (lf 680003) (lf 87968917061664) (lf 680003) (lf 680003)) (node (lf 132507192058031) (lf 1071984262045827084) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1677910035) (lf 3408249) (lf 1677910035) (lf 1677910035)) (node (lf 35737416605737) (lf 8855464070661142249516) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327672045589) (lf 974940) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549813) (lf 96766955749396) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477269) (lf 105564391079976) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120639541) (lf 9298276015816687157320) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329633) (lf 720650709586149384) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841393) (lf 87968178274336) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10625756967207516209176) (lf 131956697071716) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472861) (lf 12013043724) (lf 139101174472861) (lf 139101174472861)) (node (lf 62129454227497) (lf 84669643309068) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227927) (lf 7248511012) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p33336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18b4393517388721a1a448c7090dc6439438f91731121441613c8357220a209a8a1c6ff06a906d60da83572286203a1a3c32d068d1f4e38987390ee104c63e98130a2e7245447e517190ba240648189008fa71f4c48248ff8e3e0d140efc37b11fd076e0ed836b03bd45be0ba8deca2db07ec8b5c7e122d3242c40951678df616f48b2c6d10ea93b5676a81791e113db67b68e6d02da3ec28aed15d0265200e4818802912f225c466c8ed119923be400812e8fab1f5447786bca2c70d741ad87730da21772883c59b0bbd20e642d837b922220e21a4c73b0ee9099e1bd832d04e2099c8838348907b1f5441e8356918f24544635161825e0d5c8828800a2bf096433f85e0a2bb200c481885ca2b71bcc39348eb91da23aa8acc6d506e9455e38984390eea1ddc36a915585ba0dd2402c17902da3b923e9c7d310090d4619a835086ab0cd41aa51538e6a0ea619783a8a2a3231c48a8826a26724544484a958e721dca3fec113028d1d6e47187fc869f0cd41a747578eb61b043ab4a8b870a0dfc54545c78dfa1d622e0c711226511e638a82550b3e17720a5c5c10d86171a0a1c14b06be050a23ac47906b611d2547ca97151e1e1c54a4baf96aa2ebc3cf8bb2a29f0d6c1b4828ea29b2d7c5e487831795452e0e09149819605823d8c7b1085e1dd28a3c397040e0522235c46b08b20dd2468c8690c221f3e3e788d0a28b235c432c8fb10c9145e3878516a287240c42051418e2244fe1ce872ca27344e41b587768a170e541cd821c8a0f141c362850aa27b1b043698504a2770e6c0898148a2731c4c29086d30ee10a4e12885e0851b0a341ae8292a26f0e743955135873e1cb2899c39f0e5544c612c859b0bb91bd637a8724a243046c2b6843b0a421b4c3ba510f806a0aa487bc09f21df0c24436c7e1121620ba411c39b21c11f3625490f68f8f1a748944151a17641bc7fe85b521de0544251847b0f8e121c43287cd0fc6443a3e3c7c71b7600bc7fe47c7a176208c85e863d21de054425184b9096a42dc84b906f0d22172c23e84cf0b5a44a446988d70f8e1f344368865092600042434823a17643bc0a884a30442348c11382291ffa44846dd84b9096a42dc84b85df20de16bc23e803d090e21a43e78823103a40bc357912f85b21a1a890cffd217643bc0a884a3005e39ac890809ea25b11ec2d68031090d44ae04f87e30f9a219424351298b5a1962893c54d224b1f94891c8e3114944863f187cd10ca41bc88fc47b0b6a121a88ec47b0b6a00f4243511b84aa094c3435119805e09c403a511790d24456458882287630ec40df815ea2270b24055415182a241ba874c03521d2027a887c09f1cd544363a6865c813f025c04f510b807a09ac25390f7809201d2876c6f30e5105460a890ba81570264055481d807a09b42d8823e82a3008c0a8881d0132442a40ec1511ffa16d401e90f70442009400f881d0d5e13848548e6b21da219443487cd0f9e1f8c41180a3048205a40c2817903160cf47d68f6b1e42058410480f2a1db054435790a909c23ff42da803d08f6008c00f8489090e13f48868f21212e127488090b721da0b646dd8689011a159c09d858e903b2074735510d894a129c85b8ac71b75207685e81511ffa16d401e90f7004642a440e910b9d962b4616b80b2903b18f426b881d013d2b1e011801f103f0a14047481d88f61f7c3f187e70f8e1f343e7887f10ca236c26584890e0714ec32e41519ffa16d481781510d3a1a5485b90bd22021c0c84b47c9873a0a22381cffd007a43dc1108e6b012e443c12f881c82a340bc0a88ffd007a16d488690f70442008c00f86590c7a42f411389ff0d4e42dc136823f10461f3c43490ed1b761676047808d09930e6c1454153872e11da0a8cffd007a16d488690f70046007c2ce85c10b8a1bd438186fb02a6132431e90bd0d4e054432f87c90c3239ac885881e9043144c35e8893122223c240fc03d0442207611f88210f9a1f8c04f47c9844218e4343825f057e0a6414a823f15a22b1c40f83cb0f92414c417840b087a0c1a0a8c1530c7a42f42ce8ffd0b82440484b86a7099212fc2da85c50df600f423d90f704420094322910f04be186411f8687103a0afc14c82ed052a1f1c5698ecb0f8a1fac0278019015e06840a8911282a73ff42da859d0b8200f4886847b21ee088401286590d1e1a5485e9101212e443c12f8619047e1a1c40e82bf05320bb43e38ecb0f8a1fac43f8099009e134400c80af099606840a9911382ce3daa888c90910d9443e7fe803d21ee08848878dbb04d6129c024823f00ea207c48587d8a21f008c00f808ea21b3ff487b82210046007c46b87cd104208fc12f910b84d6023c6dd51098d2a1962883c357106e441648a883ca207129c84b5101804643fe2e9849ea1db11ec87684ab090d43f602780aaa1f71f7c87cc9090fd543de87790baa1eb04e41ba50f39212201a878c80912161fb2877ce6b056e3ff2876c5ad20dd43ae46d88b10fcd43a611f90e78fc623ec41048b7917222da872c4e30a25438e07480ef004d438638a825106e9437e21a873b077543761fa819e841b0e5c1068144a1b709642f150d9a1b22f1c2ff8ab0a1b3179c2f68ab4a1af179c2f58b78a1ab09442ee50d382261482868c28304fa0dd2867c379077e1132866c5930b9928a61bc83831451) (ReplayFast.packedGroup 6 0x272050c0970141028e04b80a28ff3217c3fc484f90be213a408c85f102122064818880902f240c40b48579206223a00cc8570031209642b8824901b215c40647f590ae1fd2420c90b108114d645c8534913322e444c487d917221f2112c8ed0449227647688c290f723b443d488d922223c23fbc9110fed1f4648887d091172444487488792222302425c9111095031e48a80c690532454414485591622152422c8e31089042e47d810a8f9723ec3e5487191f621c240dc90910351f1648487c4910b242445546bd91f21af2441c8f70d79220647986bc90ff23d435e4599917a166229ac89d0a6913a644684e8908b222c27444cb910a132a421c8830995210644084ca907f221c265481b90fe132a1abc84506ad20664218356902f21041ab47ff907e0d5a112c81904491fe640d82248fef205c112410b8ffe042a063c7f7018d1f463fc80c680331f4400c47cb8f9600623e2c7c50031464e23d84ab0b5a00c492550fd89a2026487e518d8e224632128c71504a1457e2779192952b1c4c54a51078e2a457a545c715220d1ec638987b087130e2454551218e26448289ac71122691bd638886f4a26f1c4489b51318e2a44c2149c715052544b6255912c8ee31c4c3b84a29870a28a23bcc7130ef11dce38987728e571c4439547278e221c9a392c7110e491dde389877681a70cec06947298e221ca21a9c33506a5177e38a85dea1b71c5486d45e38e2a178a86ac71521a9177638a85dc8bc31c542f050d38e2e434a28fc7170a3d148638b85208a4b1c5c29251d38d9e474a8bac7b322e949860308ad0915f238c4575181812e05cc05e91810145497e43187d8a4bb0b6c1ba48e59162239292dc75f0cf14966234924ea4af00dc15b85b52255495604c87d90fda01cc054811f0342085a927c057249d494e22b82e1065149462e48634a49f01641ba524d8c7a19e2882d1c700e60e1c8825151a2a209e2925c4872493451432c47dd90ae1f7204ac2850127024c00d8094a48f0b6414e52458e9a1532921c049238d0bbe02f82ef016549060e58374a47f0a1c1ba5233873e1f028f9c8bb108f0d5c42f8846a2d31efc8f987c09013242c40448a1a2d222827a5c63b0c72166c2f14f2d83a248ca6f9cf2d1c0e37cc0b88e3e9e5b3cb40b681851e953cb67c381791e5948f613b807899871f643f0c90b0fc133066608cc306e9484e0159212a477112c8295045a0821d0c8225239899a134476150df866e437a91bc2bd1619229645288e310cd48d61ca821ea4670584918c021016148be3a6865aa45b00ac13b809f10da0c328e5c02b239548ae436830aa4530ba41ba4ded8e2e017429243bb866e10cc1dd416f9bda060c0b781871bf53cc617680b69bdb3cc40c7817b1bd93cc670681771e61489e3a390a4a44b1b442ef868ca44727444e28787139948862c0854ca43f0cdc1dd521d85da0a72767c7450e9a3b3a291c7170a45486e19e80f8a433110c1855217888a0f82465c903119520d642b8834a42b1c8c1ba521384ee1f32478c8f10d7947fe17691fea423096422d520f806e16b4895519f821e467a906c9cb09be27028f6c1d1229101ee3df91ed0d1101e603d800100f1482e08f821ca4131d1484b5147821e451a903c7e5102a07fa902c395051521e648188788ff723ec3fd4807900e2424430489592062252901c2ed0d1145f638b917ca403110c0fe51ff8546008c05b51fd88b60dd439187c2a3f7047c07a51c38b16470a8fcc6c30da21d628fbc6ab23eb1d9c34451f38de61d628f8c57b0a99461e19e82428983130425e9186a3df04ec04651ed857e47ae21e830aa3d30154059485391c6214a3f4c8570fd120564718814a3cf0af414f51e5921622828f1d1230a99478602a80b0a3bf00ac8ec51dd87460a8a8edc02b013d476625f91b2a3af1c5c389856e94e70b94113829c94db29b424c8a72a3ab16b473f51d386ca1b642ee51d18d521a1a8e7c0310b6209c4468c8d1090d47363e78868a39702743ef87e11212242c40387d902aa002c03a51c985c602ca8e3c02b00e93a6e0b691a1017a4602405c8e310153a4e7498e9b03a23cc2749c1c703823a4a8e2c1c70ae5470e3b38572a3831d443a986dca37f16bc7ee51bd84da443a8ddc6a50ba61a128dcc5af1ef146de15b8ea0a36b0ac48d9d1ab013d46c63a682b9031e196c87580a0a35f236c453445b88b611b41ba51ad86760ce401351aba1d6196a8d4c26b0475469e2308374a1ef00ac13b90f6a34b0bb40594833916220ca8bdc03722f5468e143813f0121468604b803302fa02728cfc08f011a0e6c0a2519d838607141ba519b849243328ccc0330146465e875865891b722c446d5195873605228c9c1170a410d26389843506911dd638987748fd701cc3f589090fad46461af835b03c5222644484caa31f0fdc079513f8e2244fa3edc8fb0fb51cb6388872c91ab242c46a50ed8e2243b241cc839068d46361cf90ec87570cbc1d5518b90b2244e48a8912a31314cc0d98154a30f02f40aa5185a2f2027a8c1c7ed10c7242c431518182aa45fe87987dea2f745ec04e513f8c5e44fa8bec4eb0a4545ee24291798fd2215c435517790e223ec3f7483b920620ea424c91510913b5e0bc8ed684a309442ef41df83be0d1a8adc71122b523fe384837f11fd45d6388839d0de6)) (q (ReplayFast.packedGroup 6 0x16b434e924aa78743e49d6526d90c247ea41fd26d107d4f060068074a217129c018910aa77f4c7c2b053bd8d3a464a9ddc2ab0c7a4ed49c553b9a22e08fa952c7dd00e907560ea80b0a217442c2da92a4a76f002c03853b591b620fa9d9c847120d4ec601e85b509114eb602793aca75f135c05453ad89a202a29d5c871108547ee018848500e613cc8fd53a98ac2143424e53a7859202b2889c4d722254e9627e92f9114a4b7a9d1c7430b0215429d0c37f0e354e7e2da92bea73b221444f539b90ce21ac3ad87dd2733038c0058072886b1cec21a8772916f22dc4415397808600ec9a4925f25f14e562198164a5f300ec97c5365835a15f49b25393809200b42549267259e4d229c8d12309954e3e96f93590fea22a28cfd19f01194e360d1919aa71716d48845389834245229c3c7e901454e1608d8524a21318f4884538380aa2b4291fc27f247d4e06269881aa4bb02c492e80b2a6ff4ccc051522985ca48a29bec1d503ae0dd292ec43724b913be2778522a5bf15f496f537b8016038a9bcc0cb02c94dde3ec87e124c54dd605c8154909f20dc1a246bd909e1af29b9c35b03b94dc621e8322a61705f49859348a6df124c24a84cd0a254db602e805f06e9499e2679266a483073c920515184924544460536b8a5a068c9618154a6d304fc9275367834202a29b2d35926c707ec9b0c8150fe14d7e0328374a6b313549ac535d828624c29adc1a3098313040545359835a02a29abc4a526994d5602784d1034605b49a9c0a921f602729a8c63d0cd219629a7c04300e54d3601b85ad26974ccc04e5349824e01ca9a3c57b0a914d162e98634a68745e493953418eb61f9299fc2a9013d4cf611485a0846708cc07253198df24c6299dc1b311e94ce699890fc8e0b03cc38280f4a66f071c8f04351871e0d4299ac037055216c404f9333a2f2121a998c7ed265f1f8404f532d81e603d43828350a65702f40b988c2a653124c993c2bf264b1724343518789e6120c8c380f6a6471fa444440fd81fa08ea990c2ed05454c7e42088aca63b177436b8520a5ab133c96a43b98772059298dc4d522f54c1626a9304a6330e4c3945317819a13c28bbc49322ee43f207ec33d01ef03f400e80f6a62b0aa413591db1986471a989c02b04e24b5c92f91c6a623460417182ef038a070c8ce930fa1a211a4194530d837a4a42985ccc301394c26154910b1986476a983c18b09fa240a982c1b301514c0e27e80e2a60343bc05152ffa1f643f297ec27b01154bee2d88486a5f313f424252f7837a02d297ac7c30f824bce39c8778a5e310d439d8778913b1a5c87b45b98b72227443f52ef919a2062976c2bf06114bae058805d06e94ba62758520a5cf08a4150529b89ae4a6a972c80b09954b8e13b84ab00ea497c24252e18a5a056296fc5270a9543d60a090f4a5bb21ac96dc7e901394b562d884a525a94b668888860a5af16c42558486a5ab121c2e588612222124a969c431243d4b4643787e101394b3e88887d6a5734ae496451bb8ece46ea94ec03b25394b3602d808ca5971d9c2b752c9817a05d40aa52c786ea045608a8119004d4b1687c80a8a587202c3f880a8a583097c19452bf8e861a7c32f50d78b4e435a95ec6490a9d4aee27e803b0c9a192c2a788a524e54ae64039272a56f008404652b58dae1712959c5d309354ac611082a2a55f155c24b52ad824601c2955c2bf01554aa602d8026a54f1d0c34f865aa41710f490552a5a4be121a951c4a709094a8623d85b5094e492a94fc89f0a954a7632c914524e54a6e0219112a5330b64194529788de087294ac88d11914a4e2fe85ff00e94a460c89148a51f1b4c291528d85aa0dd2945c2850651216e425885aa5131a342ba92878b924a162868496a5070b5c05a52818a4e222293fc061057e02da93ec52d02ad49ee23786ad0651246e427891aa4f3062c01980a2a4ef196c93ac4c70a9944ae0c8912aa4e713f424452718ece1efa937c13904f549b64728676a4d743cc2968155002a206a934c52d017a0562933c5cb092549964728872a4b3115c92c52638056027292bc5d30d0d489629988f4a41f43448e7c2d70651468e21b82d306e9466e02180a8a3330ac48ed5189826a04f41ba518185c602d2119c2330f8945ee02180aaa2c701848d2513980c202da895c0cb01e944161ba90e58baa097286bc2251031433e16490fca19b06cc4618e9b801602a248ac63d059219e213dc27b05020dd2488c0610161243e02187df21f202aa125c22510fd091612582450611242e015910491a311ec46849098d924892481c09722f523fe04d8e9a91f712ac8e748f9812e466247bc037225523d6019918091e711ec90748f18dca23fa476c47b24ad238e01f91a29187026c8c448c18e1a466a402c173100922f6389916291731c4c89c48b18e1a43322e7c70d0b9d173638685cc890b11ec242448988f61222243c47b090d0eb619783ac874f0cbc1d345138e1e144a455c70f21c91c76384871c8e371c2438d471f8e121c7a28ac70f0a291d8e38587628ec31c2c3b0449788fa125a0adc09b02b5056604d815882af026c0ab448f88fa123a24ac47d0929124e23e8492911f17a486b415581360552056c09901590d161968344814f026405340af813202ba054c0990151124623e849090bf1054867409d812e) (ReplayFast.packedGroup 6 0xd499f550180de07e2a7fc26b05520c32a7ec3b302bd53ee060810102a9507e0ca941ea9430114a5054f9808a01c2a7bc061004d53d694d82c910592b7e26a8ade905b20b418454dd888a53727abc061122212740d0850d0ac13c4e83a8f1325923d5a33cc679015553ce02d808ea9e3013c93354ef85c65032a76c04b034e02a29f4d3e900e5456e382850501e91fce1cf915a8cf31fcc4728678a9d7008c23c849ea9d3133c24954e7896a539602d849ea9c722cc3fa80a8a9c3047c2bc821ca59f012425487cd259e499aa6fd0ef014153763a383e0837714b447a40cf819e06ec0b054db80c243faa6cc19523d9535e064813701f153560bc8154a9a7449405054d1840a2442a67c74d0c7a46aa2e7c2490b26173aa66c3fd0ead474617191d0a99706ac8cd54c987660a7aa60c4d129814ca602790f922224ca405554c78a5a05c40aa54c5830e15f42939244a987060c05152958b2616b4320929511614ea6293888521f215f49ac81ad00824ea2a60d11121f2013c24880a928bf1434a2f53138956010c98944938092124aa5fc73d0cad52f6158809ea3b30ac48ec54bb914a1522a5cc0b1043a017402f845aa96f21a446d8656a96b13ac08d8520a967061496dc54d25b622a2a58c51901a3034427854af838e2442a56c185295720a4050535f80c64d7aa54d0cd0fbd529e94d90b8a94b1ad431d54a38092129c03954a1808e20f2a4fc025003e03e2a4ec2371efd526e0b69424a933018424e54978226148a75dc4d109213ae636386bf233a478271ac931129603744a84adf8366466a567c2b301452926371871c948b1bf43aa43dd8ad60f5e21d877687a70f4c74e8ea70b5a3aa21e9c3d30b6216d476843d39d7616bc75c43cd87ae0f741e68b1c87930f4c1e18a45077e29221e1c3d307860f2455f4abd80864fa403a4a4795ca2b842fd8ae6901702f4019880b02b10f4e5238abd07a62b3a565d0191c692b065658af10dd62b02565c6f10dd22b2a569d49715be2b2c1df8ad2a92f525c56783cb157d525e1e283d5157952568359093094e36daa49d0df0d1152462469090821b04440868026a91f00dc04f47eb80861fac055548d85ce0bac1ba548b84da2a9aa44c2e705d643d2866d0f321f21354866548784da0d04121511fa23e45e40515485a22e090aa41d25f0f994d2e01b934aa903148425048fb88f623ea405c80b0fca028aa3fc7150e261a32709ce131c513f0615c82b71f8140667ec901905663f2a7ecc2ad05523f62a3ec2a71c45388671085b51cf951ee02180a6956b10dc21982a291171cbca05874f1116245a057c04f09a202ba54ecab5153951e613b826d1b25385615882ab055e38529d0c6e5274151de01b9185090951d638a87130d0951ce87e8ec6a8e3010c03a546f803e0a82709c2b51c2551b6031849ea5c700c497148f788f623daa35c5ad0b5e324aa34d0f921f9230e87888c2a8cf3b1c8568f1d26763d9a55ad467156a182c2fe8aa8956b519c55a86051775519e303860d0c022a9a54fd24f01212a7654e8a9f16e6180c5bc4a9f8bfe18245ba4a9d953a2a7c2fd8a98a8cb010c962d2c50fbd50be0c9942ea8c707448f0546185621a5432d545f834215c2a2ec2bf23ed516e0bc852d02a951660c5942b105344942a542cf84f20b3c4148826a8af013c24954558c7a1a541648676a8a705b415880a0a8a310dc21c857282330464087808ca89f00dc9f544c9811a023c12784c8a89b448c2a8544b8ebe1592a24c7e911cd46ae8d580a2a88f0b5c23183268923013c2485445838215c2a21c74d0a9d4b2629692c8a88322942a7543f901a22a2a1ed0df054550ee24288a50a954bf609d803f08ae118c234932d249e032497e5439837a02c2a1bc1bd23c10bde015804322f602a48e380730846040417b8247121550d609f9433869603caa18c7e70fe6027c00080a8a85f0ecc0b2942d804a0a82a15c03303160272a14c0490921509e0bc9425806e0272a11c47b006e13f40c5809d0fbe1f8c3f2881b10ca448c95ed2bd0911508612f91c6a83f032c1d981648ee31ddc3b8835b0d821ca289bc62f226d507633f941b84b21772a0cc027235a094c1ba4133820207b40995417873e0522178c2f1282b071405a5413896e016c87f54118f821efc3799136a7a700d42d793d2a81f1b9438f540d80c202caa05c72f0ec11ea63d484390d022a52a04c783280f106c22754058832113a5bbc15d07752a6e5bb8a9f153617a454c4b7796ee180c2fb8b7096ef2ddc2f68b74a80710648b8c795070a1c748b8844ea8031ce43ba51f18a4e47c28a8c7e30fc2219488f9151090d4ffe01a93fd856e027a9fdc00101394fe62d790e8a7b311f49ec53f78ece1a2a308c6110f9e21ca9fac43b0ef14fce94a85cca7e3206c469865aa2a301243ec886f00e601d4249838722a14e569ca9148a6231aa498853ef80ba11aa9a4c02d26914fb601593eb830a02729f4d2c50fad4f9e26591230a91452e0c8914aa7cb1c4431953e38f961f8a9f0c1c701614f7e237821ea7bb11bc19553db834602a2412c82511b94f66933863d27551f463e887fea7af0124985c02b26154f5646a8658a7a719649e8d0eb013d4f3e2968840a79b05a410f53cb8066027a9e4c1e9061520b687c882ca78f13540d680aca78b175c1ba524b88f6))) (q (q (ReplayFast.packedGroup 6 0x13f47d156099f461d347c25607819607721fcc3f901ed58161d183e0ac0718f432d5277855e1d340c3927681af035c3e25601911a232446051fb82d247eaaffc7590f751a36389871505da1a320adc0250172056aafec8692bf7236c32f4f7d8b6a16b47be55f98b6a3f127e4c5b50b5a3f22afbc005298d4bee18189828a2300f497d4121807e04dc06480f4821702ec02881210a22042aafac10f06e948661579218abe7444493355f190c657be88e8e1aa78b18f492448e3896e238c9e2849ea4ff0c2c0d0927eabdb1d9c901522f855e48ba918c1d12462059a8eec4830a9d056e8ee815aabcf14b4af355eb857e5032af4c8db257d4fc631e869527e14ac61d192b0abbf577c32f55e782e2152aaf2c22721c94eee23d93baabc7227ca62529faa9a149c2be818109fa4a7aaf0c8db0cb9577e18695dd91aa20ba96fc18109fa4b7a9dfc5270afa4efaadac09b2b69576e1d9840e886710cc0ee55d98b6a0aac32c55d788960c32900c1870afa53144509200abab160422381fcaba7015403084baaba30b7c05a842d064d573e0cf95a30335573601b81792b92572e89280a283ab01740ea55c98a5a05e42a655c780be49727c3c2df01693dc638a871700c212827a6cf4d02ee063c7b84f4d9e9a05e482c4edf9f0e063c0c58ede9f0f3e1c0c48ee49f173e2c0c78fb489d713ac28255c5814645e42424807a5f2201c96455c3a1a61b6c87a55c188c611bc82955bf88d20a0c19555bd99fa13f4626555daaba4be2addc715094156e60c292deab6f133ca1455b58a66206aad9c7e30fb61f7c88884cd248617b424955b18092562aad7c533034a055aad6c33b066e0592795cf7b02f23caa9c4c195271156ae02a91eea5a70a84969829cab5300940af55a7a24647c2ad2c1c70169568e0658166a5d7467497555a18e2e046c1ba559f8816057420853e58e2a4f92acec325064e566e1ca828eab331f143eb525b89a6496aacbc4a5090d55c63af8b0ea99f1d7c5065487821e051228dc1170a354ee601e93b8a8070ae4a67536b8072521a9adc16b26b54ae60b8936aa4d700ec95c517f813649aa8aec1eb22b90f360bc917e87870f341e1533b8a664cea405c17310151b7e36f9402a7a70adc9e952d5807a4b5295dc4c72575245634a8914a363025c8d8481f8972207aab7c03b2ae155ae016956ea35300bc8d454c3857255aa248c4d1092150d601594c29f830ac47e05307807e50d27ecc2b11fb14b5e01792d68b3311ec98340c78666031a240c4810b311fe619887f8844b0cc411247f786621fda274c47f09d1211623f8844a4e700ec93948f1865a23c2acac4b9158d54ce2f39532a9af00fca6b472f88361cbaa2bc4d128ad173e2f685cea81f0dfca0754178226505a8e1c1c1238549a60ba9268918317b44605249a492121a8afc71722bd564e50889d10f2a284aac8c2d305aa43d2ac7c4630655563625184e0ab171294933558988960c2aac3c6950ced56162938560ab07016c8f752e18af6512a8adc17925c1146e089851b22b5560601f808caaff118cabec2d9064d49b63eb926caaf70b64a64512b807e04ec89552e186660cbc97053e386660cc401b93e3284945ce8b98684aa5312e404a86b5050a54a427055798b36186486a5577a31250ca9a1c037268650aaabac47b120555ce27e93b0aae30ccc19684fd01c955be199832d2adb049c07051a986620cb48d4556b865e0cb40c7874d07c555a63da918ca7170aac9c553a583024e921d8c193076149beab4808d24de023aab4c05900ae43d413d8092aacf0aec1d782d5053555962be852728b1558e45487e9285547be01f91eea50b17249428570aac30b24887555f833e2522aaed17924f1556e2f18634aab3172c4685557998601e29d7c043275d4956021925481d703ac013555580864d62aa9c5270a992436297874f8faa24343a75551856223ca952c4ab04ee4a94896554f8d5244ba909c02b2426330ca5e554d88fa149c266881aaa9712a49ec55498a4e153aaa3c4d527514ee69dc8486aa8b4be40974491894e1242a71c1ad09aa15f429394e2aa87135405452a5a54a21aaaa0c6b509c14e062939380aa7f12a4933553d8c7a54ee3488658a43f01548e4491b8552028a3b0c909243d108621087370752246c3b055398196057aa9bc18b0312368aa9ac113028937ce377834682df05bc6f95533849a19a44584a4987162922a02c11b03c54576080838322ba5012a98d0eb014154be4249152a2831bac1a3462d8c5a4502a96c7b7073243b2a95c6f30e4954a6109832a8ec710e43bb472f8f061cbc3b15465a8ca498aa93c37b0689549630f8684a2e3106c8b8467989ae19e29fec03727fa45e49d851718dbe45c2a6ac439280145fe29694d522fe0282a91c1ad1ec54dde015804326ee01d2a90c5ff2695547e25990feaa371be4a8d5519aa320552a8dc3930e55040e081951aaa3b1344994551b820253eca8cc4bd0151545e15f8328aa2b545479781791f4554560b681851ec120164028ed902fa3cbaa89c7db00e15446a888e99034a3b0aa88c1b303463e928cfc1751bf1210e4328842823310dc046808f0232467c09f824f06e9543e185886d0145543601f8144aa171bdc2e05509a26a450404954e3a9c61582a83c3fb08e954160c280a0aa070c241c0830aa67f) (ReplayFast.packedGroup 6 0x41442f287451b72476c4ed8d6f096642528a8c7451415438634994029adf00dc6b74fef8d2618f474a4ebfa36e021401b8ebf1d963a842da8d911d913fae2c484e09d7f1ad475f828509720254270821325313afe0428ebf1d623b3e23182bb1d4d3afe7678d5d006e5494aa785c91d4216d488e961310c221ac25f91110fd2124c051818f1d7d3b3609d80949d4f1aa4abe4e9f8b6a57f488e4e958e8a06248d54e8d806e46ca745c6932c05369e23196769b231a4c9e24d798312028a6b7c4d122a12f6e8ed8cc3269d208e48591da8c2f1d140bb91aa810b5a244118e8d08de00dc35b858d2d0e12d45ed8085054a0adc195832704be022415f821f252e05a40d08d6f0b5a121c434886111b61f3c87c8617015e0b647f74d6f806e35e404e408588de1adc2c68d712d0e00dc6b785ad090e21ac3f480a302d259ac10f821b028201fc0448085235a468c1944d6fad0e12d42c686b708de00dc6b7808906520afc04f8d798fbe1f8c87c8865223a43f47f54d718e221c4c3e04d6f88de00dc10f929702d2068405187df0fc643e4432911d275a3faa5edc8232d0e12d435b8e8d08de59d415282b706560c9c7538e9f07a6097c16c95591d55208e7468e8b2d12208a475c8eb10fd208e23780370d6e16347668823054a0adc19583271b22097c16c85ad1b2a121c43488db0f9e185a411c6b70b1a052c2378037104655746b785ad090e21ac3f480a302d205e40c7821f2cd63a54b09863d1ae21adc23782d9064e49ec34382bb229e0e6c5ed90e09adf557401b8d911ade447443587e9014605e40c78d79283e369a411c58d08de00dc6df85ad090e21a443588db0fd2028c0b4821f2cd6542c35b8be705b249ec343914f10453b3676682a506560c9c12f82bf297d44a601b9128ace307040c983b302c5242e26b80430fbe1f8c87c87db015202ac4858072a7a300dc9e85129a7a244a2b35d68b043d35c66b88da9283e35f2a85d50b0c7a370aa85d1290d22370aa5fc04326ee471c0b487d7043643e4b355155a4a64552766c03723b6010c3ef87e321f21f6c0398075023e097cb384e8b8d6e3a34b44803707a6121c43587e910d2236c2378ecd1d16542c15282b70b1a0cac193824f05b20a3c755839d0c7a1a44a5f87c2aa173a341e9968911ed3ace16c96769d2b1cf42a385450f86542c5c24e8b9d4e0adc051927902f2063c7458e95283e3aca766cecd056e3a8a766ce8d2d1223cc766568b821e086a30bc63d0d22185c32b87190e7a1f0ab44c4a32d0f1adcb3f567591e659d28c9c63d0d22464ab3acec51d1b3a3435984b92cfd3a3674686b32d06128cb3f453f812e21a4430886b11b6206c3f4865d0a7e028a345c6b30ba659d4a36868b21a15a1615b8d8aad0723b46c556758d6659d2b40c74d2b9959fe2c684e0acfb12e4270567b896e53caa01c18f280559e6b3986fb0c7514ee29d881aacef0aec19356758ba643fc31c946d00ca1c8c1ba868b85c21da434556738c7618e42cd85c4ace30874194966f83420afca3d490b8202108c165890aacd323b475055258ba6553aa8bc5b50cb948e602187d90fda471c8bd825f2a2d3a36359846f006e3a3491c809f054a55f291cce8d08de1acc2c684e12a4a1d9c33084a311da12cc2f282f51fce00dc91c91509d1b1acc2c684e1094623b4259846f006e11ecb3482a5064e0cac12f862f0f821f0c21c87390ef23f9c2a9809724861f643eb87e129823a3404e8169043559a6359858d09c2128c2378037013e59a43ef87e3008643e43ed91c700e6097c08f8329043a59b615f966b8342029aa92d5250f8159a6359858d09c212cc75e86b30b1a1384251809708f63b24760955d1d1259a4430911d1d4159a631e954d2c223b0c296914b1d213a3675596111d4a3a8c0e0852d1d194af601b818b09fa4a7495e9278accf061491053259f3a129c24982ed26494af626387e522461f8c43292bca4431d0c91056658e161c343395663887a07fa08cc03f00aa47a408c91e0a413482482356618b624d2a07ec00d01f9555e1359557267d597e2e7872f0ce959760b681faacb715f4aa9565985520ac47fc5657a612424ab2ad0b32ca74cd47fc565185523fe2b27c4872c9b42ccb25c5b11ff1592631e86912251591e2d69558ab2f00dc2d69596aab300dc34884a52ab1510e27e85272885086623381930431581e064960684970cc4125564583161d0c8d55643894e490a06bc0d700e5590626695b4ac7f16b425288f6ab131a7cac445318c8614c440d563d83d60c2a877d0ef297958ee1c68374ac7321942885637866e0ce415156358b6a49ae296926aac6718f426995b4819b03342825483806244b413b9482a87f58b4a1f92c8a35f46bc32f563190c24472b17c0b1004203cc1c68214ac5b14b427e81750a9558ae88e8d8aac53052c4ff45758e2e1c4c2ba5627855e1d3432f5625a47e43d40495623837a0ecc8ff56218e9a05ec2a6561f820a22aab0ed0df23cd586e208829708195866127828aac2f10ac23956158a664f62b09c487228a197245dc63d2701204640888baac2318f4267881aa78300c488e85b5055609ac43593b90fba4f02410c4fb09ea20829cdc031024e4be427e8181273520c640a8830ac1f272c5068883885e1dda29ac53511055136a268866ac1b06942998564ac17)) (q (ReplayFast.packedGroup 6 0x34bc6b08f211afb49e48bc92729ac3128c2d185b50906193c31d8efd21da062c52d4d2f806e34bc95e8f2928064542697c5b509063bf40c58a5898bf025c23d8ecb216242f48ed84d70a4e18f49914a9d823a0214854411d98be1abc11484a309c215e408e8679010a052c6488a9d0e86322c34d95cd1eca267450193430eae0fcc20393791e352a7608e82290946317c648814b0d5e13842c48679010a34bc6af8db100b654248f7849d153a1a6c8514a9da2be128c57f8ec121463c5c8508a9d26760c3c7b095530d11357e85184a5211934be25590a29a4f349c69784a51b5d34be6da8d278956129c8484c5f823a317c349869b2169317e08e867918be1d0c630863d0a3e322e9e8865e98bf3fcc85385b50c7a1a4c62f4c618e863a325d2cba517821e845ad4c5fa7a219623d8c2bb1915147e2da85ad20150f768ed863d232d047611484a30d6a13842c480851b2e0f748aa94750c2e36c43a18d8b0b6a3b3c3ab82d92a9e1a242ea834905460094011833918be115c234821304161ec41ba86d30a3e047262fd2990c3218845de8b5b0f3e2f0230bc5d3256651b434291730a421b4c3ba43dd9b2e08a425186b509c216242bc8679006e357c1ee87432b9a185ca9480951d9a0a1409c814104260824107832905aa0b4c14b816318be18f46934c5f98be31841ba4d278e861a4ca0196451daa46aa30bcdb9006e1a4ca018fd71b490f766af8d970452128c35a84e10b1219e4042803707ba0254109861687bb370c31e83dc8c2f08a425186b50c2e18f46978d2d1b860254ac8928a8c2f08a425186b509c2162433c8085006e0f7404a8ecd251604e40a08507057e0b5416991570c2e35846978d2d21e9185e6938d2521e90f763ab8dc31b7a368c349875f0e8a3a5430b91ab179a35b46ba816907ba45226afcd971abd358ea5d93b09ac31a4c3af925b1736237c24193d49abf118c11484a30d6a13842c485790cf2021415d95bf2a520c9c16a87771abe35843a195cd1ac60ecca0f81931aef103c8a184089ac735f4a858d769ac3370c6de86932ae1357e6b18d611fae357a6cbc22909461ad427085890cf202142538d972cea5494846908f208e48248ed818f2b4f569c3f256758d6a3b3c6cb5553a2420d240b3528d89aa206a6cbc229094613842c485790cf2476c3f387e511b6448c9468d970e8a3a2c85390af031e554a946c6790452128c27085892cea476c3ef90f908c64a3425f917b057e59dab3acec91d863b047ebc4d31fad4a3601b809f0fce236c15d928cacdf1d0c745528d9326267c94686930b6a3feab01d0b71b76504c84b432385b20aec19155fd8576491aafdc5670d0955fe433875b01cd55f6afd87e68c6f171431b528d8cba1e6432c51978b6a465a33cc2a5056e0ae433c86af2afe3f4a33cc2290cf2129425582b7094602149468d8aaab3008caac528d8b5a3fec7fe8fe700b63fcc8f787431dee09448a292728cf30ae415b82a50cf24a347fb5559803e0232946cfd308c63a9a6cbceb120a24124a85904a8cf348e4231928d056e0a9411484a3010a1ad4a9484e1064e162415f86791b1a363c6ad8d951b2e542e26a8fd68cf319e475044cb899652fe891854ea7d30cd41ba4fd78e8618f404b847b0af6149c9c093e711a6120c3f94ebf8da61d5233cc0431ff63ff47fa863d0d261d7c33c43ef87de0a82646c74320912fbe485809c97db2fbc5f6837499170b4c19047f38c7a1a4c32b42518c7a1a4432b422999160214646913f02960a9415b82b92a161fcc23184691fae414c34d8ebf1fb60b6492386af0d0e08a41138b73064a094425a828e9d7f1a6c01b848710d2236c31e86570e863f523f9d50b056e0a94a5f934b02d2052c4ea8037090e21a446d87f31dfa166480147f3938e3afc34d89ff09be27c410f879b0f42280c3f98a009d7f3afc349900aa5fb010c9a791c7023e097c10a966f0641495602193e8991b02146459669191a44fe47b8c918b6a16b47fb4c8d82960adc15c913f1fae414c2d6869b006e121c43587dd10c63234648934b13aa27fc0b484df0d5e55647ed92fd09ae49546c3513f806e542c243886b0fba065c23182b7054a052c4ea89c72ab255f4347832b064e44fc500879f201a0b643489012aafb052c4ea84df13fd55664e3821f13e2047c09d934f226a365c3d08a009d7f27fc80686af09be402c75f89f0aa1716b494654bf8d5e55f2946c2b71fed3afe3cd863d0cad0bde3ec87ed05ed322e01b8ebf19160a9415b86b52a5248e4231832706560afc12f8d8b0086471c3ec87d710c643e424390fd0ca23f9c25989d8a4730ae415b8fd2a3470cd419b840899173afc0428c8aa2a30aec8294f4d8312063c7934c8fa006557477e4c8ba97e1ad417a950b1e9a322c23188ed1ff6135c6c591db0fc248e2645c5e5006e1d5c8d18d9122a216d46c38c8f1916208a7a6d50b0d6a00dc14284b92a5213840498209041e04e409d814104264a2c15f928d10d221ac46d88e50fd2028caac82bb1e9a0a5c0b155598d2618f426b924d167e1e0c32d528d8d6a00dc24384850b4656f49f2863504b24a32a85c8ed22aa19842f282f51b16476c6b795251fcd455635a82850972138404981390282084c945947522aa1b1c3949672a97f23b47fe53c585760c829a2c4b3268945463499150a347) (q (ReplayFast.packedGroup 6 0xb841ba4077864e01dc01b832501461f8c432962a864b01dc04288ed06490c9e03b9684864b35fc0c28d8c80ef1074633912d10d61f742d685e5006e052c03b934d11e60a9464782d701660c9c192805f2b35323e4ea84df13e207cc0fa8073138e010418c80b280ef107463380a5225a21ac3ee87e910c2444443491150b5a021401b8c8f0a3e028c16b9261194202d405980210036010403b818f02ee3e2c35793251f3a3a4c2668fae80ef05a47ba8271048601dc19e811f01e63b7a650c2d705763282647d12d10c2444404282a5056e0b5c93080b31eee008cad892471f01319e896886b0fba1fa4430934d11e60a9415c88ed21f202146338c8f234235140b688ed1fa6507c79b4c8f9eea53247954c6791da021401b82bf18ce323c021934f03ce029a647c8ed1b2d319e15f8e9722f60b6426b8f80988711ac19446358c9e276a20ec8ed1fee00dc20e809f0fc61f6ca3b84f311ee168c47680850d6a18d416b80b3016a008400d804100be01748e3807304be047c9f28329085a3de4985882301f23bda61fc57909c1208e19a963a8c6b1ad401b841d013e1f7c88888f70b4623b417a809708f6208c61f966900864ddc9f1825f188618d42e4945705ea32647f3890b2a4a3fea631c2d90545310e01b84b319323f9c4858d6e987f060c0c28c3f05763f5261fc17d1a8a06140c18fd5006e027c3ef90f91b2e2f6c74a81e7275d208e04282f5006e318c6338e9710463e046b795251eed10761528ca311da3fdc64788ed05ea00dc20e8ea100864c2c61f8c431a8a02745f78d6f1df6549477a4d45830a3be220ec6b5191e0ae415288ed05ea00dcb3480431a8a10747ed9525248e3f44012801f09a235bc994809d0fae21848fd441d85ea323c6a282a511da00dc74a9377013a1f7c3f18d6f21f243cc3ed934f025a0b3ca0f8f3d2a4a3cd2167d38d034612f40ab947b048e10741674e9582d205b4a0f80430d6a3cf4a9292471e6a009400f84d1265249b26a2c2b911da351474a8fd29a8b18f402188ed006e025c23d93e3013a4d2c3288d449d2b05b40c2941f1e71365e0c28ea29a8b1f9c472890b09ae59926a1c7671a7f0b643444cadab6e44443ef46238c46491a647c8ed0d6702147bc42db8d661194193411d8eba488c3c4878f13ed02160428cad23d20214656940d05b6128c08e968718bd0b6e04282db195a47a233cc6bf0d921c4caff453f8326085216dc08505b60b8c8c091c905de0bc4a0695a5037a008c29f86af0d0e1a242ef86d10eea3a2c311c2e30546480c15d873b077514fe04282db05c619e4b43927b0c46474216dc11d010a0b6c656940d0a7e42f425d96868a7f02d40e280b300ba017cad286b51b2e350c6a2930f25d50b6e042811d006e0b6c28f8c8f195a02d4059805f1a7e0714ad2940d0c7a3a54194828f073a14fc2c692f48a7f00dc28f863d08f634bc84e90c3090e133c29f4d3f88de11a469e8d3f2339323e0428cad2b4a02d40e28c8f1b2f1ad4237967f0b1a0ca431792f4991f32b416d86b5010a02d405980210036323c1948283064e0aec05a81c5037a02cc02f80232c6e0a8c97586c90775323e08e80372b82080c6cb8f4d223e323a76ac6bf0d961c44767c5c50c613a5634786b71a5e492228fc63d0b5a1a4492442db854a0adc16d8cad023a3a2c80942db85720adc152811d010a025c656940d2b4a0b6c05980b50082017c0de851e9d1711bc35b83268a3f3a2c35b900d200e3fc479f84d32c290b6eae086b5064d0476042811d0a3e0b6c171921f1d290b6e0429383010a147c08e8e950946349c16d94af12220184a4c849f03864c7274ad40d1a4d147e042811d0ef6147c17182ef05e21abca0695a50d0e1a242ef86d10ee93a2e193832508d20a3a6d2cadb161e1e245854cad85ae021228fc085023a00dc6568da50d261a6c28f90c1090e21ac3f480a302f20b5c97b8f729b4b32b408e8085006e369428f848710d2236c32f87450e860b5c0598023053a0aec82c4da5806e32446c84cad854a0214651c2d7194302cc011829c84531d14745411d8ef60214114811d09461ad46d2867909c21624930853d1fae36e454ec4a7212914f66d984a7211d0476042877b0cf208a4930811d0a7919e635a8a9c8a7b14f4aae87430ef6021433c90af0af657347fd911d10ce448c8f8818f1e3e4144a0f8f688cf3071c2c495a503aa0b7c2b98571251e1dca29ec0371b2214f42da84cf1fcd047635a877b054a0adc08e95d12b7e19e43bb8e9504fa32846518cad19564baa651c693299d32866508ca325d53a5615282d7064914f63a18037012e11ec31e86931d1646ac46988d71036219429e848497171d7c5c54e8d8b6a584a114c085045236949308dbd9b62129c84642298ef6021435a8229153b0b8cad282f128ea2a743444229845200dc7f985b51b22429a6d2c6b50972478404a820909c1365e2318469040e4cb254ed3110daa1dd233cc2d72b4908a615c82b7054a021435a94471fa9047615291c90046491a042c085045219e408e8a9d2152365c6978d7c9b2f358425190b7094a3c84ac190969ac342dc2558dba9a5f16d42d6900c953b047411484a3010a1ad42708589153a185c8aa8c5fa20636ea54ec085045219e408e86b5094613842c48a9d18be36eca9480951d9a0a140a0820f0a0e) (ReplayFast.packedGroup 6 0x4af988d29b1300d46c448739dfa21ca806c1d101693cfe79f87e2a01707442b85009809254fa14dc2d705760ecc14d42db85ae0aec16d50078746059a7f8c4a727ad3f6e0178fda9fdb4e0c6c544818a5a05c49104223844612027f4c049099e552a7edc271259d3f469c388dc9b071d146c14fbba25a4b64ad847f38e861fca7d9c2b71af93e7e15d94c88c23172c34884a904e216bc30894e89f3b4b949644f898766067a7bbc84d07553dd64128658959f00d45674f7383424892459c80d11653dbe8bf889e9ebf046c13d4f118b5e2a0a0ddce4f1e2241cc0dd8f5487d316bc1f44ac395862a0411c8af69e9b0ae415b8fce9de700d40198ef291c3237c470886310e2121c00092669e9739542528e649e7f2194244432b8656067c0b04a8395fa2a0c2fb8b008a2314442d894849e7b567c0cc4f3b9e6e201c7f94f3985ae4f1279ac2b3209d14fe0de853e9e671b6c8e9948094af295c0514f2b8ebe27ea794d60b1dc53bf647286729657043c0ee4a57ac721f8a06fcb2b14ae037c5b543e9856e18f434888f88657059c0b083e907e20caa77dc7110e2a1afc36586369da308e44784ea785760a7274dc6c922b13a5629388f49d270e6c8c882149b2f010c9a44d83888e0f826bfc40101f108ae03f822b00ee00dc04f87e310ca14447fc4d7b89fa42923e8c04f25a908ae11587d09a8b068c74d94c697df2fbc0c1818f1f652fbe7c4818520ad240e21b821a84572fbc03b807f1206351428885b110d64d2c3f48d7b284e513c1154d7b9d2a3eca481cbef1afe01fc03b847b032e118c6bd803f027608540d090a51b063a4c9a589030b6213cc8958f3a9b0700dc03b90a508c6065c09d8215034205e41678d8310c243e49d6941f1ebd360e2f2964e9af7118c0cb8d7f054a01fc03b80371af64d2c04e85b10fbe1f8c6c990f90fb64bf26bdcd7f00fe01dc6c181791af605e403b9313283e3cea6c1cd7f00fe01dc6e093131ffd32a60119566994b4be443391230eb613f440380bd2c5a0684a7080e298ff016c25a849c98fb0dbc1ae814484af506412b837497df01dc82789d585663fe203fc07f0fa301dc3e8890b8b3242923e8c0771e39036e06d8484859f016c25a91ee84c705e486642378a561532117d18d2a5a087a07fc387008645ec054824701fd048601f812101f60cec1ba412f806e063cae580c78e8e47c203fc07f00ee031c6bf90b3007e01dc01b82850d6a12e43298ecd21263ea404f90a50fbe0614888934b28ae168c92840c780ee42cc03f8d7f046e1ad406a8077006e11ec04b8bdb23b6010c3ef87e328ee43e43ed886528e2121c1c385a3018e04bc09282cf27c6168c12f90f9008600dc23d80971ff2344c8528263045e13d43e282f709a2135c849934521710bde9c694cb0fa10b3e0c290a4825f31f41c3825f00863dfc63f8efb04c602ac05480ff8202108c8b040c7806e121c376838721e6010c06a807708f6025c0f28ff91a26343c8528263045e16ac27a87c501fe04bc400883d018e1f540d88179074a49f211bc0771b6d08c611382a2829f1d1c2a8407f80fe0acc6a2407f9b2e053c118807f00ee372c7688077059e4ddc9a5823720110b3e03b8185217d08c603b8db700fe0b3c12f8d7f04624dda167c0771b6e0bd403b807f0d6a35fc01b847b012e010c11893e3269602749bb85a30fc208dc17b8ca917de134480793451fd908c603b82f5030a370401b941f04621f7c3f190f921e61f6c4329471269e121c0968237195232947ff8f3b121606141674231806e513c04e816d1edd01fe6cb807f029f053c01f82a5050a1ad425c9595103e59ec195845d13a901fe03f814f80ee42ca03fcd7f0d6a01dc03f814f04be4ddc6db407f9afe507c03b807f1f6605e4799407f854a01dc2318ea71ece00dc04b81791b823ffc86284d700fd08aea0f8f32829f0a9403b958f1b064ddca4e934a80ff010c23d807f090e218443590f90fba02a4a38814f0456006203fc237046201fa77dc4d109ae3e7c9a28fba9df3068ca634ef5896e127274ac16d030a507c7b74e938a5a05e423d942712061f7c27990f326ea03d26cbc077209d363636685049af7507c6bd42f79952329417b8d929aff01dc7634d6f82f235ca6a2c0771ff12af626b85330366512a03fc043157a01d40a7959880ef01fc03b4ca387721dd469f4c8f81461f8c432911d1fed01de03b913e98cf00fc0479369012510761cf8144864b00dc997407780ee1ad425c807f083a01da16ec2dd064901fe03f92388c6b06548a4407f8c6a01fc89f49d98b0e138231ac07700fe1ad425c841d850a1384049841d0c69275602c82850c720aec923956706563d2c92784650d8e1ca231cc7150e2218e231ac8f70c6a2762359c37306c20512193c1d1016101fe03b938300fd079e3a1855080ff01fc19380370b5a121c43587e9056e02147bc934d2342351203fc6b3064e16b42f2814b00ee00dc243886b0fd2218487c82b7054a46dc9a6944f13aa05a425a8c9f00fe022449f81e7275a3fa203fc03f08a2319c010807f00b2015c98393e901e5319e01f91ad007e1144045813f026e0dd411382d30539114616a845106411ace15b86b28ca712d4a79441daad259e2193c077056e3fdc15286b509720a14195845d08ca0c9c4ec865313b50c9e8769678864b))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc86986c50dae1714a0e85e50c361ac436f8507136a0e245468b4516923b44592438993ca0e243c4844f10ba2164480884927421cdc58f49b5823a222e854906f09fa3c8236fc88b14d22a5c55c86df156d222e50289b51da228420a8d01b204a13f477f40cf896a016ca7380cf02a20dac1ad842b086e10c4264820f069e51bc04744c9896a016c24e82cf011a087400e858d0b12059c290819d0d8a1b4c1aa92ce82a3033c52994e704b212d40a882050402138404983170cfe0bca0a8c0cf14a60b3c28384b500b61274a73848b00ce0544049834f0b1a08442c484dd148e052ca8484c9111622e634188b8948f096414285d305e513262648add16162b9c5778b010f1a17f459344c989922bb45728aff144b18042419068899313244828a47216d241630390b691172bcc5878ae9144a2c1458983b787161bb41db47a986ce1b6c290434f89c2142c30e93c282a3539c12c8715096a016c24e82cf0272083c10690f52b8613842b98335066e49443d4840b0339033e52994e704b21c5425a805b093a0b3c2458067019e05440d0834f10fa460487a487d80b6024c10a8315072a0bcc87f828a87b7024c10a8315072a585a1a7c50706b610ac21c843114d60d3c10d8215078616342c484dd21a6414c3ab86c515821ca41ed84c9159a2c4c574837f076d13263c2878d15b90f6e56d8b0d0f062c3a067c0cf086e10c40b140cfab5a033c52982cf0a0e539c12c8715096a122c0f2806706ea43d41bb8093072a0e74140838f043e0bcc2c684dd0cc21a0ca1787571582222c2648adb149a2c3458783db08361e0c43e488b94962b5c5778af115e60f6c8b844c989922b745898a4f16220f6c3cc841b10fb151c44544c9932a0ede30384b10e3e21f4482415194a60b3c28394e70b9212d402d849d076e13240a890ff0cfe1a0c0a5967f09c254242c48a6b280a29bc5368a7914e229dc53a87850bf62c9e241908694d70d6c22984311aed0546a73825905e60d8c22983af02a20a82264d4e704b21c5425a805b093a54a423191a3099253acab390f501263d7c10a44c98d5e0b8427090f50b12501410a43b794a6539c25a83b72a52096416c94eb0bba1b4496943b7a9ce096438a84b500b646041db842b05e643d487f920501250edea7384b52302096438a805b02a24b4c15083b705e643d487f8093042a087c145858923210546a7382590e2a12d402d801f2ab2132404790f50c42187421b8a772cfe29d4535879f02a1294ea7382590e2a12d402d849d266e478497e81c30a421b5c36d90f5012648fc17685dc87ab00dc72e43d3829605a41508ba50eae0f4c5298ac507aa2c9c7148e151c852c9e5938b5b07a22cba593c3d907be2c9a562ce231c410f569eb8ac515b22c0c1ea8e4094a7052c7278e1727d24f5a1e9c14b0d1e0f4c8358e2d14a638aa1e9c03707a63f046488e5d9e7e028a1e9c0372032028c3ef87e321f2219424483d329be02bc8114ba5829605a434781e5077a065c1fa8dd9174a3fdc7168e5d221e40e272ecc91056e2b645828b0122e22c0a716d01f21060ac4a6f4ba582961a3c5d2906b1bfe38ae9eb85af29be3f0a6ffc2b705623f0a5d2cdff0b5a4f5c15b82b11f9a3f1c3a18ba49bff592c6f8c03725ba12226ecc14b1bca4fa49eb8e171bb237c47378e5d1bfe379c25288069bb337bc6ec926b1c3937c6155803d1c6238b46ed8df1094a329270bd06b1c560aac70b53e99c4641ac2d78e169c4716b42d88e22a7af2bf457085f5160137967278e7d1cda37f46f28c9124d520b641680aaa78b0c3c15e41bb849e0c3c152828b08be142c10f81a1032606ea9e1c3172c314d960c09364a75f01d407f934ea70f1fa49f55379831a510a06bc02d01ad4dd6ae78162a6d300dc23d80970a5a206c3ef92d8a45f18f434a922ea6931f8496c532f83a215ca938c58b24e11cc615895050fce1f9446d9123254e131cb3345b9a1d654122cac5950c921cc42dc532d8946508293ac02b0145167e12a859f0bbd40560d193ac9b1b02843f387e511b6448c5d9d2750cb91bd610983972a69189631286f494ab1c342c9960094a7294c15682a91f9d294e80a82b31f85294635f8d8c87931b6c363850487870f241e18a5514a20f045294a5587a20f1c52a4b5596aa4cb45a8878d17654cb63c587a316cd2d563cf879d0f0a2d52994c57b1cc10446087811101614c963be89cea63b04744fd53118c6245cc1ce935ea61f1d0c8d952fd816610dc05847378e6e0ea2972c4fd0a0e292a96cc179013925e6021954285fb26244bf82fd12f14b3e3aa840aa57b318c68c52a980c2127a0afc337067606f40c8815ea5331b1c36d83350676141407d5251866e0cec928528b86720ceca7b526d84da2a62928c1c102cd487e15f9636a41309ac64b51fb86720cdc99051d18ef21ee28dbc3390676465e041807d004d460619c8337054126de19b8335135626dc1e589cea2f32fcc1358caa98c70ce419b8c62a2bf4f0c3ef5159857e0a8a63ac18b18e9455619c833b007e4aa241cc83910bd0eae375873510ba216441d8849068e0eac06a814d0331454607a839101f5446688c8e1aa2931f7ca275143a382447a89fd3810fbd447e3e187bf0e461dac1ba509d8e7a46ca114c2b90451415e43d887ea0270604725500fa24a154277ec51f2c92) (ReplayFast.packedGroup 6 0x136c36686a70eee1874328818b09fa2542328cf191e2a3bdc78e86511e3d1b36883814b0d991b861e9861a8dbf141c26d86b506265a1c883814b01061494366906b1fba41a415b8f108a23141c26d868f057e144435891070296149436d8e491cca3d2c54d46db82961b3480d8fdd237a41a2366c36b09921aec25290931e2a3ecc7f346bb9fee3c6c7d990b289932a6c2648b6a8a4b41948518d5f1535144604180d381a642348128ec11fe64bfc99f40d38a2242b483380d31fe9144628385270a4a144481590bb20d63c74154857b031635eca5545259dee3ff47ee84fd0af6277a288c2b701a63c34837818b24f21d0cad340d3856e16d46be8f151e423bfc74492bf28d2234a041ce631c9239ac7308de11cce386c29393290e8613f46b1407d8376050409d868f057e097c03e824f062e020c8db93c30d621a9c06982f3085610dc21c821b0ae605a4288861d0a4a398c6e88e691cc2399c70d852709aa02649dd4651899e149c9dd461d8a0e40bc0a89025204e40b42bd8b8a8a4b5964a6f45118d1e392480d83d329bd0f0e15482b11ffd034e0a08139027650dc8f092fd1d724bac10082071d360d543aa86cd01a6009c14a829908220f0c65f41bb89b6024c127831706a606ec14386b10d4e0bcc99b91e100aa47bc0e1808d00520edc1ba8cb3192e33f46268d11199e302415484f18b6a35f21dbcc9b19a632dc68e8d151a0230346918d050b6a0aa47eb8d908377136c0499559019e06ec34083b723de00fc010805500ae4f0c288838f0ade45f407c43b789b6024c0dd86ab0d02033c278861d06be0e541c7850b0a4a068499b81c1076d0f4e6ff906a876f087c0ce8093062e05a4316910704be556434782bf07a60edc7248df91cc237847a58806876f052c283825f057e1944a6f815120363f245758b91076e2daa328d4df20550f4e0b482a507a63764b2c81508c3b4f0c04945a18db6148a278c4db012606ec34095590ade13c4288c35327860d7c1ca850b043e078c0ae8193278a0a82278c2ed0375106e57a93d715fa5244570436b992259320ddc0cf220e0d4c26d8093062e093c12f95590d720bcc99b943723c201548f781c30a4a06840468507003a00a427893c302960d841ac8395073a0e3c2d0821f02d206748e087bd25e20a84152861b03761874288836b1abe3d2c27e83d50bd62e520ddc2a51fee379485981bb0835144630e8f3b0b6214445b580dd1469187678a8f1f1bc2591c78e461b9c923c3483290671d2a3d3a1b5c2a502960dac1db81bb0bea12943008a3d165a037478641bb8376428c264c4fd1e350ede152814b0a0e0edc7fb81bb1bca42cc20dc5b507a90ede2fa860117190dae848908d1e2a417472a86011af90d4e21584370439033e02d94e7096a127412c8a5306a6138433f80cf062e187417983b708560daa067d4e7096a0d4c270867f019e0a94529825900b612740478093003e0edca9482f308620a821dbc67f04b21c54a0e91d30dae43d4a2890d286a7033c52994e704b21c5425a805b093a0b3c2c6858909ba0d4c1db82110856186a1dbd4e7096a016c24e858d0b1222e4167871504b2033c26e83530126294c283848b00ce0dac523814b2a120edc26486510d76106c4458601171d106e283841a8d77141c2fd860711162daa328c50712061aec5ba865121750ede0a58507076e1b84481878d16922d0436f8b5892072e5c5dd8b79090621f67248737a0d61bd615b8fdc8dc3141c5e18bcb173e2e0436fc651090641aa1dbc3b70f121e7c5df8b9b144a2df21dbc3b70f0a2d1c59f8a2516ad0ede5ae8b6314662d0c1db8b4c8d77141c2fe888b172113267fb8e81056e432a20dc88b16d90dae06782a506d60d6c21b8431099208521a9c2a50282083c37a95c321a610e421886c50da61ca43aa840f06a60f0c8298389ab260e248a689b514590e263c2878d0efe2d921a7c6d721a5033e52994e704b212d4067838901260c3c20d84e1069e19fc21b82f28837033c25a838901260c3c15e8a5329ce096402d849d059e16342c484dd0836114c108861b841621f220dc7a901260c3c15e83bd052e016c046801d04b20794033861b080e1004102841b06b6104c21c82eb051655e42f286210dbe28a435d8903089e216442486e10e6e0ea439a8bce8dc3141c52746bb936a1aec227885d10b2240442493a10e361cdc3708b20936b1e7c3c489b48dbf1b7c4df8a2d16c61e445b449bf8a0e222c5a58b470a0e222c5a2864f21751b7e2838b5f16922d9c5b2877f1115106e049825905e6291c330868302965424145837708361b7c5af8b67166a2d943bf84208dbf1b7c4df8a2d8f0a1df45b049bf884242dc598860716651b7e5b18b6916861e44482441b80ce1b7c20d86bb0f3e26d63ca8bcc8d7726d420a844f10ba2164480884907521aec38e49b5945a457453d441b88361e24227842110b2244ca0589be8dbf542428389b5149a1b7c2108a4f91162cea526cbcb170217f45e149b5a16e240e50886df8f1a453230dc21502ca3a4c21b95a08713033c52994e704b21c5425a805b093a0b3c09c81410712186c2c685890dea570c86984310d8a1b4c1aa8755081a0b5415e461b84b2138433f831305e610ac481438984b20794100820f041a13841a7867f06260bcc15e8413087210c41de84070802)) (q (ReplayFast.packedGroup 6 0x24c01080f5086e03cc528838f249d0f6e1ed9025205e409c77f87430a4e1b821edc3db0a4a1fb21edca2507b6062c93c89bf0fce236c51443db9d1243f478a435380fa13642c6813b23de00fc10a83db0042463a0f1c6f5060e00dc03e85890b1a15e406782bf02d2081405191e10fce1f7c3f288db21f2448c0f18903144a28a44df854d032e06443a1835283c751cc84941bb8dea0c1c03e85890b1a06ec85290bb215a04bc293904f03c608140cb819323c2519a0f1c07d0b1a42ec37a8307214a1624856812f209e344468a84d903c604ec8f7803f0042016402b80f5260e0dd489e8a45085610c420741e3945a3c720ddc6f500fa136426e81bb012604ec107821303c6267c4c983eb860625da0f1c507204a054477f818b149506ee37a8307006e01f426e85890b1a033c48181bb0eae078a1a9d0a920a65a047b541e3812e267ca5e89a30d3e19143ef90972162553485441bb849e240c37a830700fa136426e85890b1a033c15f942f083646040f186210856084c22f82f32ab251d4150924f06a60fac8f781bb0c32267c4d1864f1339188612782bf136a18840dd828706a60a84aac820f1aed0d4e1d783490d0a0bca0ddd50903760d4c4cf89a10d3e2412310c5070c4254240dd8a8b06a6222c24189968c43188430c888b0b6a3fd477b8f3726763a820f1c41b285e093c37a830700fa136426e85890b1a10dc10282090416078c8c882f32ab2015c15091ef06920a2c34286210c32222c2da8ff31dee28b60c592e49117141c5808aeb15fe2b643cf888a8837093c37a8307006e01f426c85890b1a033c8f0805525fa070c176820504164e148d183b7233a48fc1ce814b06d60a4c20d4a29898e149c95390b0937f028c3ef87e521f2448c4df8a25a11a43f476049bf8a9615343a1888a936b04ec0cb821492071bd4183807d0b1216342bc9025205e409c2938743025e573437090171e86507c77f46f5860e033c15286df0dea22e615887ab856e3f1237ad65120551b7e9c19529010a034e069822a860f41ac72486f5060e406c03e858d20de41ac83287430b12419c29386df20d21a6c6678e4919a61364a8484dd0af21b84786813b23de024c02b9259061e0a048ab8da48dc3062c8939278860f392436f82bf060e41aa36fd06b0dbe01f426c85890b1a41bc8338e4920ca149c26686e120363b3404a9383050a54a4786820f04123ad430e82a502c24cec7a746e1812e1d0c6678cd308fa0afc158869f27e241b4370948901251b8612f910f1fb91b7e067905c8db7063c56746c1806a027a292c7e12979142e29186d70bbd1326a78926501010226057945f1d75020634885cb0c7a133c33b407d80fa138425c84a3019e02049c180891c9239547308e671ba2399428585270a5a398c2648df88a174e0c6e8804f09a202649ec82d91cd113268a581c11bc215c497c850d10c2444475d4089a70608ac8358eb520d2419482e80890a4e14b48338f4f2296070478685710a1a3aec43787e124f20a9415c942f207d02269c18eb5009e134404b93d905b241b2040c07d09c212e425180cf057e0204814901b205638bc810902508f600dc04b959710c243e488880891d5a02bc75d81a10a1a15c481385270366155c7a1929102a23bfc0c5943a81134cdc81385272c220bb4816408180fa138425c84a3010202247338e491cca16b434e814b2916386a044c2bf01110d4e15883531d6a417478692ff24f10d4e158955d11e63c6a044c52501120c1e8348fdd0d3a46f2044c2b106d623da040c07d09c212e425180cf057e02040438089049e46b41a9830705e651d436d948d0a16068436f84c90d811b7e70d8e491caa399c6e8911d230602ba36dc35f05151b0612f82bf291a0e5410f81690a4a1b04834869d29bd1b061b5934a8a4b5954835430780fa13840448353010e02048d6824f0972128c06782bf286e47840e181a109921494183906b214a42cc7b3803702f2295c7fc430789924cdc1838cd320d2186c1ba869d02963f741ca85af043e2bfc31bc19705790c1e12f8037060e428c7b28179191d0c1e01b869d0b5a121c434886b10661fa418380a3087a4f32292ce491caa399c7328efd05da39a2264d6591cce0aac70d43e99d7a129476241bba04a419473090a52146357caa840d3a1261294859407d8376050426d80cf00fa034c1f486b10d4e149439484c921b618da264c6d70da21322292c6c50d821326a4b86df0add0fa6069807d037604ec26d80cf07d2132489a85c10f561b14a4b856e8993052c8838507099214921f4c0cf220e01f40dd813b057e141c26d868f07d2392483286af0d56542436d46df8d0210e43b946cda1b6096436c83748d771bec8b285c48c3b0074010808e8a233f0480c40d380fa06ec0a081390276136c06782bf0a221c4430e950901061ca435a80d30d8e48a230ec50709b61ac435b86ab220e052c1f4836b0d9a1aec6f08e6509fa1872366d0251fe6428c6af926c8d77025c0a585070d7618740a884fd0ca118765b58aa10bf22e321f4d06b1c923c348328fdd20d241b40c583e88a2301f40dd813b0a0e136c06786df0a2250dc8f0805525fa0684100861d0d62441c0a5852509921b8472444c98296441c1b586cd1e96132230ec0830dc2187485090251e2e42947b082b12449187604180970a0e) (q (ReplayFast.packedGroup 6 0x2dd64c589870bd226125b9cc09196633a466784a5006e492a503c6af17b126de8ac80aa888b11144db49ed93ee27e43be89fa93b700dc8c28488891b276c503848d13d92dc625c814a931f1df44c749d793ae05125b4c42f0ee91ebe21787af08ed2bee01d927309fa55fa402ca671c12404c6ef416b900a2bec6fd8de302d638325b3cdf51c9605d46ef4b5d9cde392c2da8e1c95f72bec8b78dd695f706040b88dd494cf299c787817d1f21299e0c2818b1dc1039e01980e689e30adc2784a65894e01da1e1c3c31cde0aac70e4a6186e2571a4f3cf6d1eca05c40bc8e0e81e303c44f349ef9bc2467c73040e7831650ac9a080e68dc72544371895c92eb019c0a4496b92be25843be895c911f2a1c3018b048bbf1e4c3c08a648a8b17942ef85fc81e305a42a280f08ab335d46a881771b451556447855912ea15544b545598aae15644f74a5f8f0e299a52eca5d14be1df45304a9b83163c124f5cac51c9d275e0a4896d84f6319a447c9fb13d6157c4b646078e221c4c3dc46058c0a411482746058e8e1d1483a46018f0e1e4c5e245fd8bea2a6a2fcc1891e1d17d62fa85eb0c0a180455845f58bfa17d42fc8aa88bfb2a943068bb88be317f444785f1176e181c5dc45f18bea17c45dd488f96ea2dc42f78b728bfb223c4eb85fd0c022f1a540ca810c062bea578cbc317821e045d14aaf955e43645dd8af117712bfe0c382b50e9a2bfa2a3c02b17b515162a3854513bd2d6e15c874d1b192d6602f80b093cf03c44aa854112a103c64af89e70a8627e2075c0f101d522a69c388a896af14741da86cc969b06049c74b498e8657225a1c74323e12d062d8827127712cfe02194e296771fd4aaa4b35a1f64d62599c03726624d62598d5b32695198e3318492965f00c499991da965b4fb40c29206964f06b41ed4a978b6a2a5a592c4fd28b12c8e01b818f26fd2c8601b8fd12c912c7e2558076819f05d4067476b8ed610dc2b94b1d922237b40584243aa223cbca918e90847b00bc03840078486001c11e4b138b6a16bc8394b118a5a026c7f44b0fa37e41a2577caef1f252c368f288d517652c2e7be8aef1f6d15fe2c0857f21412bfe88e8aff10ce131c8f14aff807a3a3257ac6d70d861412579d41106512bc62f98aa8955f2bc45798aa70bd22aba579c6030bee2eda578c6090bde17ec5524aefa3723dfc2d88f9490730de441c4aed9a4e41a2575c60515d308e47fb4ae780624a92572c27126ed2b8601592d128ad26fe26a8185137d2b6e0b690cd0fbe526a56bc1a502da45b4a4d4ac18a4e108caf14ab9a65643c456f48b3a59222ccac24ab7812e149c26a9422952f0adc1ea4a8d89fa5592276c4ed02c92a2e96c8179295129eea3887d910c64b5a474c3490545232e46588e894f3432c69790868d071a0c8984a77866a0e3c1ba4a7588724bca538c41f22a50f7e2be904887a30f44646904e87a31d1491343cf87be0f3c58e41df8dca077c9d043c187820f641e88b2294df09ac13b8ff694db06140be8f0894d7129477e445185761142534c6a726890b9e23e964083530b9caf2410b8352042a48ac4d71229295e06593948def05f463a44ef806e3bca275c6f709d5045e08b84ee846700e41194a538b664a52527c03d230d293604d91ca949700b49cc4a47899e4f6251ad3490fd928ce3ef9424945b12941154a2984d600ac99f90e90fc60034a894a25a2d650924dfd3a929c61f7c9fd4929837a2442482c04f0ece1a2434282bf0b9245da481c2bf24ad238e87d93ec911712ccaa046f585de0bc497546df8b0e412a366c05b11c51aee31e84d32b0d108e23e9610876b074c1da95a2836b00bc13580748247108c1c38247024606d2350d1c905de4fba328c63d276a4422325c6d70b7d18de31e94608c431a5c16491bc8c331a84aeb4525894e547220dc2b70d2618f4987440f8d36282a206c8612222562a1edc4d7274d0d4e255923c860f0aecabd42158972078e358967e83771d0c06fc74d20a5033e01d8ca4815f007495b4083810602bc5a68799174102be3bf878d1695020e5cc8b470f062e6a03ec30700fa136426e85890b1a15e406780df1812303472a8e611cce39ac7318743099a149c0dd8e2f0d3e020c05781e3027647bc01f8093004203cc1c7924f085610dc10a41e39cc211ec2838de109fa24a4576854927ce192c451886524e502be041807d0b1a037c7358e67037638bc73087430b12398c0678e55060e136415f8169041e08148f8955923c2229c44f8dd110aa43e404c80af2a9a06cc1508df907460644a178de11c7a4aeca6e408380fa163406f81bb0b12020c1a98637010506ee03e858d01be39ac18384d909ba033c0f19529012a083c0dd41e39cce3d2c73285ad0d36052c5b941bb81be01f42c4858d06a6020a06fc30700fa13642c480cf0dea037c9c180850dbe4294856830f0a4e024c30e813b041e08240b0946681bf1bd4183807d0b1215e40dd81e306a6037c85290ad1e3a149c1dbc4fd031620a493c40df8376078c1a985070dea0c1c01b807d09b213742c4858d0af2033c15f83db23c2015497e81c30412082c04982bd049e0a5c1768903076e103c20686bb08360a1c1b585251e2e357c06f4525812e35f4328441b849e0a2c36690ed0c61103e19a838f23390d4e03e84d9027647bc01f929906a6) (ReplayFast.packedGroup 6 0x16f43608cdf23a61a44a738bb70b96331a2dec6d90d8e1714659831f0cc20a3c1ac836709720a14b3985bd09c2024c394858d2a1916f614786d906ca12e414286532ab5111663186d50d8e1d646968cc50e9a280a18fd2bd19650c3e1879636863343ec4bc431798c6306a189c4b91fd50bce3a1902e851f0a3c1529180851f0a3c18c82f3088a1b6436a86c706c60d6419a86b50d6e474c69c8d410ee61c9c18f85f700c2503424f8317062616f4251866f0d9e17a4541431f85e61ad41ac86c70d6e1c9c1b186d5088a1dcc1478d411a72474c18c938317e2281c36c84a90b9619bc18f831d0b7e329c2fe827109be2a3c5598789156119be5718b09160e137c3c38af88bef0a3c67943dd805646ca147c2f30d6a34241b186d5088a0bcc35b877306320a3c189940d063a0c7c8e98a0727060f745ee86d90d8e16fc64a85af04e217dc552866f15590f761798319140e4e0c64b861117c10a3e36c86c70b7e0d6436382f30d6e1c9c18c844523a64e0c1b28335051e1b3c1ee8d3d1e2232ba367cb01150a2b2458385ed15d10f76179831927060d941ac8335051e0d8c36a84450d6e1dcc1ee8b05159a2a1c4478ae887bb0bcc18c938306ca0d6414786c70d6e1c9c22291d3140e18f4347875f0efa1e1c1ee8b8d0d9e17f426f8a808d9f0cdc19a8ff7182a34dc0178ac3235648c42c489e687bb1b1c36a875516050c6650382f3088a1b6436a86c706c60d641ee86b50d6e474c3b9872729ce1bdc2df87bd0d9e1b0457e8b05160219bc3c48abb06322b623decd3919e63064516906a8def0bcc19c833706260a8a367cd3d19f229ac67246c1a8d61b3a2fbc3590d8e1c9c5448b1516322c6c58b87890bee34f22fac90f23b51526255822a87bb0bcc35a8a070d1e0f742a4906b17e2329c61d93131831152617986b506b211148e986c70d6e1c9c36c85bf0d1e281c2fa83dd86ca0d8c1ac83671a72337c5f68c1507ba3fda246c53908450bce68882f3088a123435891d30a921bdc954928b0d82128c0148c691906147c63d46f7891a1ac42228d190c7a2dcc68446c186ce0184a578f328a93111435891d31966152460d8c150c7a1b0460194e717a24ef45ff46c1982a29ac5ff4549888a13742a48d2d1966111435891d305e61a3c363835906ce18f4360928b00c2128401480b301623ccc395856d297a46cc15f87e70e7a20cc37b46c199ae34a45358cee8a93137465984450d620bcc34795050fce20cc46d87df0a92128c3608d3b2aa2338a360d1d30d8e0d641b386370e7a1b0403084a1281a2444799872b0ada0afc37bd1eb0f791b0631e80970d824f4c64a85cb084614e44f946c18c7a025c19b8cf1084655342968d37246231722a4d5050fce236c0c291d306720cdc95482a3057e152488486c10d9f324466f46c191ca236cb248081198d152669d8cf726ae338a246ccb305e611143478c09091a347c1ac836308ee1b543b986d906ca1b04225873113a215243f388332b120afc8f4940d0bc6272454846c186c60d941ac86cf066a320c36087e710d2476c5ea8c6918ca00dc9d880a309e605a437b812118791b0631e88db18ca576463445498d823272246cd1f05e6302436a844519661b1c578857909be16243aa87a92932123467e87a92932025c1b2836306b21b3c19a87431a3218dc46988d911ba448c3f49279171615242a6842309e605a45ee812118912e2e296852717d650dc62d448d86ca1b642f187a923321f9c46d8cfd2cde1d0c2468cf695e358dc60484451a320afc17983630daa11143b98cb30d1e18f457888df24b647146928c6119b92bc631e87e111aa476c953807d17cd272633789c88c03180457849fd805627f404f4b75a3b643ac8844a9197e600ac04f87e7106645e41864a07888a3462394c6c706b21ca2179c36506c611141799636905b0b2426b882c93fb330cb2149b7880e087a33fc2bd25a517d6a3589fd133a280418e85f716e911163578cb30d5e1a9c1b2835905161a3c35386ab140e0d6436387270db216fc2228ff717f22e7c2fa867f2c6d111634786a70d5626dc50383590d5e0d8c222847706720cdc5488b9b0fce20cc5c58d3d18f64564ac44b8b86720cdc8ac91bc95231b1c36c85bf183e30549f48bf704da112c5484445940e11145c58b97182a09b45fc4b9797361f9c46d8b96973f3fdc4798c92973752f4360803719252e5e5cb8d291fee4e7c66f4b9784da51ac95f8c9c971734f41368cae888b11146048b8b0fce4f2c3608c4097170ce419b883322b20c22222c6d50d8e0d8c1ac8335067600fc09d80f302d2065c3aa84731716307c2228bfc97170ce419b915929bd281e60c8d39243e46f465349b78d5647ec353868f136e281c60c8d3917e2487c87b4a0786b20d941b183671716281c5f68bd1243e46f45eb4a0786720cdc5cb8c39140e2fd25cbc339066e2e6c60a91990fce1f7c46d90f9172e19625cdc04306720cdc13b9159105a0c2425f93d5105d2e56aee830897172e545c58b8d86ca0d8c1ac836717da16bc5eb4b8b86720cdc5c58c1523321f9c3ef88db21f22e345cbc4bf22b245ea5cacc390b5e309a5c6cb8b1a7a4a9c6944b8b8b5e0ce419b8bf9140f456487b49b78d5e1a9c8fd868f185632ec65c8bfb140e010c8ed87df21f226dc9e98c88936f0ce419b84bf136d)))) (q (q (ReplayFast.packedGroup 6 0xac0188e0897f3063c9224333832254e2198c33106661f125fbc1b309aa05e49a94bf59072523a47fc52d11fd2fce018848892031e0c3c48a0e908b143c422471b809e134495c800526a9096e480871a84ab095412d802691df10e412b488f8706223c47749ff93fe180c504426f84de205a5f8c3b3032656a41514bed84e23f121f6c2a307da0a725f5c7690d112f9e34e922c921f0ad44874b3f830a2cfa5f0cfa9215a06b47634bdd97ba42fc819869721892f765ee90310d2240d25eec6950d3a43025edcd7b1e392f667d481271e392f5e34e869520b52f561648bcf806e4ce25e6d3b1228a57625e3c4070ead2f161578fa89787406cafc902a842716c42da903882a7084c0a94bc1806e4dfa565d04f0a2251f456547358e221c4c3dd43a98e6a10541e283a891330e0420a83c511310e2e0b6838a888b00c4a514279870209e21ecc6ad08890f3e1ec83ce974b00cc5d24bbf806e121a3fec39f0ff919be1cb866e8f5f0e643d745dd8de6177217bc33305ed0eae1e583aa977735c488f490589a224125dcc13d2c5d294e31e8a52976f00ccb224bb388f64f8a5d6c02d2ad92e9615c8fee8cf31c4433c453189a614c208cd5ab02312e8e0c395d497430a9c9b54b9f83663cba5cdc56903b92e5e46388c08c4f189c0a54b8d8de61ce43aa4b8b82f241ca1e9c3d31c2d2d9e2bb8b668a131bf428443ef88060fba5b9c1791e8d2cfe0d69352966b14b42114b33809e2cca3f5c02b0fd52c6ea1a8cc32485182e305952096330a94adf4b17a5360ac487d91da960b18f4648924894f700dc15692c5013d0e2e009800d21e643e4582413184e212ac53d4105820a0e2c098871c962b016c77a4b139fee0adc15a8e40959f0624567476185b21d82584c1930382058a066c0f7019a03ca583c19b01ed2c160d19518960713f402192e29587013cac5457782e63b5c787417f958615dc0c1818702fe378a580c4fd289a49ca57cc52703164b6a3dbd5630a9d17f6a2092728bbb1edc2fe43eb87d6267a1b4c3690ed21772578d0bf20e64e2c860482d85da2ba2000c695056220b4164800121dd0ebe17582a3053a0ebc15e4ae7966a4682558c39b15612b6621e868f06060bf2561cedf0aee375c0c68e0c94db376c0c08e308aef15dc5368ac31c7d15de76f8e0688570e5c21585f706ea044c2bb48cb885a10ac05a488f8202106620c883c862b0c5444748998f320c0c22646698bce19a2239c317202d04361cd810d232e051a18dc395063611ca334c6692a66232c351451795b22b9a1abc70f06ae226428b49ef93de29ae0b98a6a95d34db405b4ae786fa4502571c02505452b66a97883687ef4ecca07438d871a0fdc2394acd8e2a09641ba4ac98d0a09643444ac38302061c6ee4abb806a0acc04f414f8b02053a559d07516263f7a4f5d3e913d51d861518ea721be1d82558c24f0bed2a9601b94bc95230d2c92e4a8f97562eb43ca8b4e951343e431e881b001e444a439c75f09a6172c4399008950f129c115449b8e2e1c5424d4a85a4be0d4a541d4bd21f6444a540c11f14530aa4514417382e6062c7b04a6b9e2e05e476c41e186be0d6c0f04a079afe03d24f9c42908560a8a1bfc33d000d077e1bf81de9393219c891886911b606343a6854f098e195a4ddc5270e864d1a13cc24705f209e22b0c5270d9d0f7e3a191af16850c5e18b904b209e40fc71e8077094602147c28cbf197a41241ef8185289e149c3ef87e521f222148918b4320a6158475893831b422c7c253904d208e3d5c34584d320a1158626a9555035a15846d093ad0a1a31fc8234317a09e40fc71e8077094641244e48da1163e129c82690470d6a0c5c4458eb1137641442e995fb2565272681f8e3d209e02147c2807709464124a2787e522461f9c46d818527063ac44dd90510d5e13842c390530eae599c1e893a3098e282c241869b0cba41341528ac7248d26ee81f904f010a3e14a2787e711b61fa40c2809708f618f41888fd30b6a0adc3818a968dd718f437549b18562442446988dd21f21fa48898001297925e62b282bf0eba1a2225bc05b096e0242487c2ab202d1be6155826b0df1223e1ca824f051122262e589f290730aa47bc46e7895616622cac6e70b291ef697e81dc8e53010c573472780ca176c24f46f98d2a53d237bc74d1d3d1bae34893d28db3129403b46d58e9a4b6a367c09925191b1e4a3895b0606253a360c7a7280119be10394868bfb0e643934437886e4b1a2fbc4372be90d5637c839306a916fe142967a80b316fc02c80572c4916fe046808f04fe43d2222c46f24e10efe667830f861e34421b1c4a700fd0ce62538492866f143459f4317922252642b484e0861f460436c86c70b8a0c3c1528cb3066e00c419c8c150956147c18b4339963e342219bc31f17c10c4631e84d711110c3e18f8cb3061e30245f08077094e33a2187ccb3061e0a3c152831f19661b54363836506c60d6419c8367066e0cd453485bf0eb2498415182bf062211142fb85b513fe26ec4d889c714061a4c37583bf10722ff49a18cc08bef2fe45eb8c2723b6135c4874445888a16d465545bf857632ca2dec16b12b50c7e2df831f0cc232cc9c186d90d8e16f42e191d329ce34242fe86c10bed17f660c8a2d19e517de147869113fd16fe670831f0cc20a3c36c86c70b8a) (ReplayFast.packedGroup 6 0x64c23182bb0766350c20486ff07721d52461c17f1185350e0c995da9a831d7469f4b7985722de269ec695245e0b2446e883524312d5e3a685b527622d5c43484c72bc12d5ea2093b0962b2d5c58a4429885210b4ad14d3b84da16bcaef4d39a362131c5bc4d3780022e7a414c52d02f220a4a1343b9a85a0ee261dd23f187534be15889da9a5b0ac4000809e9a5343ec1ed4427992242921a0c2af068209b42d7842680031f9c00087de9a4b062c9bd4d1f855a48ac05048038b5e4afa37ed4b724e517f60c5874324f22edc3f284c7297d1426136800686fb16b42fe41338a121bf475f40e58a5a02f496492690a9e038c0728a7106fa2134401813299f335c48a14cf78b6a3f9a10cc1c1043133ce22f845306e932e60bc83cd000a32e2678c58b19c933be23d94270a5a1fa41884ce588ce300a671c1c119c3064c10d4c7b8b5a2f0259ec69d0b5a2cf2601c13b18f52dce2688c029537524c8f3491b806a246a2fcca9b0bf2410254dc18f153505de5b9904102ee3d425b9c18f16e5294e52991d099bf457c0504cbba526197263dc197043d31a67c18d99024e3bfa5e6c69128052f2e0938f0c976700ac6c440019066239487c800097630bb4b0e9202975f3e3ca298f4e973f0ac49e540a9973e02a25d5c85b074d2df631e8bcc85f727f417d8bce914b4de445292f88feb11ec3fa929a964f11ec3fa8b26815b1fb40564a538f8610bc3dc455d8aba294a367c4d516f919263ef87e50d9e448c324954896fb00ac65d45bd833216f22aec9150aba0f6a5bdd38516391a0e34187ba96f3063ca698bf88c971b143254b6f8c7a44fa5b2c527030a15f4a554b6394ee03e207ec11f01f928a601594b2921f049c51441e183c2521a37bc90f0ded2d5683d85af1fc1209664896288cef0ac413693f8884f589c412800680030ac434a863d0592135c4d880012226245486783db2a0619dc12485cf0096109c9774b538b6613d43208a5496a3049c49e47f58fea0c4259ec037056255f4a5e4ad99f0240040c28e24959f0afc9b843198632476a4d4c341159e439c00347478e8e2cf24d3cabb224a031a1e7cb55079e269c3d0878f1795269e1e78b5516c61e1c5af41638326058a17ec2fd13522b644d349a993960be44d4477d96f22df43be8b7a969f2d3c5318a090f0e28325a7c9fb13ee1e144fa473f8a561cfa280c2ad0a011d1615787448c4705c43114b41aa6e31ea171c68d05c52c2e6348f8a8a2f47ec28b436f86ca0dba544c0971765181e30391fc94a7026454448218e1e2082416c70d14a518163bd86048a2f1a3441643cb8796145a188c099062129862558b408c0315e4300436f86de2982577cb0b15dd2c3e6488b0e841f083c04949a785f6269a59ec18f25b52cde5b78b3d0f122772594cf291f1d297e52f8b290f321e7c5074b29939a1e444e747a38f2e1e8a508c031007600dc6a34a05938e28043c48a04823b488c08e931d0f422842547ca09141a1df45054a638f3a1e2c50846098c12298c3cf878d1421298e50487891419297e5058a090f2a272a3d1c79d0f462d9252eca8f14ba2ec43cf8b5294bb1e643cb879116a12406ac98901264a27324c7c98d131e262a4ffc0372b89177e52e85df14be298a38bc7172b7518264e589cd0f0a27422fdc5fb13fe18242ff8a0095a71d9c2c587c0879f2d545d78bab0f122d3a1e3c3c115a60f3c59483c7166d0f0621e83c115a52e862d88ba099bb06045794cc7824e3c2a662c12700864d92447c1eb111d330621d9400997f065cabb4cbd80862fda5d1c7471746111c0d0900707c132ee0218b3e8f7b1ef40584ba1974249ca65cc00b26a532ce01f8c8e995f00d41ea824109e6486a579d273114a152a2fec4fd0bf91166170876908b22bca39dc5b1178102561428ac7012a494c31c8139028243d416e873a8c4713440278622995743d404a4ba1a22e2e825cfc1ad173d329e0198d788e7f160439f854c9003551440088c7226623049b74333837a0cca280c18f29b913e627c850111193296225858103f9188e0d18622992b12942cc4c8f8196009a646cbdb20d517ee4c489850bf6262a644ce611c9213f46f04c838ece161c2b94c7b9ad2063c6b645599ae605e42ac45e3831e40fa12ac2550bc51d163a2921698eb06140be8f2498d306140c1905891573b040c78eb084eb09d4224830c8bab17544554c658a5a5882631cd9527063aaa630d04b1d0e452c7474ae995d23b0262ed41127b9316e3878496989359c40b94c41a50a1a1a574d3831b6109f613e828315d130f615b8f348cc711f440d91110cc530eea46924f220930e67c48166818f063c0634c03809e43e488880ab18064eb2098c0310261131602784c49857218497c48ab8d5a4fda44bc1271bc117367f68ea0849b093445588970b99306e60d902f088e405a586c2b50e9a061c5864ae395c6059a3a7c44b0e9d123e386870f091d309e3a389f8983f049c78b414f830e053a60dc443247530669b08ba2982b026c9e749f385c227cc1944c0383420afc944448da36612343ef4bfd82f23cba461c19f12b51cee92790e48d43547443044c591864c1211fc6ad1a85005e00b84c51eea08fa2a5c4fd0a95188e961927c85c70b8c05a91c900462ad4151805d0d52434469f862306521cec0e886a116d12ba69be8ae897f7)) (q (ReplayFast.packedGroup 6 0x20943558f208cfb32440a58e23056e35f4851902504da1a744c28825240a0a2c355867d073a28148544e239f8a3fcc27e8d2e9c43504c0a585071c422f6c1b589e09c43021425a86af18fe1434a098d431e2e3b8c78d89bf1e3220944b8869b1e41350e64880851a860adc0a58d7d1f4605f44ab819f060e06626a1cff326863bda655cd4f1c92399c6f09413029632ac6488e2f1cca386c730870b0a0e1a749398b8f10d21aac46d859f1cd532aea0986af0a0e32440a58e651c3639843858cab171e38f434d8d431cd532fe3a18b3c8ecb1a7c2fe464d8a4e11ec2d6837d1afa49cc326856110c11d463a88764954316c41368aa097f316bc8214ad3875e006c0108cbf26bd200e3628ebe8f531d3415c826f23561f94263912317f1167e155880288df1a6c1ef4459a29e494a1ecc02b25b246647a0427b8fbe44443f08089264e515a08ac6af0b1213842378ad307b225c45aa4087806602f440592b10f8901f617a83bf0d5e1634b43846f08b201f46b8827b24f604e404382f5077e1abc2c6846f252e116403e827b0d0e167c08a4063896635dc36986c525661ea4a8f80630036008424d87270ba61a9c71092570c2e45cc34288ef0c0e46244b687589c431a9c2c68dec9c2f134470b4ad388de1a9430f8ad29c2f022499383389c271b1495a47c989661c9c2e986a714d21f243184e0d80fa1a1a04ac6af01293826355967e9c0f1a9c1894dfb842a142a6bfc6af096625a4b438616812b12e404a496d832e50ca089c03f096a31fc6bf811312d92c8e7e08b23202d32ee3a1869b0cad2b8e015874d197646c22e1c3b315c5166e37d859b0b8537b625986169bcb1d34b024d7f896a4b32563c185158d2d5635587670b0e4b2c2b9916902364a3a4b8c6ab0b0e25c42704a5799222d524b4c6a712d125c635587670b0e35fc342450b8d56142a450c17109022284652451b81960654ad693070a3525a625985d3256657ec270451b807e539c63f87150bb6146c52b837492c725c44b1830312d10e8609f8723050e0d2c23083a0920b1aac4824ac993be13744f1442b8ece2b2421546538b0e1d9c8fb966d0ae510ae35585870ece47dc51b85730bee10ac919456785b23a9c2cf912e85031abc25a8c7f0936194c270851d0ace0a0416e86889bc74d8c9d64dad83420caa285c7670b0e15cc2708ac9259612d4342811b0a1536463a687430dbd2b1e8b680a093e71abc25c8285158e3bec4f98c6698bb068c204881318b92e7e8929504964f12d402d8d9091cf0614536467b8a4e2c9a070c17d00660b2426b869505622e7c54188e70fc6002c33d87fb01c20cb469b48e791be239c47287e1106a50c49e480a093b31ac44ec4c3d859220e42fa48e391c64a6a50ccdbd1b59285e875953c854f43ec9ff417f987a0a9a032c5710a3a4344032837508d61c8cb3c8bba81bf067c0bf8757142e286434980de9bbb16d43f946df8dbe414a6edc235154137660b881a31ede579a6ebcc150fda4f6a228c45118cd1036027840c9b37412c8709080869f12d402d8c7f29ce194c1a7808c9af30b2431e8695122a196ca81830b2812462c3974d538c7a561a03fc5e500fe128caa040e582ea039207ec02f01f9157626b855c9a77019c6bc4c69855634ea447c101111d106e01a841a81531354054416f82de05fa5abc2b516ad0d0634e8340844f019c634406580ca089a171d1fb05c50dbe1ae836e9747061c5d14d478322086a35ec47b09ae026431e86bc820f041c3e24ae1806a1be457041bf837e01625f4cfc7203a40c49898d9a97cb59fc81746978d2e09b426b8099055616bc32880178012005a570c41b205d23866cd8dc117d22f9469648d1854a3a2a13dc07d04f51f063e08a750f8502263f6886f0111210e6a98e590c2239da336c47d09ae0264296817925b22b843ef90f9103619b48bd46bd90864ec2212c6bd07590a9e6a38d9284df0ae4051424788860a9c1824081979601c2029c30f17fd01462d8803d0b96133c31e869111c2014c04092d511a219cc4158425048e0144137434f869e43526eac4b91d992df634a8b7c9b4b36046d1cf9b094e3e3a6cacd4f1c92129c72a42cda1c65602029c8e10102133c34885cb0c7a19cc21292d5009e014c16648e18b5a23826c8d4eb1965097641c8f82844f089c12e453583464d4a169c7330a6909762eb82d304b92ad62998ab48b83118c14285c099570ad427e818d16ad09ee13d8328936f2d0c82946cb89fa3bda2e2c6bf0d9617149f247b19c2a384a356c2212879170622887b1195505be0b48a5702dd0f66356846307b22b4c4db87530b8131760d1965c936f317423183d90b1626da62ec6ad08de1d9c2c58c5c9b13075c17491388abb43e42ae407b8e7a01ea6c3c2bf23e935fe24c92ca9af30bd4537828d131135de2e992b328da14826bac02100824d9c0b04d29a936068c6944bb98552364a55ec0b100362ee20dad27f03f103f613581b501fa01e2385cde109fa398233dc70b0e1a19ea55ac0990c7a4c7c55e4761956a1d82352c7670d4a1a126b6c7fd0f8535a615c948e9ac70b7ca0a48ef8e2623ba6a8cde1229637e2653c2b9194d351e15c8d869a8711947594ce3837a4a0a3b2c7650f7d202615b82b91fa908662c582188dff118c67144098fc22024afb93ea877336d43758d8a8327) (q (ReplayFast.packedGroup 6 0x79c06b855b075917f615887648ab713f49fe8ff4875b035c85043418e5242aa0f3c0d71cc507360a18b5081af01f402180d715ce2adc0e681e7029e019c5f441e7963e02147d841cd81ae01f455b804315ce135435381cd204a0ac404385f51206156a0e6c0851f4506ce7c187291f4d053e39490a281af053c03e8e6101ae38bc3948e6481af399425580d6829f06cc03e8e610d4e30240a78e550ba612cc3938d771bda51b434291730d8a1b5c2c686070d823b3a0d9c07d1cc23314705414f894e547461540d7914a035c18b83071bf1035e0d98806810f00c4a5e87e30fb61f7c88890f90562010c04c84d1179e4eb424882c505820424018847b0662444415884a7261227f45979477091e035c13990d680fb01f46d5807d1b6e021c03e846e810f353c03ec14f20d601f41a0814f013207340f3905d19a23334786901b1f1e419423e804f00660ac40c594bd0fce1f7c3f2885521f2448c87e82bf058a1924837869f0bfa2edc5a184f709fe131c31f864120ce2204043884d1e9e0eb4b388745207d1926355967f094654722b3d30520cd079e0a78e48839b392482e8f0d2036013c8d08ae70fbe419c87c90fd20ca0afc39891f720dd025682591e70886379203ec14f20d60bd418f8341029e1abc0e690651f1e025403e906920de1a6c3a1856702962c3c3ab8bbc839b1abc0f28e49039a41748348f0d20ca013c38d8ae71e9e419c285906f0d360c1c46141cd83ca299c35782852cfa12e430e80930af2047c82e90651bc61c6c0d0832b1e9d053e1a081cd029e079c3248f151dfe3c747718aa505621f9c3ef87e30fca236c43291232b2e3c6c3538215062654747908f191e2e26ec24192be8c93079c3248f148cdf13540d6857d0a4e25e49e346499dfe3c741588b33179e3c6415f91f71e2e1cc479041e783ce170e78e80851dc5079e78a81e5014a08ac25186af006e13440278a2d26aa3c5c78d8ed9030a0a149a9861d1b59053e0e683410cde053c0f3909320423e6c158855b211e381c84885ad1afa42322adcaa508f642340c588f883cf079c7d4855b215a381c8528c952165156e8528c950b32149c85984a3164a1a9c61f41e78cde079c2ad8aa505622f3c3f182bf10ca565c2e18e071bf6428c85b84fd0ec9170e1588fa31e5247dc3b28fac8ab740947c18c951c0e40a20f3c66f0d422a941588bcf0fbe0afc87c93ad0342079c4f7818b03123e8c5f8904883cf1f8c43295970fbe43e49d687e52246444423d864903ce428c47c90aa83cf013c26886a70972085427085790d121a1c1a485c9092e156c85090b109fa079a2adc1a12676156c5928f610b86479a324c47b1f4a3ca47d186491be11a8623d902502a2409c0c586a091f313f432493428d434d0ca1586498a4e19220a7c341039a053c849817d211a13f454b8fe6829f07348d087e522461f7c87c81e5068219bc01b80a526aa43f49d682bf03421a845f08f670b86413c8fb90a51af6053c85d46a1a3421f7c87c90fd057e05f49ab86a111f240a48fb90a30e6242da47cc03726aa013c8d087e522461f7c87c817d0d4e23e427e8a972746194c7fe48f9a1f24eb40d090fd057e07947b091f50b86067c60d8475129d1a860be804f15ce428427e8a971fe919be052866f0d4228b48498825810a3e6a350c2f5063e1a8485980951f511a860428fa31e52062c54b8f788cdf0294115866f212646843f2912302fa1abc25184e10af2141c84684fd0aa24d0c3278ac88cdf46843f288150fbe43e40be86af014a08ac25184e10af228b487e82bf0b3e0a1485986af014a08ac25184e10af205f48d087e5102a1f7c87c90fd057e167c1428d428b3f024c194811f2cc507361a08de1039a00ec2838e611caa38bc733870b0d423d2c732848510d2218446d911128ae17243378e0b104a39ac2cf8e1a904b1aac706466f8e1600ec7a5848510ce448c72a8e61030219bc9d189051cd51a8635384b90d42382cb3f84e11cd615e434f8ac88d431a9c0278181169a398c20e927310c2219c87c912321fa4e8c15f91f51cd519be27e8825009e1a845a686ab1cea39ec2d685810cdd2096412857d1cb11a8627e804f169a39d42d684a50d4249ca337c18109fa49cc66e88670a4e448c9d18e7a8857013c26890f922224eb487e81a1057e31020e6c1cd05ea0c7c35785071cce382c385809500fa3d2c7328e6b0b5a1a6c5c78b7116d907366f08e611caa399c3858181039a3d2c97c93a510ce398c891850b274639aa0e6ce671cc20bd418f86af050a59f425c80930c3a15e40e684c719ba10762da8e1a839b047c2bc84d11cc21c2c606850703ca1abc04c929f1bb2398c6fc842b065639ac0e6856b0cde1074b3c8082904b395c72c8e5b0302149c2d68af28cfb110c3a683e089e3026429681a31f390d061a08dab068236dc655834108df35ac6c584f11b610d06655867d20d6504c0a5846f002f37fc277809920d23c3480d8fdd20ca2c3c136869d297a43a40c5834129be23e400b87df001a088481f82bf098e021c15183b31e9d11be63f850d096a504c35784e120d23c347ee9065161e0adc0c588251f1e5a1c7f5906f08de419a412c2b7031615e44df899d1b1a0aec6c8467d995619f4a09836b1e3a4d0c852467d9956388425a872729ce504c33e8eff1e363c5c59e869d0e86) (ReplayFast.packedGroup 6 0x507c02784d108e6060c15c826f26a61f9c3ef87e50342215487c91112246568c05583a30d5202543a683e103de2d6c69c85510cd2120ca2b40958ca642a203ec07d1f5201f406b909320d600dc02784d1215a2cfc852407d81ae025403e8f8f1f4a3e6c027840f1f062fd487d80a880fb029404a824301ae01f49d687ed0fc254549ff94251fb901f603e905c812b035c00b80951f1e3e947cd8fa309aa149c027840f1f060ac45fa8bcf0fbe1f8c15f90f9222221949d695971f4e1a9c34385c9092e507c2ab8b791f09103e6368f8f002e0294516822b1f4e129c4f98d80812b005c06b840f05ea0ac42b28325035a419c850944f179e06143f382bf10aa507c04a4565a0ba423c846866f0e621aac84b432599be4eb40c287ed064a4192207c0d7081e11cc0c182b901421f7c3f290f9224615940d694c5275a42322b2c017014a419c8478d03204e28b411590ab13e614f2207c0d7060e409c80d90211f8a0adc59940d79cce382c06b80a5081e38bc73085651bf2068c4508e6b0d56161c3b391f505d615cc0ec811b2595159672a804f09a2005ca0f8e3d055e110c3a681870aca0684ad183a307c2214442a885321f2229c46c80ab057e47dc735869f0b0249da2b2c04f09a24eb42b287ef1cd621c435585870ece4b2c9438684881f395470580d71cc2103c6fc90150a5a05c43f691e5244208fc735440f81ae39847058e49002e08fc1838e1b1cd638f420785811b2a2bfa2b2cc192759103e7308e3d0e9a1abc60489f31cca142c7358757081d035e7338e6301ae38bc7058e61035a480471e852709aa395402793590fe222bc2be85650fda235472480170cc2386c15585b5257e108431186c1a83e37e2287c50f098f099441640d79c16398c0d68e55275a382c0d684d50d5e1fc445780d71cc10f960e687270936547c8808ad284cf4fb43f291230fc61f6c3ef90f90fce215446d81850056010c15c874d15c612fc2639465299653b45bc854f03de07b41f280710de2099a262c179009e2fdc00284c48d53060c6c144e3a442131c65d448faaa2013c268803708f6026415894bd28ee23dc5e787df0dda169c16091110662123c75d945709c622c441688c92366206c399888c8d47513c5fa466f8cde452234dc74323ba4afa337c88521f219ba303cfc12c7d16560c28bfc888f4ff4476826b149d0eb69fe85b51916197427d84f50d4618fc32088ea84f71ec4565424d88f64a0206bc5270afa0eb2043c5952cb501f68478adb1eb9005e043906b010e3c34126808700fa035c223827b002e156e80d91990fbe0ac42c486a720ca181c82e91bb24ae156c83746078d4e10aa13dc5890d5e4194270942b0316128c13d905d096641a4248cae51fb9111e03e80d7049a021c0218f8f179646843ef90f921e641949ad86531e9e41bc398858120362cb42238307207d09360438f0d049a021c03e80430922419c72490652856062c3ef87e30fca43e43ed912326362d0c15f906f002e5a1c996927a892301f4016824d010e010c7c7906720d22f2caaa87ef0fb601c41388fdc849b021c786808700fa010c12690670d4e13547248ab91e9e4194a15818b0a4e1f7ca3290f92222068498d82bf24ae2fc4343905d207e17249578b78849b021c03e804301ae3e3c573906681af3924043c0871e3a035c043807d1cce42cc255890a81af021c78e86a7010e01f403380d71a22345485293430b32168c25194950ba6547c9888a6881af399c043c07d01ae021c12684911e361ca477f8b1f1bc112462c480310d4e37840428eff297a0ac43ef84911e2a46ec79092571e2e156e34f8743057e477c2fa4491894e5302126c08701ae01f46f0824d1e361ca458f8efe849b3784771824d1dfe25a478b8f150e62129c4828f20849b3784052822b094e549478a408781ae01f4043824d0ab6021424880850062010c81494bd0fbe43e485184fd0bfa194c85b455b80fa093404380d70086156c39484ab163e4c2c7c1455b80863e9c0be91a10fbe1f9487c91232146194c27e93a3216d124625588f3269a31247e0424d810e035c03e824d1cc213f42838e650e5216b471781150d5e39ac34d814b171d0936043807d00ce050c12684fd0a0e124425593971c1512465a88fa6849b021c03e8e65225a12ac43587dd1b2e3e8a0e6c6af09c1021e06b807d00860734043824d28561f7c3f290f92246194c4b4818b09fa425c2fe93a3104a4082126c1cd01ae01f44b4908d010f029425380870b3208ac81241e78b66169c0f341cd81ae01f403381cd0d4e09342c48e2f0a0e398438584911caa174c8dd8e6b0d0a1a7c3a1876d17321d5437d87c8849b035c03e85e50aa6198470589690499124625392f9298221820e6c0d700fa1aa473081cd0b1255046bf84a31caa4be443088632222385a0e6c4fd00ce141c0e68e0a82474eb487e934f024651c2126ce55094e134401881271b2e49543ec87d7034e218c87c9111090e121487e84910672169c12640d781ae3c6406b807d0062010c26a855b1bc21b0459f87650c0e3c0c9898ef08ecb2c7c0428ee88d833c8c58f87291e01181e3948f1a8ab7135406b807d0062010c353855b0c0e2cfc2e18eff297a0ac43ef85f5057e495c2928f148c0f035c78b455b81ae37821d6cd410ac9079e2a8854f0b0a14ac29488b681af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57f4a8a80231be21274279851d06ea11741a583232276527a10bc75707a2280a0e6c0a7006e07347c19027204a06142be85270cde4b6c35582f2839b0c3c053807d002e0294357822b2a4a34fca3a84a3042e090c0e695151465090e053801700fa0c3c3578d3f28ea029411584a3042e549418381cd08e61f7c6b442178d5e044c3b4858f09c1076601f8280839b029411584a321f206fc58f8fa72aaa42aa0dfcd811b62551c6d940a98966126c34589690d4e37b2053c07d002e029c17a80a9059e30246a787291cca1a9c2e984b31cc2018c35285891cd60f9434f87431c7a1d5c157923682630d046d941158366360206bcd730e523d92054c0a9014e01f47058d4f0e52399425989691cc24acc19b8e628153029c03e80a5282631fc7328e0b0b5a1a740548df9034639844508e6b0d56035c28e91f70ece161c17581d90ae5035e0ed814b14f902a603e8e0b2826399434e80170a36398471e8e151c361d34221826d2bbd029e23d807d002e0c3c05382cf1c5e39846a786af1afe399489685ad10d2218446d80a901ae0b6469f912f1c3617242ed88fb2b3a191c15d86ad14c1035e2b08cbb1cc6045473540a980fa35fc3578017181a0b3c8a58191019644bc22c85db194646242c693de814f0c3c0538e2f1a9e01f4a928e650262386a053ce2f00fa016c38b84b5002e00fc357828102260b8427086890ed2163a04ac09909aa2cec126407d815241ac04a80a901ae406c82e804f014e3d3c03e81bf1b56466490987df20d243e42ad8566837f025405480d720360ac482e84d1014e3d3c00b807d027641940bc84c51972028483381a10fbe162410b8b730856065c340961c81af02a4835809501523f7401a80a71e9e01f483281790d5e44bc2e4905d056e028c3ef87e52222448ca2b84a3039a5a1c2bc8b4920dd02a606b9093037e025405480d708e106fe04a80a905ea035c03e80171a223454849832521661294b2940a98152035e04a80a701ae06fc1588aa50fce1f7c3f288db21f2448c1218f5d1b5e010c56f908f211a05e4296852511da3f9a292c6530d36425a121c095037e2a943f188650fbe43e406b80a700fa198402795970a4a4c14121858908561a3c3538aed091d090e6d98243215514967b28d7304871a9c29241bf812a01f404280d71b32408425381be81af025403e8085014e005c06b8ced19d23d748108325154a423484887df04c62cf484787431bf6425a06bc07d012a021405380170cc2035c1588aa5179e1f9c3ef87e30fca0afc46d864910ca448cb1b947f2b2e0c948518f65216e05e4296824281af005c03e813b007e025404280a7077e3d0c65b902502f2035c19290290f5631ea192c13b007e12e419240d7996e0efc25184a52ab2035c81440a9812a02a481540ff81fe151a04ace671c92395404a8e2f0aae353c8858e1a8aaf005c03e80951c5e398472a8c09181a39242ab85651cc616244828e071cd639943a1869f0baa38f437b8e1a8bab300c70d843d18d1159600b807d1c92303460480950aae395402780a71bf24c14af887ec8aaf04ec01f84a31e960c96aac80d7875e0162053c0a72126029c83580d7064911c66db840fa6123fe206bc04f09a2005c03e80a701ae4a440d08a7b283e413a192c325014e40aa192c0d7014e02a206bce67014f005c03e914b01ae029c82e908f010a408415883251b5e0c660e98318864b417489584f305bb4ff47f340a781ae005c03e80a705ba406c15890652522068466f941f0bc50b7603e80a701ae419400b914b20ce0c1c81f8fdd134e1b6c83786490fbd029e06b807d002e029c55282dd0fbd029e06b807d010a005c05381bf91da3f12053ccb7077e128c25384a51b32029c81440d7802e01f47248c0d1812035c72a81bf05bb43e49d681d383424a420dfce4910c257ba06bc4a31e963654053c03f037e4a4204ac01700fa395472486af1c360254a8e9630812b128c7a58ecd1b2901f606b809500fa424c7d4906b006e4d547b3407d812a01f406b81d320ba3e6c7ae81a329361f7c3f290f921e6448c84684811df2425c00586ab1b0e029a0e9c66103a63e3c797840f1f060ac45fa8bcf0fce1f947d182bf23ee236c89181790a5a3eb4121c69f0e864afc8ee848e83a754540e990650e363d3a0e9c037284a4d5c9aa87df1eca3d8487c86a721fa0afc0e98f430e6247d47b541d398aa005c052822b13e6129c6b9409580fa035c00b809520d63ea484990a5006e13440278185289e4d4c3f387df0342215487c95a30c6a43f41d1904f057e02a4815850123ee42ea054d0931a2241ac00b80a5145a08ac85989f32929025600b807d01ae02547c78f9b1f46103c7c182b117ea2f3ca0f87e7057e3e1442a91e723ee063c1d187451f59025600b807d0196035c04a905d19da4234674944f0fce1f9442a8815283e411c15c8ba3212e1aac2c38767259615cc08d852303a61b14369875922d21ee41cc95a108e21cac16e85d4812b035c00b807d012a4194a0f903f0e9a0ae481f80d7002e41940c2807d01960c94a8281a10fce1f94ad18855102a0e8c5d183e120de10f45aa4095802e032ca0f809505ea0ac45528607064a2f3c3f387df03420afc42a95a302c20e8c0b480a90e6219f482686a70aa61b7c21540a9a092428c3a286a723ea42a204ac017006e) (ReplayFast.packedGroup 6 0x41ac026968720de2e942398cd3077e00cc2e0906920ca062c1318fdc809702ac025804d802e41b2025c0ab20d6128c025868f0d2a1a4c5f2404b815600cc80d863d09ae0b24a5e82b115061f9c3ef804d0096013c41988e521f212bca81830b2cca0f6c666841910e9079e25181e7027236dc6cc8bdf17c634da0f3cdb12d0e04e46db863d1b761a4cb428bb68273005c6dc40ab815604e40428db6827302ac09c8d988313329c3f29123031213f455b93430e9a079a09cc0ab055e07940198139297a0ac43f387df11b620cc47288e10aba48bc6bc41399b6e02ae15780330272083c10a82f306323fe4179820f042a00cc25c831921761a6416484d701aa4cfcab087df0fc6097c87c87fb012602ac08f90a517b6349218cc2c9297a18f4158869513621f9c8d985b51066239418589150f063ff2179c20f042a40ac817863d0d2640ac45c8bc3253a4092107c2f3041e40ac2d69025117235f2183c40d2b2d083e310820f1ff10bce85990291a16341c69b420f8b5a26c2106c20d214504e605282f30271083684687d11fe504e609c82852d0e542412f808500f6035405290bb21663fe41b5814b145a0c1c849904f29ce118c86a850717b61b0c3688b91168a1d543ca8b928273021418c8d150126047c17a83bf01aa42940c581390b8242940c580d517b6141c7fc836b02960f546ed8afa827302145ed85072d0e42ec0498139014a1d5c1e88a5b041e083403f8b89169654243d08b9c86330294179c4a304550abe03d82af05e640b2183c5b1056626a2179c07b05d7021485c42af855e01ec85342af8b32128c9a184fd00f642e455b85fd0b5a42bc85e89d921690a9e01a82628503063c36a4263856e16bc50b80a2848709bc8928c64847f1a54185872f249907361f89231033106fe1828665061906ce13582a929fe1994182414fa04e2fdc7a141319b623fcc15390a12aaa3e8a081c2b1056e361206bc95b080e282a002c52d030a16043a1966725b6227c00290f31df101f61d181ef07c1005e03d8ccd19a201f400b80d520d6035c0f282cf00c636ac7249069008600ac098914b1e9e419496c81790fbe1f8c87c90f30fb6053c80d82b10d3a09dc91690f700e2105c1608103070645820a7c07b002e035c098914b1e9e392483281790b1201f41678dab00c641a435784e109461242098c07b20d6005c06b8e4900fa0b3c6d5802b0086419c26a906517ee3d3c72482cf1b564a440d0919b054e3f7206bc07b20d63e3c06b8e49026236ac021802b029e3d3c0b681a3013a51943ef87e5097a43e489190652cce194c837414f80f641ac06b8e49026236ac7c78cd100fa005c06a906512d241a4133941f207d04c603d8f8f199e01f400b941303b241a480d81311e9e2ebc3ef838b0cee3f72098c07b002e01f466781d92036504c834869d1f1e146c832903f030a1cc4221906f28ba347a06bc07b1f1e419c72480d71b561b3c83240d780f63e3c724906700fa12d463f850d137e419203dc07d00f6005c04882cf1cce36dc03180d6822b36d48558f65197a428a06bd0b326263fe2048c0910262035c01b807b00fa3ea46db90a527d61f8c3ed8969216612ac08a413180f601f406b8091006e005c6888fa9214a07640c293eb20561f7c3f290f921e620540988f670346516c652800b0ca642ea098c09100f63ea401b90a527d61f9c88a801700fa035c68881d92056504c859805b0a3632cc7ec8221103a3fe208ac037014a36dc859822b28e209dc81540d7812201ec06b80ff9f5236dc85686cf2149035e03d809100fa31fc28684b51f52029e85689bf21490246733807b80fa005c06a80a7006e02440f282cf022a0ac4a5e87e70fbe20cc87c90f300c604c48a5858901ae053c0bc852d22b603fc0df86ab0ece06cc6da8b3d0d3a01ea0d9c0430ca503fe01b94bd0fca448c3ef90f90fce236c158869f0e864afc59e91d90a9e36d4685848301fe4dda098c01700fa029c0488063006e0454a5e87df059e04c40a7826301ae06cc3948b3d0e9a507c6d041b3822a005c03e80a70122018c1678131029e00dca5e87df04c6035c15883191b69018e35384b31fd6018a08ac07d002e024416780a7010a0c3c6cc811520524c4c7e241158d4e547c2e984b30046018c8a5858907ca1a143b6867e8123029c03e81cd05ea06cc4b4809112e206fc0a787310229053e0a78db0837f42dc3948dba812301f40d989690a1601f40d980a7039a25a40488fa31f5a32fc7d34091802e01f405381cd036625a425a805b0e2e1c9c63f851d0122019c01b94bd0fbe43cc87c87e71066236c158848b037e16b43e384bf047e42a46a28f6a847f4afc30c826d1fe506fe85187312c0502468aa805b007e032c1da8375161e04fc697809109e62d8a0d9c0a7006e0734a5e87df21f20bd403e8217047e04c40d98db52aa2128c0df41b3aaaa06ca11fc07d039a0bd410b8017007e016c25a87270b39085e35385d30966185c3428d7709c21eb47098630839b029c01b807d002e0c3c0e68217196e3e0c812818527d61f9c3f187e511b621948918969205216b49a6912d09c6128c6cc902f0e4e00fc02d8c7f0d5647d43b385870a3a523409f8091240a504210bc1cd061e029c03e8017014a1abc115823f03b2549469f912f28ea128c6b08b0f02961dbc2ed8217283e)) (q (ReplayFast.packedGroup 6 0x8ce8d08116832715e435a8117024e010c06a81610096050c0be803324ea1f8c3f287db102a01c40fd81ff03560e044988941126a067c1f88401080e24e449b8945075622620b0c017022e013c63f850d096a05840c9823320ca26fc7ee906720d6106c4ec906e846717948d087e70fd2236c1198ff319fe33ec852847b009e539c2e48067091618f418882b727fa16d4476865d044612c439984f910ed08ce8d087e310ca1fec3f487df08f617940be804f18fe1434033848b2ade16649a184b110ee21ec1228ff919320c442d385b30465091627e847b09ae02649d885ab0b6e344c119881b0c86223405f84e8846714a4295887e8327058411981931fe6428c37590a4846705840d7cfdd20d21bac8354161a14e045c01993eb0fc621947fd906d09fa4ec485c411780963ea40258f8f00963de415b85b51afa3e8a048c03303164c0a027c117009e012c04880171f2d024608b804f009602447d541178096013c0d78fa702c2013c02581171fb63de20d7c161009e012c2f281af02c2013c02581b189ae30f47c141af814a3e6c1b18f8e82c3013c0258d81035e005c027804b01aa3e6c7c78fab02c23e0c0d88fa7050a12e47bc8fa31e52141ca52898126860d5411c89ac8363012c0b08f83014a28b20d7c04f0096168c7c793431f45058641c8bd4822f013c0258f9a81bf18f415c910c81b7429c59f90ae809f036c00b906d036206bc06d80df00664d5402784d102fa012c06a8f4f20ca4fac9a987df034243e487e82bf1f3e067c0b08d75003a207c18c906881bf036c6d5803303624d5402784d1035e036c0be804b01aa049c9c98f4f20d241940a186b527d62cfca3287df20ce068487c90fd057e3e7c0cf906b02c2037c08b85870ae106c606d905c835f036c1074173a12a33ac6738d2d212504a62558d9681b746843f288150fbe43e405281291fe243f415f80db0456128c0be80d502e606246af819386d64d0a0c4c6b5050a59f42bc859e82e711bca4a40db81b6409406d8bc3268504a684684fd05ba424a070c1930b4e16cc294852b20ad036e025809101c204a406d84fd2189036e094817301c246843ef90f900960244019909f275a06849aa804b012246843f1803302fa37c43fd87df222243e423d80d50132134402794ed048a3da406d81890465036e16282c11a2e035404c80db031302e461c816081b71f142cb80da825305cc16282c1009602440708d1723421f9440a87e30fbe444487c847b02fa00cc04c82b1031213440278b3326ae53b40d88df127fa169c2d9824501b602fc0d784970a26224c44d8895111a211c45a86410252112440d81ff0e6614ac2c1869f236906be1608d17013222c40d788c9103622342959000848b1c3462d41b189fa012c04880e1214d06be31f864127e5064e2428df10b5a12c20c4c04b0122038484a417381c246843ef90f90096024487e909481c346843ef90f9219e0384158909281c346843ef90f907b6433c3f3883321260b2434a963d01c10456a1287df21f24aac7cf40db8ff61f2c071822502522062055c9b72095012e02580430066045400b81730156429c5419024815705cc08a80ab0096010c01980db1506064c3bd81888327012c019804315062b847e24189996a32c40f280d5041e0624350967108e5036e025942b0fbe43e40b98115002e036c8168193217a083c19b8ab70d623fac85741938bfa13f41074173822a005c042906d0156045406d9687010a41bc17a8ba5032611ca08ac115214904aeb078a0d087a1f4c3b88a5e822b036c025818b28561f7c87c81150b1204ac83595410645045608a90ac825740ac00b94a6822b149c025942b0fca448c3f188650fbe43e40c5804300ce005c83590b925f2152c8899495095615e4815888b216502ae0b9804b008607940198099002e045417a820f08f6509454487e70fbe1f8c3f2883321f243cc3fd9123253642e41578d1b214e3da4158855309fa4d0c05e84c10a5a58b405585fd01c61f140d881af0c9e1614095824523e5083e00b906b041e41b208ac01702e6036c0258043006604542c4814f2d0e5504270868f013a1f9c3ef87e911b6239487c90f3064641ac836906f20d23d3c83287f309ae18f4260852d034215cc3ae83110ce617ac4904323810a35ecaba84ab2165053e00b902b1e86406c8128cef205904560258043006604540a79024822b05cc06d804b00ce00ccb4383230af2550408a83d115723d847a7864d1ecd0f468568341810a419a191c323010a35ec7b3882921490cde19b901b204a1b9c8144337a536429c8368b0321690bce1d9904e824722e48ed40db85e6036c251801720d641a48368cd1199a12cc31e905d20ca11f402581e5006650ac33687df0fc643e42b087db02450c9631e869110e50c8e019906f20d64194833874315f10c668359065179a0c5a179c01701b609dc06d906c855f42bc55c8f6884ef41ac3758fdc81b7012c25180a50456166403d90a709ae036c164902483cf09dc5f640db806645ec3f587ed0fc2218c06d94248157062c3db404b802e012c055906c809702ac835804b015636ac0f3820fa03633446668d3683cf198417a820f097212d4834905d009e499c2e584c910de0afc3f08ca708e6118c15d83211fba052c5878293056e2bf2025c0ab0946079c025820f85ea) (ReplayFast.packedGroup 6 0x15c6dc804d1f560bac85390b9205a015c03e80331e3e3eac8a58f6900564b643f291230fce445446d852d02f2346c68b855301c204e482881971ff616d4540804e82730ac43a682810a9e13d424184fb0cba4afc320863f116e1612070d3c11ff5034e253848f05620bea053d0d11885016615c85b901bd015e02c8057002e429c0198f1f1ff642e415b80a5009a021411585b51f56128c0c2816f216a052c5168957133a425415d8b27033501fe9ce80da80af029c02b82cf00b2375403f906920ba3f7406984a329e221bc46a906b0c7a0adc587953a81a7334c17a831f1fba00d46ea9069027600fc93795592ace0c6202bc0a7007e016403f82f5063e034c14286b50972207c2df80930c72015c82e813f13ae3e3c83282d50e360ca42148f4e81a7034c03f906881a701fc13b40a781c201fe01b84d7014e01fc9aa949b0fbe43e48798d45211a135c053807f02da05cc02081a303ca06240a68661014a12d4a73836b029611e44ab896f03b60b3409c407f8312029c0a6807f1f4e3de4a8a82a71f5101fe02c80850312029403f82cf01a501fe03f80588313016405384d700660a1435a84b92cfa024c2bc811f03123c5c62e85c28313016435a967d0af20a1425c8639029a00dc17a831f007e375440f9515008205cc7d18451062e090c7d44173806e14d2053c19302e6029c02c80a5145a06248598f65283e0dac5898317041a4f4406f418980b2029411584a3032606440b7c6b5050a18e417a831f18ce079422882d502de28940c441938322079402c81730066029476c822b145a128c78d82850d6a024c30e813903c20caa0c8c0590066170c02c817303223cbca0f8f79062e3e8c36d87e711b6048c7d4419180b202946ea8085145a42ca0b9c0a71eba01640198f151fce507c18b908d15761f9c46d81232125029e05385530cc2016401984b518fe143402d803f0b8626fc78b405b80b6207c1a740a780b200cc0b98f1907a2029a0b9c4b500b204e416780a6827300cc78e8ef71e2e106c3758f2113b23c6a053c05b0cc200fc40f8b271eca3d9c79b807baa2a0a9a02cc139007e064401b807b00ce00cc02c8d171a3a346468d902d21725964a5e87e70fbe1f9488a88151ff616d49fe88ed09e6128c0578fab02e6425402d80a721d2090440e825f04c209a419e86f1216a12c425b94d710ea21dc08f86cd06f6104c1a3883d0886060c0d381f8815f00fc09d80af012603e412f837e82e700dca5e87df21f24eb40d0807b0fce21547d593551ed2568ca0f8b0b214e0e8c33e9050814f08841c58cb31ed1016609c819100ce029c81580590916539c2e4902b0c7a32d465884d708f6026445c8fc51786523c37593fd11da1f9c3ef87e90962236c40d822310ea197439984e50dd21f5202cc19120420c1c814803708f605cc02c8f8326aa507c7a14059897232dc18f84d7007e04ec02c8215015e0ec4229902f1e8626d460181c90af22ad48134173832211cc7e288b9291e1f9c46d81232049029e01b807b0326029c0b9965117a9029e0c98d151a2201ec1678c7f096a3ea42868d291ece2c9c58a80a683270b2426b803700f60ac40c98bd50b92539c0b94139832200dc01981391e3a313c6258d2d1dfd064e55294491aa50646026901b199a3344835800127fe3f7209cc0171e3d04c6015804300661f643f693ae824716d406f40db8a4e4b8203ec07d1b5601f406d8db31b62149c6db803708f62f8c5ef8d2d062236643f48085289e360203ec12301b601f4070802b0086135c835906720ca476c2938b3f15161fa41888f8f1e9e507c0c8903f031e247a091c123215a0adc7fa412381b601f4070802b008641ac8328a8305722a2c239941f1e9d03fe15c89d481c300cc786407d8056010c06d84d7006601f478c8f17167e01fc77f8a831e3901fe01985c280fb00ac02180db09ae01f454182c92ca217d203ec0db00fa01fc23d90250a4e40ac18887e9024501fe070902680fb036c26b807d00fe03fc31e80852a2a04e207fc02b214a2a2c7b3407f81b601f4052822b0956128c01580cb01fe02140c890a52166149cb43807f217615e40b2874705e503fe06d807d09ae03fc31e813902ce1b3c098416785ea3e8c0c78161a83e11ca09cc47b284a51943ef81ad0ac23e8a03ec0a50456135c85090ad07a218f47d2936927da06147b187e70fca5194065941f11b6215489181a12096037c15c874d02ce120c03e855081c3135c16485f505523fd206dc139002e42bc26a802b0086429c06d8a8b1ed2038408bd0510066507c78f40e180562a2c7b48fab09aa00cc78f818f03a65192027c2b1088d012e15b85b5152e23b4874865d00de15040fd4033802e045c0be8161009e122c0258dab17be2f8c6dc847b23421f8c3f488651b6e0c446d8803309fa03849a1404b802e045c0c9804b234243ec19b404b8326005c02581af20d9012e11987df21f2005c08b804321e64d6c3f187db01aa141c09381610096050c0be8129214642d47b284fd09ae04540cf8a148327045c09382330fc61f6c6cb8193041e012c0b080d50286005c283893d09fa120c0a88bdb1362429a0c9c04f09661ad427086b5002e045c0938043006608cc3f187db00e2097c3f29123102a1f7c87c817d0af2064c152824503fe2b3c8bd4245897a135c836854b214d))) (q (q (ReplayFast.packedGroup 6 0x2b4069c18702e20292056c0010112378400b8e691cce386c35e8b570a5a02963608e3c8113000400b8e691cce13f404486bd1c35022600080891cca11ec03e8e0b002e39a4733863d09ae13c46fc80d50a0e13f40c08c0d180e302c60485290a56029434786950d2638bc73585872cfa353c0a18127272e285451b8d95033e14e4a588465147643748e08a2f080a28ac2c88a27082a386c1a18424814b00040448e6501aa141c23d807d1c16005c7348e670c7a135c2788181180e302c0528e6b0e86107437e40a58a5614a427e80d50b0e1ac45c38a590a72067c37e8b99077a0fd42d985a707fe2ce44408b47082a3dda044c0d50a0e13f423d800100fa382c00b8e6909ae399c31e80990d2216b437e92730e8621a4430886b1cd62394888881b0fba161c5618539025239545c38d4f0d6e12d4a728e2f0b92515203ec001002e39a426b8e670c7a0264724847b00fa16240448e650d2216b405280ad103614b46a88df909fa49cc4e486ff1c7902b60008e671c92022473285ad002e39a4348807d0c7a234c43087f30cae49cc8968e6b0e9a37846a78cf11c79029600080891cca01f472480171cd2399c31e8e2f0e52353c0528de11aa20b3c29680651ca902960008e2f1cce392400b8e6909fa2df470d40898002386c0008e49014a353c018807d0b12005c73484d71cce1be42da8e2f111639546ca804f10d2218443188db222202246ee8339057e4d444688e6a814b01f42c480011c92005c73484d71cce18f404c84b9062655043478e2f1c364eec15585b50a5a4a746a8407d8002392423d80171cd2399c31e8e630ac2234c0528e6500fa02b46a7407d800201f472a8e63002e39a4733863d1c9211ec2b08861094e57ba03ec0011cc6029473280171cd2399c72485270966034c6a787f51c5e5a1c03e40d38002029473280171cd2399c31e8e4908f6158446980ad842a39ac6ee8e1a814b000400b8e691cce18f426b80991c9211ec293884110de1584430912d0b5a2b0c6a792731caa0b3c6f040a19fd2395203ece6b0ebe1a4c35a812a80cb11f426b809927562b0a02cc6730bd21e9202bc5ad04a1003e02c800f09ae015c02cc52d0c7a135c6eb83110016203477c404d809a003c02bc0152571013e2538486809b068c60a80ac803318f404c8239046a08b43e2801911a61c0c188404b856a545a002c0a121d618da000c001009600148528033810a4192002c0010096015c03e858903ca001426b8033014a0134015804f1a1e3c74689914b1ece4b643f0813109465504859854920d5013e0158033010a3c34042805700fa16248a58f4f010a001431e81e509ae015c03e8553006602640bc852d25b21f9c3ef87e511b6206c891847f1246247c0cb83170e9a08a406f854f0b0a1bb445a88570a05013602b8db7010a36aa025c00100ae01f4019804b009a35ac6db8d9900ca452c1588d6f0141013602580570002001403e80330056013478e902b22964a6c51a8f66809b00ac0218057000201f4002803315063bfc8a5814e8097001402b80588003001402b804d0096013c00080599b62429458b9024809f001402b81b11b0100060028057000236dc471902a8003001402b804f199a33446d5901b00024fb2027c005030a135c0198037289e1f9c3ef87e310aa43e43ed886529da01940219465253645eca65912d01a6068465a814f0596568c31a83a308e63f0402c874d009d0196002805717be2f8c0008d988097013402b800509ae012c6c08db71b6236ac31e944f26d21f9c6b988db283e0c5c0918d8a80970bd4026804b20ca3e8c852806503060584a8a4065800a18f423d8cff19f6010c26b805700fa154c04c942502e61f9c3ef87e91ec2236c87c881b283e45ec18b88091fe616d49fe93510cba1394111874b05a5012e026800509ae012c7d48f8f0c7a4da4797941f02ce3de418b942521d6048a025c043009a001426b93ed030a1f9ca3288db03460194069804b19a2315ca0f831702463262069ca891999019600293ed09ae0614a3281a303421f9440a87e710aa015c03e80a51a2a34447b3906b01960ed4a0f822b0a920c5c251949521661ad407f8ba32176161c032404b800a18f426b93ed0fbe015c0c2946503461f8c43287e711b60bd4026807d0132034c239941f05763d3c23d881b0096168c79b8bf3056e1c0a025c63d1e6e012c15b85b527fa161c57b85410cb9034e00284d727da1f7c87c917b05960614a3281ab034e068c0d087e30fb61f9c42a88db0056010c01980590e9a0ae4133804f0746568c7a781231e6d013e1f083e30882223c41e8071104e08e413c404d80ae001426b80331ad63c346278c4b1dc63c5c78e804308f6513c0c2863d0002375c3f38eff1db2236c08a831702463bda025cf611ed6106c79b4005802e015c03e804d009e034c84a90a7217241b49f687e310ca44b485a84b3000a40b439889d921790016027906d2172013485393ed0fca20543ef90f90fce236c0c280051ed2068c9c6838b097e012c7fd4005822e41b4052822b000a0bd402790b9009a429c9f687e310ca44b43f388db1a36345c3a682b9075a3fea002c04d009e429c9f687e52246061483690b900663c7c2c08005274648847b48483097a2d6ca32938920a1034e85c804f014a41b40698a872059013e02b8db8809b) (ReplayFast.packedGroup 6 0xb3c10784232b2e06c470381a68077043404c81c70a5a04340f28553007605d405e81c923320ac440588f50fc6107c3fd81ad09fa2c9404885fd020220442c24175821a06fa01dc10d037e00ec0e3810d035a06240d384fd042a02542fe81c88077071c0ba852d021a0b440d684fd007616b42448af310c2219c879875b22460392168c1750a5a1d341be81ac82c7414c21a8162836f04341684101820206da19fc037176509560868098838f0164086c1d50b1252bc0868343038e15cc12a8570863f11ec3f188650fbe00ac04b84cf0a764a8a12ad28f055d04360e3858b021a0d9ca5785a10ae104362c595a50ed6162c0e381d50aea2d6422d94b92b4a4f8400d802104ae46241cf857127c2008c010801b021a162c0e3821b02d207545ac94af06864cdc29186d704aa0d1c1a786b10c96136c2a28aed0d1e569415f93e10082162c1a19337038e0c7c6d583d31c9e0cfc80f431f9fee28441a9831f0e1639f45be8e7e863f3fdc98a82a91b9a2c1418f435382a240e454b8e32869f59fc25d8e130c650d1e36986c50d6e1f0c9ee84070eb10d0e17695a4867f00ac8ed87e70fc620cc3ed830b241601ca19bc6f30ea90cb62d785b121110cae2559660864750946618352863f372c146814b28f2364c2d88a9886330184488949925fa046c5cd43139b8a2d946df431188be065c8c483070b1a087a183c45f032e46241a580f701c244f40598a452c350bee35595ec84fb0bb4806826683af11ac0eb926105ae12ec13e832885ef48c421a932e85e7172c5d440178ebe1a3c31e84d30a4e15ec3a1892d125e2ed400b9167174d075e0eb8f8685d7074464142af8ee6075c15742ddaa0a4494b2d42d399861a8a168c1c9013202140d642cd812e3fa2162c2b10d2a18f404b802b05890b2e29384228593129c2cc42c5891a4662160cc211826301460b832517a50aee7208d4b209e391471d8fbb1c710ade9fa8779055f10e405a42a780b6370a01cc03904d6049c9db802c84f32a1489642778e120cb41fb4015832a03da008c015002222ea134c8a92b71099e16b836f24c22b4417180b500461d82130c01509860552000c00118c1094600088aa848f0004631424580021732120c00107d108f60008e90846b000461b41b9800206e2119c00105a106de00081b6845b0004616422980023a1a111c0011d5d083e0008ebc841b000474e41ff8002356a0f0c0011d41076e0008c2883a7000474c41c9800237420dfc0011d1106c60008ec8835f000475841ad80023ad20d5c0011ab1069e0008ec483470004769419380023aa20c8c0011d2d06260008d5c830700047524173800230ca0b7c0011845059e0008c3482c30004612414f800230c2098c001185d04ae1a5922907d904a615895310cbd045e4c582ff1341045634691fb2482145a07fc1bf061a19ac40d40e18042006c07940d389ea13ec3ea405180464c82016c02d00a102b60008ec2800b0ac4002409980023b1a04ac0011d9502260008eac80b7016c812800115d101f635a967c80cb1adc03092fd12220dbc259949902361484ad090d10d8a1c8cb39405b9b6242941e1869500b6019402a91e123d212e497e82bf05ca01f464f8c9d1fbe387401b809f0fce236c419910906120c2c2d1825f012643d42fb8f7b001e112c801407d80aa47a497e84b923c21a5431e807d16fa576446e87e9154a303c60881190e1501f615f84b90d2a392c66d8cd7221e4cfc12f87e70126236c41990f50bee44241858f910b46112c007907880cb000434a863d1d46374c99f87e711b6576475b405b80b619847fb907315e223743f48aa51cd9016e000805b057e47a4760405b8d2a18f402d8fdf2252387202dc5af04da2e5432c405980023b0202bc295004d003e35887230c75000600780011cc1014609380e2809b3fe41358246809715ec61340438af622ca00cc057228a44b200bc81b1082247446f8058801f005c0008e671cd218f403e8e0b001e398c02180191a9d010e0008e490002010c73284b900fa382c0078e63002e39a4733863d181a302423d867b0ac238bc44f8285298a4b7c71e84511bc1010e000800f1cc6149c00b8e691cce18f40218d4f1c361a5c7178e490d7a01943858e55007e016a021c001001e398c03e8e0b002e39a4733863d00330254724400f80023924000807d1c1602246f080d3015a13d400080891bc211ec03e8e0b002e39a426b8e670c7a302c70d803d01c20b2c0268d4f0086003c6fc941f1c7a1d3415a804b11a6235c46c90f90fb6214c8cd94ed03424dd41d183e307c20cfc0f582f7003208f2026c0010112378473380171cd201346038c0b0132128c25c84b51cca014472a4099800202246f08e67002e39a40268e2f08f6135c31e809901fe206c4698ddd014a39aa07fc0010112378473380ad009a38bc03e8e0b181a302429685371bf2507c1da8e3d0226319c07f8afe81c300040448de11cce005c73480ad009a38bc2da807d1c16135c6068c0901c214b429b8df9283e0ed471e8b0d15fe1fb4251917b1a9e044c63380ff850a3d2a070c0010112378473380171cd20134717847b09ae18f404c881b11a621846ee911d1cd6128c052c5870d6e1382026c00100fa382c00b8e6909ae399c31e82c91a7a013405240df8a5a4e4424040ad800202246f0807d1c16)) (q (ReplayFast.packedGroup 6 0x231409285bb03f213d408484e8832314a4005804500d20d5c596854109d105660e48099007646643ef81b10c7a041c23f80970a52206c211815f05621a548d887e721e6058441981ff11b619643f288150fc61f6c3e7802b23661d0c3a487e90322061421f8449035619c417c81d7110e1fdc0dd8847102e241c4078219001601ac4258a7102b206e2035c00b030a14a438e835709d213d42a085bb03f601ac30a42198a5211fc015809700e21f140fb84e7295906ae23f82b10d2a46643f3883303fe18f446d865911ca00ac8d987490fbe025c44e8309042a22fc2dd84f52aea01b411481ab1192233c3fb8219108d08a623f891712321fdc40b821981861f1210ac8c7122606aa0ffc2c304ca0c22083c1b102be072401d8099056218f434a91990fce1f7c0b088db0cb21f9440a87e30fb62394419802b23661d043a487d5110221fc44688bf123223340d582c70586092c0c8802b012e06140eb922d061a16ec139847b0ffe0494022810703f1075e17c81c68323057c0c1c183000206420e3c4490ffe06ee09294f883571a5431e823f06160c24267965e82bf02640d8815f039218f401d9199012e134c3f4824d0359069601591a929fe09ac3ea8071061221641c182c7089d057e0d88099039200ec0af81ac831321d4256415f89a618f404b824d0fd24fb4044808503a5056e0d68115a6120d8c044410d895600ac9f58185166100ee01d818881834bf4a0c80b2817b1cc42be81a528a602f420483cd0fbe204c45680c1018a43cc00881fd2b5e0ea4210884d2c1a158c44a84cd0a29040e0de8ce08077353c6d8803b020606146b781ab2c463602081cd8b020636dc19f968501461f9c46d8dab2716045423741039b6e0cfcb4280a30fc621943ef8dab08f6025c081810d1b3a361445d95731ace04560818db30376149c19f8dab1b6e00ec0af82b101461f7c8798db923f60bb434681b71b0215f40ad8d7307660654065932123fe08c400f9151039e04520adc2ed034a56bc56b815b0746047c990829f003e281a0dbc6f505e20bbc18841ab854e06140d58d6e80071d3431e94030cb6000c46941ab83564c346c0400985da479c8b182ef016a06f454d90df07761a9c48440038006002445d41ab854e06146c08d6f02d206ac5a09439037a0084a7e415f9b5606dc6dc8db71a9e057c0dd84f316fa06dc1538103038e363a0afc4f303762df40af81b71a920a9c0c58d64835707240c581aa82bf06ec2798b7d03fe353c0b481b7054e06146b78d81066650e40de815f00be017405a8abd086229441ba41c78a4e134c31e809708f600dc12688bb09961fa443080a30caa12220dbc18903ae36046a781c709e6040c6d581b728ee276c25185ad0626536c29e8b651431075e0c482f105de353c0e384f303ae1aacb3f84a328ea36ac1e4850713fe1bd4188930d0ab1075e0c482f10206075c353913d0eea480a0ebc18905e20bbc6a781c709e6040c6d58a510792141c37a831106be075c97494991a4e27fc0b48559037a2af20ebcdab0946574c4ff94390ab1071e08696851772367a0dbc1031b8e2d946e041039a9e04346db8103036e36ac25196831b6d06de0db89d91b6e00046c0810d1b7636c43988d9882c7161c355897102c506de6d581b71b6e00046c0810d1b6a36640c488f31b621cc417d8d60837704346cc41b79b720ee46db417fa3820fd420392e682eb11542308375245229cc1f38230821b36dc0c492611b5605d40868d4e82eb06240ba82db007501967b8806482eb353c0bf818902ea0b8c16b8ad1054e373c6e48023048e3a9c4d38da882ff06246d580851b020cfc04b847b02ea18f402d818505ae2b44011829d1d4e0a940dd80a323561f7c34988bb216105d60c481d7036e071c6d58077094613842bc89d902ea0a9c16b8ad124c202d40118c5f03a23a9c3a18d7302fe57320ebc6b5038f06dc930810d1b5506de5e98bd1036e355c35b858709c207060ea836f03ad06de0ba82a71aaa18f40008d8105ae498405a8d4d03a211f42678d7301bf026c06f417584fa06220b1c4bb09c1048e26780de821b349c03b410189a6036a05ec185173e1532048c75f05e500ee6d88db71b42062401d8d9924c2353c0c782b91b560cfc03b80a31a4e1f9c17188db1b72048c122403b9a9e063c15c874d077a062417a833f01461f9c46d88550c6e36e417691e707461d1433e8dbb1b021aac97b8a9a800306dc0868089021a00ec8a581c90002095404881ad0562071c086817509fa35f42fe85ad0345024601d91c3000204340e4914b038e095415881bf036206b40d3818b1641000608681c9013200ec08681ad229604340008091037e071c08684fd0bfa0252048c10d238606c2000c0370562071c08686610c7a1a54a018091042a1ac4000818b23561cf40d78589288a452c10c84671ad900061588589288a452c0a6810d0aa6000410c84670ffa42743e140918b1207042b9914b038e043421a816316122edc114403b821a08f4048810d035a043401d81c904aa46643f188650fb61f7c88890f30fce236c01581c702f214b404d81e5225a069c05e820f0092129c027842325461114b2184f529f609cc40040bd821a018c0d8938b03c10246086803b0392095415881c702f214b404d81ad006e028c3ef87e310ca062408681ad0392) (q (ReplayFast.packedGroup 6 0x2766f0800700023b8c0698f1b013a276478b814f1e3a3c840c285811e5a1cc43a18ed91dfe14b49c1833f25b5034e78e800701a63bfc9c1803b163e3c32069c00701a600ec8f482bf1e3a1a748de8ef681a73c7400382b124261a7487b95eb1e290276003817100be075425c803b1e1a00c4000814309663c546268c51189e312c77184a301be18bc30f862b0c523c5c083866101a605ac6f0814f126202744ab9575128e256409681250fca1bb427a824914aa230489188cf0e7e211c79084132429037e25c803b1e1a00c4000814309663c542f28ee30946154c78b80df020e034c0b58de1029e24c44ae809d269655d409681250fbe1f8c88887db0346490a083cf1700023c7c26781071db205ac04d852d1bc216f404e86630fbd037e0038f0d08f612cc78a80011dc61ac435384df05ee3c8478f8f1d1db218f426780de82e3001c1938ed90162068405981d5097200ec7868001028612cc78a85e5189a314477184a30aa63c5c29681711bc2053c5268931269655d4204825f070e049443781a312ba18ac16b92291dfe0e6436341a38dda012438f889111fa1254adb8b96827300040b58199029604e44ab4173884e2aca0b7c2fb000d059e53c8167065a40420b3cc910b5e3f920b0c03b051a29bc521415ba1523c847fe90bb1ed658d4837414f8002041c0cc413986d62c3c8354131928224ec18189328243001c9c1935c8227286c51b81ef145d041e003800124623e2479640eb85622f6a069c00705da403400340c5800e07449414095800e074400080c525060252062c0070002518c01d8fa303a23ea400380010aa6034c7c1919928ee34bc3f384a30956129c46d883311ca3e9c7cd8061093e536c89c8fab0b920afc917966f018a18da069c0eb000d02be0039463007600c40e88001015e01f479494d923da568c7c2960902d20e8c13787e710aa034c7c180eb80ee24442538f9a81a7001c00080050a023eac1758fac815f000470540a9800e02a40008f2f0aa600ac2ca852d01461f9c3ef87e30fca236c87988652246456c7d48c6d18de3e0c638912d1f4e02bc25184a70d3604e47cd8fad1f0a018424f849d0b0e1ac42eb85d10a32147467c80c388aa469a057c0010056165405187e310ca3ea4056d11d1ef102a600380011f522c7c03b8fa70946129c35a8f9b01330c64270409584ba382a044c51104f501f60008fa280f72ec4003405985622dd2003c00700b1018e25a803a800f0724003809900c6179403e808900f6083c36c81ac80f706c42f281a3059e2c9c03d81e0811302640b3814f03461abc0d6822b010a128c12084e10226539c0ec82e10bb2163c1b4868880fb018c003803b02c206b2031c14f000e069c031820f00fa00ec1b181ac80fb001c04c814f034e1ad40b381a31baa01f414284b903a615e42288c67030a07840d782d5006a090c19484290479018e0d180a9018600fc2df4007800e0264044806303a5022604a81a303a602240d681e10b6a02b411e817912360f545e087e709e6128c88a80ae815b068c0d6912b09e62a5ca0f825080c706b401b8001015a02240988099012a025c0d1803b018646643ef87e32222219489681a700c6083c95184cd009e27f419c954d09ea131a04ac2b10111001e0d6808902de02643988185284a1f9489187e711b6034c2f280950d62001c0d794c5245e041c05681b112d2083c0758115acfa00ea075c11503c1001e3988095030a50943f3911511b6034c2f280070076030c0f0815b041e46ec10b400783460e8425c81a3007e1ac40b3814f03c24e2c2da93fd036213cc003825f01d60094110911b195e04dca468beb06e903ae01f83af249e2a7c0d490e301d60482003d0e9000e088419e83af29ae30ea069c1850346035404494250fce026446d8833222a0ac40d3813102e61a742d682750f8e34bcb138c8b0c8218fc069883703c2450428441a380b206b40df8099039213f40c58a9703c1064e158910883230b644748d3e83072d3c3e9888314bd05be15882a9032505862a481c882bf205c415823282b300ac14041098de61caa061c1e1036202640e4841b039202640d886eb018602640af81ad021207240448077020e5632084c109205e1ad40d141098d6e1ac41114107815a161c04a40c382be06c404c863d039200ec015809723320ac434a91b123661f9c3ef87e30e921d043a188db106644543ed87fb0cb207fc061938b235253fc375826b0b520c24163822d020e08ec00691c700e20e0c0ac81bb038e20f444688750a5204220acd1990fce20cc34a94ff04d61f8c3ed802b00e20e0c8e382b106120b1c31e88db0cb216a43759115271646cc3a187410e921f7c8d88097089e069442e852910f2042621184ac820f00ac1bc8107030a06ec41e81c7106e22346f984f7017e00b2083c379089e217442c883b1be6041c11a800102dd041e40b94a12559030e04c81b10d2a0724158863d007646643f388db0cb2076c06185a70419031634a863d2a060c2c10a867510b2501a061c1b102be072401d8099056218f434a91990fce1f7c0b0883303fe236c32c87e5102a1f8c01591b30fd2025c083852908460564916830d061609cc163818310ca1d240158097030a064408480c509ce030c3ff8817110e203c2dd81b92a021212084c52908fe1f2c11287f91032) (ReplayFast.packedGroup 6 0x6842698042818b43cc13095b4814f001c16b8da68067255401989308137006483f81ad213501fe83d9083210e2d0c83940538a5a1d0c2c08a288033399c00382d7000e014c050809b0d6a1adc04c82f5077e00041b79383007602cca0680b50042006c02e81a1020e07040df831d018a029c00c92eb14ee189c0e589eb025a0ad415d896d026605a40e7814f0e8615ec03f81591cfd04ce10f841109be04cc6ca8c8916d50706003940d0d6a1adc02980a101320bd41df800106de4e0c23480a725d506fe19082a50033041c02981bf043e05a400393830076014c050809b0d6e503404c80010d6a031405a81a10d1e073c0a7874300320f7c03f91d4837f014c05084dd0135053e02980a101361ad435b80990002061c7364107800e02d4a0680b300a60004050809901361adc3bb86b505ea0efc1b793830076082410380a725d60e7cae98d9513ba073c59b93290f020062053c2c1183902866b180068137001c02982f5077e0dbc04d8c0d25d5026e0298099000211a4083809b0b1a4bd4391814e8137001c02980010142041c23480990eae1ddc8e7800700c24e0c6ca809900760a0c1ce95d3037e026a050cca1000d026e0538e808133072400340199c9a39e400c8e7480a7001c050938305ea026c02981d309c2475c0e0809883a7026c2c380998142026400b8e0b1bf239247308e6b0902228c43295ee834b001c00b84b30632222a04cc007002e4e0c25180991b29026e7318007002e154c0e9891100c21ef408d9499096653bc050848b270600ec7058e651bf239a47308691013614cc31e81a483a73954730800703a6026c2a980171c160b5c1338ad1016a39a4011805d15820774ab38e3c83a7005c6fc4123800e005c16b8ad1016a008c02e8433054502860039261000e1abc35a9383007602847388e571cda184470e40a1839e1abc35a80170142383c73f8dfd1cb618f404d847d0245028600386af002e4e0c01d80a11bee38043088dee814339a4296809b014200ea0e7c0070d5e1ad435b8017270600ec7018e851d0239cc5888e5e8397387c7128ff71c4e0c9470c402f805e4a820e4c01704cd071e1af9372837f1df40df8b830f0a2dfa0dfc77f0f222e020dcca5d0f4606e43cd879316bd06e63d18b610f422f220d8c02b04d106be0248494835b001c9c18a65007506ae003805f1885069e36891f914a5061e00393830076061c0d38b1f1ce23eec72b41a7834e417a062ce4f1c9a031472941a9a0be41cc0d3d071064a41da053c0a71ca5064600393830076410471f8b1f20a9061e0039383007641e48618b1f1ce500561a5801482b3001c9c1803b163e16b400c8b011bd1031672383251ca101960039383007642c42938065163e029e72f8fbb1d0901967299063059a422a019c1f7129d005e0198e67000e00cc00b86b700ca17940c88fa902e20dbc17a83bf1a2a11ac8529383007600ac9f687e30fb60b5c93083292126097c3e64065800e05c400b836f05ea0efc0198d1508d61adc032920f216500ce00382f5077e005c35b80c502e201941b7938300760b5c5688023053611cc0ac8033030e069c15c94350fca448ca628d01014e428a0d3c2f5077e399460680a6830f0bd41df8d05014e42aa0acc00705ea2b44011829b08e60b5c05a81bd24c2005c35b80c502e20dbc9c1803b0bca053c2bc81a70352061c72a8159211d06a67d28e0b02b3149c0ac4187800e4e0c01d84a906de05c400b86b705ae498405a81bd05ea2b44011829b08e6069c2f2814f0af2010406281871cc6531445187db2231061e0c384a900560ae43d48b1b0bfe2d6a0d3c00705ea0efc9c1803b1a023e8c8468e6108d612a415c92c11635069600380b3057e02c40d0892509a620fc9df881b0b9214343ef84a127da39520c8c007287216340a7412d9cf2210c73a40d3825a034c50f85ff147904b65208a210bda28fa069c5e70be62872048c7c11ae2485200bc007018a005c35791c90046064200bc0d3000e498400380c50b1e04b435a836f270600ec2f08017216242dc85d90bd1f5a42a484b857d0a4e012425485cb1256291a00bc007025a1ad41b785e1018a163c00b8fa5215e42ac847857f1111005e062858f025a1ad40328777002e3e9c85a857f1e55005e003812d0d6a0dbc2f080c50b1e01943bb80171f5242e4849857f0121005e062812d0d6a163c0328777034a425400b908c834b001c0b8836f025a0a3c03293830076031435a81a506ea163c3bb8325214e15ec3a189f90eae54ac22e811c834b343468a8ced1a0a0c9468e41a3800e4e0c01d90b51cd22c7c836412d834604b42f28065018a1ddc01981e50afe163c27084a3034e069434989f4834f42b479590b8834b39a403b906c834704b42f280c5216241bc85d90bd08f6134c31e8007270600ec01990a91cd6149c9f68097264505c6003805d039602c2096c007025a4a0a0a7c0072ba61382096c007037a001c9c180c50b1e138406f84ba820f2b44003407f89a601fc8f840dfa4c2001a032c00705be073c05a4033800e0bd41df9383006601948598fa91a2a1ad4a1c81bd12524c3483594951cce008400d805d016a3c74aae82df1632095a032c0d3018a3e9c7c7806500ee382a032c0070d6a0bd41df93830946369427080650b1d034e671800680673e8c85280331cc1))))) (q (q (q (ReplayFast.packedGroup 6 0x1a028c051000d05d60ba80068013001c00b8008853b2dec003412b8256001a0e6c1cd000d0a6e00b88b88523005c1ec428d802e2c8a145c01711cd0a266c48006850b458c0034283802e1ec20dac1b5000d089e00b82268503005c902427d8dea001a13dc333000d09d63de800684df005c5e14213802e084a0a9c01702a5099e00b8bdc84c33cc4003425d802e29b212bc01707190956465800684a3005c3d7424fa872001a126cb1d000d092ea5c80068493005c8174247a016001a0a8c01702a104460888006848b4aa40034243a5fa001a0eac1d5000d09061938006847f14fc003423da932001a11dcf71000d08d68d2800684674bac0034231a482001a116d139000d08aea0680068453536c0034225802e541a111d4d1000d08861788006842f24440034215802e479a107c2ef000d08367968006840b005c81e41fb802e1ae205bc0b7000d017e02f800680bb017400341ef802e40e20f3c0172055078600b903683b7005c81341d9802e40ea0e9c0172035074600b8f44839f005c65b41cb802e40d20e4c0171e01071600b8edc8387005c77f41c1802e3d0a0dfc2e5000d06f61768006835b005c23a41ab802e11da0d4c0170579069617480068347005c810419d802e0a2a0c8c0170521061e00b828880ab01540034163802e0a320b0c0171f89056600b8fca816b02d400340b18162001a059c0b3000d053e0e88006829306f400341338386001a096c1c5000d048e00b8e3680c301840034121802e40b208cc0172049041e49d89c100de25fa06fc01703cd036e158919900b21f9c85e95e9214d034e152959f0111033e7b58fad215223fc73540c7a452001a060c0171c5d02f600380e101e6581c05840b9802e00ec0a1822701a5022600b808881570e7c2fb40a78182001a052c00700be093c05940a186e60db40ee409b983e049c5b28f188133225c7054085a61a001a03fc0171f0501de90e800680cb001c15894250fca20543f3883311b61f7c23d809709a6442434a80050a62206c2d385b3036a14bc221874e8033001c00b902900323e9c73290a321660ac4a8287e310ca014c855857d0a4e2de482681851a1a34247fb80bd1eca41a4587814b151a447478d84a3032a04640b04053a166005c00c8fa72146399481482b10e62541485b87e711b6010c85a8b0f0325010e28581628033399400b800720d211ec8518019209a000485585271a1a342481490b30562010c85a81b71e360edcaae857b0946382485b4043802e40a41588019209a025c00090ab0a4e22ec26993f10fbe1d0c8cc9279216e00ec78d858d19c9006600b800720520ef4156818f20d200dc05187e70012236c859922f2169005e021805300ca005c00c80851e9d0196003804300a6019417a83bf06de028400c808519a64bac09e8f0d000e010c029806500ee0bd41df836f014200640428cd325d60e6c23480070032021416b8f39016a3d347b940658086014c032807780020d0400c4065800e014c17a83bf06de02840218019010a334c975846900ca1ad40524065800e01dc02982f5077e0dbc05080430032021466992eb08d202ac04d821d0342019435b80a680cb001c021801900a6021400b857724c2001c021801900a6021404c8001002e4e0c01d8065113e068c31e807f035241e203fc4d3110a036c8bf8f5a80cb010c00c8053010a0264000807f030e2d0c032409b800e014c04d82052505026e02980430032021403b80170aee026a055c0430032014c0428077002e15dc0ce809b82962c3c4ab4077800e0bd402983bf06de02840218001013200640428cd325d64e0c01d802b002e037c18880ab1e9a05dc25d80a32d0e1f9403b912300fe026c0c380c700c902ae00380530d6a11a4052c283239d026e055819080ef001c9c1803b003200ac04d8d9b20e1014e00c804300a602e403b84a3014a048a05cd0651f1e001c05c926120b902e60039383007600649f687df0086025c00b8f4f0a5a108c05c40538086014c832906f000e00649c1803b019e4fb47c740cf802e1f948918f8f09023d3a029c00724c2001c00c9383007601dc0d680171f36425c7ae80531b7902e604c906c808741ac852800705ea0c3c00b804306de033c05c819b1a2a0484083837519524972083c00705ea0c3c06793830076005c00c80430b2a048409680b903363fe419590b305063ce2067c0431f5102e60038107023e010c06780170032165417a830f270600ec9f687df0fca3d9c68a90f3224614b4090812d129e07ac0fb815524fa28a4af380b9078a13cc07a847301ee006c548412d800e005c7b3852d1a2a4e0c01d801906de00ac465846b06ea42ec22e85810e8e413a090c00700ba2b42083c0431f52001c00b8019008616549c1803b27da24c43f181110fb605248ca8445073e251c849895d034a42cc25586032695033e0038017003216549c1803b17b206640904043800e0bd418780cf008611a422b836f1a2a4baa067c0171ecd010e00c817900860004856800706de028406781e505ea0c3c00c85c31a2a4bac1af8311062e0b5c5688ff905661cec4d390b321761ad414181aa819f001c0008019270600ec25184ab2d0e028404c90b307a2525485d87772172222c3af94d112c1010e003800100324e0c06783d10946525404c96872932244485c90bb0a1a) (ReplayFast.packedGroup 6 0x193c807420785aa081c02a803f2359081e1df8207005e333c67e8c970d464c243f38ce911b60a1468c938b1a21081e16a80fb032e0d641b28163077e00bc64b82a904d606a44bb40fb87920efc147836506b20cd407d82cf253203dc00d803f023e02c40b18209040e138436384a3059a09fc16b85432412260a16bcd2b181e23b464e427f877e0a3c4f1827f13010b3e1e4835906ce0cd416a8951059e019c06c8c4c85ab56f466742cf80aa03ec12789ee81f70d641b3833b066a0f2407d8145059e313406c8b292b7a060466b40d9935a036449e42cf86b20d9c19d8335079203ec0a289511c6a56f462340fb81ee03ec4ba803e837f017c0df80b2859b0efc5ff955719250af612a846d0465061e0528186857712a482e42b980aa04fc05342ad880206a2155c39f12e90a7e1148018851b043415891db0fc61f6c921909485173efc1148fa0850f26044ef84df0b1e278c230827f8606270a138d55118e903060d48089129100be70d8e671c9203046048c0d04fe00bc12e8283032232245be8270805f00bc1438e68805f03041358e67055639242da91090d2a18f446e802f106a3954976822a850f09fc7338e49018208a48858e5484ff399c72480c104fe39a40de828305a24f02141c055016509fe0608e6700321a741558e49007a30246069193160a2df425181910e15015e02a803f00ae02ca0c8c055007e02c40598147811e2ac401d406780ce051a0a1c0670285061e033819082c7019c0c3408d80ce058a01dc08d0075023e047803a8117022c01d4093812600ea0a0c141007504de09b803a827f04fc01d4279850e00ea133c27f0075097625c803a827704ec01d403f807e00ea02ac0550075021e0c2808684b30d8414f412b866a04aa0e6c1cd033d088e0c282dc80070ae4001421386460052102cd3b002907be916801483c343dc00a41dd84f20052064c0cb019102ae38880aa83b32f5c23941d1a90600520e4c1bd0429069e06f87cc83471e9c5c64183a4720a0a0bfd2130029023602a808c811f0154047408b80aa022a0bac23b19e9048e000829c824308ec6654103847633b205cc42f01330e540d5408397b2026415888f317963e3a029c25d051605f40e44015821a01840e9806705aa020c00a8241034602e425184b302c6052c081849900a62abca8d941709d603dc0b481e7269a0302029c2d5021a00540418061048202e4259805282070b5408680150106018412080b90966014c0818719021a018425085c905ae074c09081e70d220b6a081c3bf00ce043411d821700c2090c041801503aa09040d182d505ae02e426c822b0942096456684b30ade22f4a0d8af50246040c3e14123a28e208c0ba8b068207043403084a104860efc115801503aa2b3416b82d50106090405c84b300ce13642b788bd0ef6506c36886c30dae11e40a5816304761d641de817f07de17ec16a810d002a020c0308241017212cc0d180d513ce0aca05cc2ad09c1005604182d505ae043403082430456085c11d8067077e040c08d8521296a077436286d31c264fd405c84b309c2031c2c7800f0e46465418a82bb002a1d6410940b98236148470986d70da61b14a5a81632836006405c8aaf2a36505c3958399002a03dc239875916ee06a41e3410381060b5416b810d0456085c11d806100ce0efc11e84a109660964a0d86c315ea1364166810304921c940c141038da24fd436181030f82294c0d3914707fe0fe2081c72b01560e640e3801522d1020e16a810d00c2093c00082d703a611ec081808305a2076415e81ef03c208140e84083842e04cc000822b04760efc25981e3047a1384063824922421484a5a82230412082c401838901060e4c07b81508207074c2f2810302b2048a102d63310c1048e0e985e50296019c0b184ab05aa043410b813300c2000416b822b00622a6424388690f9e048c10287190c26172425085210d8a1b4c392872b27ea163423687be840b2aac55385e5155e2aa4a0d879109b21b4452982488247074c01884ab05aa179416b806702c6052c553848710d21f3c54c810d00c2093c10b813300020684121822b04760efc53a8aad09b20b3c551878b0492048c55792110f81048e2f2826703a60efc38c81090c260d74333829f040a0a3409142d58d1e04340e982d50b920b640b080190d6209240f382d70232030420d812085b712ac2f28c91225a473430742d991f60582109c7bb071209220accc910426056215dc10d042e12cc11e856902364ba403382ba85af0a1408642d589b609120d1c00100ce050c0d142cf859e0462168c4ab00310b3e0e981c3100e0702166c0670a0e0aee113814302a224f20d1c0010a0e0544113893c819300840648274821b030408682bb03ca0b3415d809703a60efc0d18119039e079c253852704de2efc1468861036e108c09042bb8346046403f81d3094e0614137934a821b0aec0e14087a7da1f9489187df012e0434043954c859b076c000807e85770aec08c42c187ae1d8c05a42bd83a63fdc88e81ee8577074c0d182c9018108a62598228856f59ac10d821f025a04f48c480c700be02ca15ac4d30ca10ace4ae81df129509c60de8e68820709c40b0407b813a3c6200bc01700f5001e0818006855f0c1c00342ad8632001a153c2b7000d0a8e1578006853f0c4400341b7836e)) (q (ReplayFast.packedGroup 6 0x101c20181a30b1e154c106807b02d638d44a789612ad21e244ae41a38ef6068c0a88b29089604744a789c5231a07cc49d41a38a0e27a44e1878f13bd03663bd80d90b1e03c607889d1139e1e044e240f181e2284c3cd89fa81e31e0c3c789f881b30734106816b12c2253c3c1895e805302e43bd822504aa06b404c809504ae0ff41cc8397034600a406c877b0b1e056c00a898f13da09ac2bf8f7881b3141c3bd858f0bbe27b4078857f1652036477240298ef602e40d18099073206b41fe8225041a25ac0b5877b0172089404a81ad07fa02641cc8397034625ac106825504ae038407b815b002a263c1358029019a1c0411c89ed0c02545412840298ef602e41128095035a0ff404c8399072e068c4b5815b002a263c135825504ae038405982bf087a00a411c89ed14c60c2c41787e104990946702858116b9093604f802e847308d456c869909ba2a3a0d1c099072e06b41f3825504ae08940d18553041a08e4283807b02d638d211cc0f7227a088602882a2834702641cb81ad07fa095412b82250b1e2da489e80f7005e03c478b8fa302fa38d20bdc72d073e0e740454177814206440b5411782ee392c6fa817b1c7102e605c89a5022e264c3c687830f1e1e244cf89a3133626848ba956909be088208bc0b9134a045c3bd8099012a0e5c1cc822113421e143c3899f09be266a05cc1170ef608e44cf84db0346264c05c8099072e08820d1c239133e13744cd87a10f36068a11cc23913261e7c3cc81a39342068c4d14239822e1dec12880b901320e5c4d082210f3a13644cd4221926a25dc4ca806f0125045e07d877b0002004c0e98239134a1c4c1a482c1044209f4a0089a30c0a117c2058993071e0e4c3ca81168473004c000875d0472266c13c878b050a267c83886a70ebe41da11cc013000208e44d087891326082c12689651332157c8334239851e267c26f8995002600043bd93190c5a18944c88977133a08e45758fe10d4e1d7c7f1428f8efe1e143c689a3134254b44c94285802600042bd9066850301dc011823480a3014411a41cd8002073213fc02b2a1d09e64cd89a50f0e1e3c3c089a1132617744d1426797f23f3a03ac07500f2012466340178d56005a12cc63d00c9092e378884e84130ac45f341c9824e01ea0b6c5d1048903d60b6815680bb008400d805d22a225d407a41c186d621f20dbc99b126a07dc4c9415982b2074a0d5c93f13e226740f981f70352255c1fd89c6830f37c4017410f821e25d20adc03f01150556133827906e904ee00c84ab057504be009802f266a3de2080c10f0555026612a81aa812b095404c4091807e04ec045403d830e0e6c91a401382b6004c2d18091007a3d9c017809500aa02c40d0926b1e3a04b412e814a812b00c40ad8091007a3d9c00090ad0026168c0bc92d926961f7c25184a705a2221484981e3042e08a485d81a1020242e201ec24f010a00bc01e8f1c8123056c852403d80c2015416490928027004c0ad8001007a024402a80b1049e068404a40e580b6429a04ad0ad214a3c747b3857b287d0246009803d0122056c8528f1d000202542bd90ac812b0254058824f034250fc7b3409580c202542539092812b010400a9315005d02460ad8ff8807b056c7fc80130a0e056c01e80910bca16c40f390a51e3a2f6c85d8ba124e62a842c6904f10c2219c04680a505022e14879875b2246001c0728f668123056c00c81e72176078c12e84b32cae00ba009c15b000203ec01781bf012a42b40f390a51a2a3fe42938085046646241548f6706be09640bc8009209e246c09787e70fbe42ec88a90f30b1a0af412581a102ae05541d18013042a207400c86b10121069625181e2832701ec45d8f1e82b700bc0d281c1006e056c127806100aa46643f18865032616d47f392a3010a1b2a0c9c24f00aa46643f388db00c20ac40db81a482b706940e082b102b60684058821700aa46643f388db032606de59792bf09460b440f191028327056c0d080b1008200dc23d8097034a070402a91990fbe0cc48888217056200042da8f371fea3f9c25389fd099a50a4173850f0925056e0d281c1056200dc0db8a6b01461f7c879815b0b6a3cdc9648ef682b700dc0d281c1056206dc53580a30fce236c6be8bc103264afc2518f1f1c12056a0dbc1a5038207240bc81b70b6a3cda0dbc1a5031e05e423d82b1012e000407d8f6318b23d2429381b7056a3da20e4c1a503820ac401b80a30fce1f8c46d8865041244b40e48bf3165e064c95f84a304fe163400c90bd0452440a13fc4f30562138434781290e7a1504078899b032e06a20e4c037034a070415880a30fbe025c23d85b521e6000407d8f371fea326c296815711760e8c7fd81b70391082609684a304ba081e5878bc08383005402a80b1049e070413781a124d6070c096802f09460a6c0bc8bc0834b00bc0d288ed1fe5069605784a7034a0afc115908c834b069405784a7002a46643f388e5000242842518015211a08a412285c90d76429a0d2c0af002a46643f18865225a0062096c03f027600ea057c28300b606f485340a98612471c15f8041016502560d2812d016901f6017807d0002005441c80a9012a00040578fa881f703ec0b482070412128c6679575005d08261e4828f040e278c07d816909c215e41df802f199e33f46888d2f284a) (q (ReplayFast.packedGroup 6 0xd1413288371a4220f200bc0292151004601480070006092400b90c71e4e34c4699817d0022432402d863d024e3fc40329098802300a4793817d037a0044141401780522a34790401180520924a1287e30ff61f6c7939003024e00e448784832aad001e014906e8007013c0018029002641ba001c02f009e004c00380110e6e005c00981d3000204b40cb825d20d6419481f906700321a7400181a9050241b200bc055049e02c40d0801302010046027800700aa004c2c6843d043e05040588133050603ec66980c6800f013c2c6802f002610f400380670022005c02080df007a017a020c58d043e04f408f80fb002602d4099802b03a641ac8cc87e30fb601c4020804901660484063403d8b1a03ec3588d71056d005e027858d087a004410f811f005e498c07887e3128e1f6c01e81a500f10046027801320d6013c0008013087a1634003806701f600bc05a81a102d2065c0e992630fce236c3ef90f301d200447a890410a66055c1e28637002e41da008c04f002610f42c6800700ce00bc0b4819703a6498c3f388db00223d1c91780091eb100460278001002610f42c6800700ce03ec01780b5034205a40cb81d31fb2498c3f388db0fbe43cc07483cd002241b400bc04f000e065c21e858d00ce005a074c1d320e241f47a9904b24fa48bc1d1805120fd02d60008217043a086c05a813d026a03a409180ef11de155483340678292351a003c04f0b1a00bc009843d020e0524003821d0bf2019a083c04f0b1a00bc009843d16ce498c3ef90f300ce08740d08f13009e004c017843d0b1a2d9c033821d0342004c0e982b10203000430d4067809e004c01792630fc61f6c3ef802b012e000408f80670402085c058804100e201cc06f84a303c659fc841907b20e64184355852708464212033c11101e2251c1cd806681e300bc027801303a6247c0158097000210f412f80df05fe1b1c05186ab0d6241ac3ef908520f622ec83940bf8a4e13dc05f8844809f013c017407f8d6203ec2c3851d1775013e7c780f100fe013c0808fa9020e20e4a4787e310ca02b67d582291b4602b2083c839291e1f9c46d87df00fa11ec04b83bd1f5218f402c86370b66169c08388bb1f49041e0148c7318ee3ebc2698531121a206a080c07f01e20064255812e81e33e3c017828301e2128c12e803700fe20e47d480190a3e03de0de8faa81e33ea47bc802f006e11ec03f8839012e0a0c02a80fb0b6a06f40788d7d01ee442446988dd11761fa40518595048231e40c88ee681ef03ec64281911dd903c602d8fb4809f013c03f40c180523eb2027c0f11f1e3e140178fa31072476c3f388db009e3ea49178faa809f00bc41c8f851f46063c02782d1040e3ea2027c661005e20e48ed87e310ca3e147d1807d0fca448c3ef91110fce215404b8bfb04523e947cd954d0182013c26683391f52063c3a694c316a65522078cf8500aa2f1401780f1046a03dc0808c8118d6321401b86952805040601f805501620a0c07d814704ba06a40a58aef133903de0d48f85005e03c40c78bc52abd03c602a805b046a3ed2070c5e5011903661b0837102c50306169964281734fb43f18865036200ac27a9309010e013a04cd20d146201bc54940958946073c0c84029805e00a4048c29b2ca2079a042c05b0395017e5c58f548097026404a8397012500a605c877b0052000400980d900be0fec108875720ce4194025903e80bf021428380d90052004c6698091191225440098ddf1c9603ec5b3818d049e05c471c805f19e50246014801320ca00a40008013010a419c78685270af61b843a1906a810b036405c877b04aa095c014801303a60384078869f299a024404283e704f60304388871319b6300462981790bbd030622f825501f606fc1194085810a045c060409184aa10f400981d302d20fec101831b016a024415f827f005d03c6009906a81c30954108820b02a6038405840d981e2137401480d90026074c835869f0442282a078c02901b200043bd81f301e103660148013017203ec3bd80d90e224634876839d01ee0d6c1ae81d30eae0abc203823f16ce1b1a07bcbc709ba08ba06cc0290ef6036400081ad09ba047206cc77b000206b43044029817206a401480b9077a03640d1941f02f6005407b81cd041a112c01795150202253c20089aa820300a400a844b139649d43f381ef10660c34a7f830b04be0afc00c88f1016a2734080862b020d08863a19064841b01f47c741cd802a1a7c0e6844b00fa3e520e6c68f14be075407d89cf0efe1e5c4e889c50ad6136405880b50042006c477839f073a041a0dcc07d1f2d03de06c877b080e100c0dc918d01ee44f419b41b98ef6068c0dc811d09ba18220dcc3f30e7208820bdc0fb0ef6015414180b1048605ec0e687130ad6064426d81b9037a2a520e6c283037a1dec0bd81cd120105ee01f80fb0e2205ec0fdc25d0321073601f877b080e100c0e681fb01f6083426c8190841b1afc364875483f703ec3bd83cf03f609748eb8190839b1bcc8c680cc834703640d1877b0b1e047407886f3231a4c64876840707e60d7c07b80e104ea13b428241a38ef607ca06cc0d90ef6068c0e683f100a20b020d1c0d90ef6068c0f9c2c1069201420d1c20d02d6068a0d6d4d5198202d20d1c507129e25440a8844b16510366283877b01b2) (ReplayFast.packedGroup 6 0x11e00a898b06062822022c185012a081c0f3402d896609142eb823d02da03ec28c91c100fd0046014800b0006079412480111cd641bc8548ffd0d461f8c432802920de0924016930925ae425c00c8229217616d406d402d81f6064400e84a3266a006200ec0fb03f500460148d22801b27dc4d7802901c2077a005c01d0022000c0f2843d0a0e050c01685530b0e02740e4802f02fa002c0898a15029e0662005c003001600b4017801d013a3fc40088587001a1ac407d843d02a213f42219049211a12cc0b6823d048a146428e85d719f100b6001801d0a0e002c0188011001a1ac4017802d02a22f6c158809f0fc61f6c022844500663c5c67f90a119f642340be822904b2429a019c151056200c404f87e30fb6011422287df012e11ec27e8033032501161588031013e1f7c04b847b024e307c0e48c4f1896064c05c803384523c52016c00303ca00b41138bd90562026a016c00303ca050c51c802d0006429478b8119056234bc327817d0886288c51d8a15080e4122016c0310006513c0c282690fc601ec0ed87db0ff6038c18193b6801741ac001801d002200343588e4903a60ac4015809f009e002c11484b3048a41942eb823d0fbe025c0f28805087a050c83680050d2a1cf4493807f1176419a005c03303a639241588003003a00ac04f87e30fb6013c0f288050892110c21f87fb001a17940298047001601cc13580451e1602ec5d6802d095a1bc4a938876808b00cc0e98e490562000c00e802b013e1f8c3ed804f03ca20142248443087e1fec00685e500a6011c005807309460044786810b00bd00ce786906519a200740e98e490562000c015809f0fc61f6c3f2804f03ca20142248443087e1fec00685e500a6011c005807304ca00cc25187df00221ffc022805f93b2419a022d123012e06c42be954d017e13fc01e863f1119002e0e9826504d6014c0058049008a01b482f8f0b199220f45258bad106e13fc1a24047837601d40238070809f00745e58002808f01240238033999220f40c4400d805e007400c8003006600ac006804f27d61f8c3ed81a720b9013e82f817f20e9003600e802b0032037c001803303a610fc221844903ca20140278f0f19aa3364093926320ea1f8c3ed87fb00e2003400594a10cee2eb4125802c809f00cc8358003003a00cc0f2880500564fac3f187fb00a633440274053aad63112027c03303a60ac400c801d0d3a078415f822d0342037c015800327d61f8c3ed81bb09160794402804f0102000c21f8449008e057a027c02905621a740f080df0056000c9f587e30fb606ec3f288150fce1f3c41987e90fbe025c21f8449000a18f402c826303fe1d243a085a503ae20f444688870fee23f423f8529043222ec40d867100d500f63a0823680670064001801d006612ac44b81dd1cde4e6c6f34033803a12ac00a800303ca09c40418212803f413c00a808d029629bc4c28c9104cd007600e887d003e32240758150803f00a400e8089077a00cc283803d00aa02c4008800303ca27941c2801f13c60c040298951033205740a689b9082a2eac226401f90fa1ac40a589e102b205cc4f58c9109de0aa41349004803b00cc283803d00aa0a0c15f82430022000c21e801d037a4bd434786b10296007c4f0817313d62d9452b90ac803f052c644804f0352017c00f89f080bf13bc0a8814b000607d405187e710660c2402f895d1402101c0b98541141d017e0a880e5003232342a086030251013e0a5899d003f2c3c646401d803a044400181e5028a0e4401e8055048602c4595814d01f60a0c3598ab1023e15e40198507034206f400f89e5135a265c01486e5052e06a41de89b900be105402783a680bf00a41de898106ee000c0f2843f050e0e9c4e9884d0c1a096a00fcc89158e039200ec0290066141c01e805501620684141800303ca00740cc816b04ea24c44a4895112ba1b8c08d8297035232240a88a4912a606f44a683bd087e23f408280e5109223fc1d3401d8006007c00e893503e2252200ec01f05060a5c26c803b003a059200fc283037a05c4019803d00aa02c4121801101f6000c0f2843d033e057426c84dd0076024c00f82a1080e1cd43dd8155054e052c368941b0be20062019c05501620a0c00880fb0006079421e871106aa017c0df806700ca06a401987b52c360664118839d09b2024a019c28300220154058800303ca03ec02f8067087a01e40cc816b006501e60df871100aa02c407d8003087a08c4391839d0296024c0d5815909b604c40fb92fb13e9019e00880550162000c0f280fb050606fc0de83550e22141c01e808900ce1ed43d984e100c6097414e85e10296042499e81c701a24702033c0890006079421e961b01a60662032c5070006079421e8991132e05442218935036e07c406e87b512923cf4783405f98fa02aa027c85b10bd01063a98706807b0154008800303ca10f42c381d5048206640b580330a0e05144a8839b02a21b1c3588138807300a47398deb21624b7c45188651c4e55cc7414011805e00a40018011216200e402a80b10482068403d802903ca033a01cc029000e000c1248011002e513c3f187fb0fb6061401b843f0886112403d84fd024e00e401682ff276d00e60148249289e1f8c3fd87db030a00dcab584fd1afa049c01c802d01ce002c05d86ef00e2)))) (q (q (ReplayFast.packedGroup 6 0xbc03c8029012e466423d8b6e802f003400b88130fc246640174017801a005c158802e802f005c114809503ca003c006802f233206143f388330116011c02980a900de0afc11681a10112019c0018ffa80cf00348cc87e711b6003c03380bf000d005e00b802e817f51dc2a08636812b003c006869d0d2a02540c28019045239a204ac0950452003c0068695017e42bc2be80890342085a05fc00d0d2a08a403384b313b10256006869d0031003e0178015001e005e00680b90031003e08c800f017e4232007c229002e4194009800d214e00bc1588003801a18f434a84b3048a175c11e86b1233201641ee87e70b461cf4419804700a6097c15f800f045a043c04a843b085a000c3df40bf801a4194253848b021a4f047f940bd90da013204cc25f0099000e0018098817703ec0bb40b98006082205bc0fb028d02d607d82bc805300a414540b381f60642055c029216102a600181b4814b03ec13e409f80062cb204ec0290491026e0148166812b03ecad0408b800653fa044c00303f902160148e108107000c4c9408180523ef203fc029219101ee0148d3480f300a47cc407580523bba039c0291bd501c600181f880db00a47df406b8052422a033c029217901960148f5a80c700a4843405f80523ee2029c003061501360018304808f000c18640458052397a021c029212d01060148e26805b00a47fe402b8052321a013c003129d00960148e52803f00a4735401180523082006c02f001a122c086840f20d500368498011053e00a4001801102ea00bc835801308f6025c0f3800d09460b44122823d214a42e485d85d70d461f9c3ef8833003e0094856938103663fe2012c0fb0a3a030c016401f805203ec00181e7005e3f648358013214a1a8c3f187db0fce20cc7d4818505a2128c12285d7217608f4015801f16ca37c485685a3051214741ba83770e46003c12f8a77072a0c140dd81a9157e0b0c163827715b9007e82781e7005e3f648358013214a1a8c3f288150fce20cc3ef8fa9030a018423d8097003e068405b82bf0049007e00181f903fa01bc29b80ff060900368528003003e079c0178fd920d600ac0098bef01461f9440a87e710aa20cc4ff904f1f52009415f822d034207f42a0800d07c1009683580131f5201340f3401fa14a00a4001802f003e41ac0f394250fc61f6c3f39115106655d45ed84f3004a0a943ef847b012e42e400c8ff9217606cc07e938107f600b485640258052000c01780191ff242ec25982a904d6091456a8a7f0bae11840b1401f802a41ac009802f02d200ac00f809f28ee1f9c3f184f317b644543ed80fd1efe06147ff401f9f5206141e14011805e005483584ab2ca500361d182148017000c0468a6f12fd000e00181e500160044006801f087a0104023844301f6074c01f8055039e009401380c9005e010c042808900890096012800b003e00fc006804f02b6017c02980f280bf002c00f8025009e056c141825300060794006804700aa02c4121803f033605740b88a7701f206a489e85c70781015e01280bd00a71c141a8404f807e04dc15c40478016007c01f8055001a02c4008843d0082011c14180fb037e136c0a3808f06c20672023c01f050606f4006843d0022413c005801f008207640d4904f0306267a020c6b10cf2007200fc00d0022000c00a8443003e0104140904f005e3f644cf869520a1010600681a8803f1ac400f400d8006010400a800d011a29bc023868f029626144f5817327da1f9c3f188330fb6070418480a9057e08ac09d40478082003404680150016000c0f2843d00be015c0238065009d011e0148041001a023421e801505fa081453783bd0022002c06a8053008e077c2f785fb130e166c341405380820034046805f00ae10f4001801505fa29bc0f2829712fa018c098811105550036006805280cb0d2c20086c703d207c44b1810f0261013e0278014801b00a42f2800300820ef4008800b01aa079405281630e460d2c1cd806703be24dc0fb81f103d60034159806512cd019e02080a502c60e6c005834b00060ef400880d503ca250c0fb81f103d600344ae897300cb161c0ca81c680a7010400886b100a6000c00a843f089210f417e805f00ae0a5c033826504d60c0c4de832f00ca04c409281f11932035c3ff884b075101960148041002a019c18180110d6210f400182fd00be015c14a85e5077a002c06a81e5022204ac15580651365019e01480110d6210f40018041002a0bf402f8057052e0a542f283bd001603540f2897d00c604c4088812b055625ec032c1df008d018e020805f00ae000c00a843f0016035421e81f10d8e1004203897b0796263202fc01505fe0c044c4405787d60052029c0d90b890106008800b00821ac400e825d0e2a3b52020c0550162002c01f8283002203ec21e81bf0296014c35f8753069a586c02b802501da10dc390804080af00fc02a802700ae0a6420540538022052c14181bd00aa02c4005803f01f6000c0f2843d00a60d7c1b0813f069606440ad80cd00c60a4c0ca933d04ea161c26d94110ada00442c3816901f6002c0c8815b226e128c001843d0ea21f0c36e8407262e06dc279887d2aea2b140c34053837e03ec02a80b10506002c01f819d011617dc04784a300060794a0f802f19a63454a8a8b0f2695013e4bd83031365) (ReplayFast.packedGroup 5 0x90a004c00301610016000828280070154000c001000e000c000804300020014001810d261200b2002c001000604340068041004a442c0224001800a000c000810d001a006405c8e48800b000c000813b021a00349e0801903a23f9a000c003021a003c0068001005e46643f28815000a07940c28009001600540d8857d09e600cc04f8089023e068413080210036008c02e80f9055a01da00ac003021a0034847910b1fe9002e0b7800080130004002800902de419a004c00320ba0434006802f23321f9c41987df0562025c00782232a9a19140458fdc800b000c086800d000200bc15886610d6200146698f8f0b1a083c05280b50e46020c3e1800907e60142002c003021a00348cc87e310ca004c05640018002000c086800d001e0014017809723321f7c005847b094e0052002c02f0006043400691990fbe025c0078005001741b482e82cb20cd0016001810d001a46643f188650562003c23d8013223a51dc59784f5002a001400581851f550056001810d001a46643ef8097001e425445d908e8017004c0078049151200147d590af1a36021a002c003021a00348cc87e711b6003c31e831f0c6d0006001810d001a003c2a980010b0e00541238017005e025c8cc82b10b2a1f7c018802904ca09ac1398047001651dc59785a71fce1c3c04b8003021a00348cc87df008e1f9489187e30fb643cc0078049088a2a24092961f1042226c3a0852b007a211c00281ed1ed20e9407a4047800600340078f4f20da2cd482e40318002083200bc0010006368c2b881a1005e000c086800f001a466415881850fce1f94419881500e201bc0238695153a41b200ac003021a003c006850d002a00c400b802f23320ac4836905d0fce1a541628833013e01bc02340318a1a000c086800d0016129c017909519ee0162005c003021a003c00693c1005e0ac40c29477001623dc27d84f5005200c42a080051ff500c6001810d001a46643f291230fbe44442c9870d001e061404b803108f6027c01e8069066221fc52a88cd2b6e173a014c003021a00348cc87e710660ac41468695008d002e001810d001a4f048cc87df2222002ca748fe6802f00bc001810d001a46648368cad20b900560008003021a00346d1807d037200bc7c68cad2331002e001906d212a129c0d74003802a003400b800b045200a401782b11f56000c0604029801612cc00081e30051002e00c80170476037c02f800d037e052c046800b130a02d48dc405f801a017c05c802e80bf017c0098062805308a400b80610916003400780ab0052004c127821700d600941488065034218f426987df02f20312014c00f001a)) (q (ReplayFast.packedGroup 4 0x6200bc009002e004c002847b1f4a3ea445d80f6803f006c0008003003e016c11a81ca803f00bc000803701461f8c43281e704de05840e795731782070c25180b2803b05c40034009800e053c0044013800e000c1274007800e0024000802f002609740f189d9014202ec00e801f0042054400d826f07a9008600d800b0012001c0068001005e004c12e81e313b202ec00f94250fce20cc59580990125007e0058009000e0004006802f002609740f189d91656024c12f80a1003a13bc05d81d310fa02f40514013801a00bc00c814b0036007c587801303a641947ee8f4f0d3a00d413681792601007e00d8ff920d616c4009401b812200ba009c02f0002004ca8a8bc10946129408180b30332255a00bc097005d00568b58088802300040574007805a00140008003037a007c0038013002e012c008803f002a02140398039030209040cc8026802b0004008803f003e0274154801b023e024c12f800d013a02f400a401f8002016c03f401b813a0aa40038013003601b403a84fd16fa020200dc00f002a06148b58070802300140048001001a003c0038013013a02dc047803b0056004403d825f023e0aa40c2804d106201c200bc00104ba128c003809d0136007c1548bbf10d61fa400ad48f000d003e0d08008801b0afc002400b8006) (q (ReplayFast.packedGroup 2 0x3bac5be81bd1dd90006003801d00060004009800b001200fc64780cb009e029c0ad943300ad003e8328013005e06147c7400d801e00bc0098009001a074c00b90671fba3e3c2be80151235005e832800d80220034007802f0002006c00f94250fca20543f388330fbe005c026805301121a3c3058579022a) (ReplayFast.packedGroup 1 0x5e004c0068169002206140018c710001000e0178013000a0034008818b030a003c59481c51db6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33336 : (runProg 6 (evenMask 217) (s33336,get4 s33336 0) p33336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h72 h82 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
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
  have good : Claims4 f s33336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R (R Z7555 u82 82) u110 110),(R u1 Z3 1)⟩,⟨Z804,(R (R Z4891 u8 8) u72 72),Z804,Z804⟩,⟨Z1543,(R (R Z6064 u70 70) u98 98),Z1543,Z1543⟩,⟨Z2661,(R Z6930 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z177,Z3663,(R Z7762 u98 98),Z177⟩,⟨Z1032,Z5320,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6340 u118 118),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2841,(R Z7033 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u27 Z518 27),Z3860,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1216,Z5496,Z1216,Z1216⟩,⟨Z2137,(R (R (R Z6632 u44 44) u108 108) u110 110),Z2137,Z2137⟩,⟨(R u121 Z2980 121),(R Z7232 u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z684,(R (R Z4790 u8 8) u72 72),Z684,Z684⟩,⟨(R u27 Z1399 27),Z5787,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2451,(R (R Z6786 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3267,(R Z7409 u82 82),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3491,(R (R Z7653 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z830,Z4948,Z830,Z830⟩,⟨(R u27 Z1566 27),(R Z6100 u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2682,(R (R Z6955 u70 70) u82 82),Z2682,Z2682⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3743,(R (R (R Z7818 u44 44) u108 108) u110 110),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5384,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6382 u82 82),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2877,(R (R (R Z7088 u44 44) u82 82) u108 108),Z2877,Z2877⟩⟩,⟨⟨Z566,(R (R Z4011 u8 8) u72 72),Z566,Z566⟩,⟨(R Z1248 u72 72),Z5592,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2219 u108 108),(R (R Z6651 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3091,(R (R Z7277 u44 44) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z724,(R (R Z4810 u8 8) u72 72),Z724,Z724⟩,⟨Z1446,Z5816,Z1446,Z1446⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z6832 u44 44) u108 108),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3283,Z7460,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R (R Z7691 u98 98) u110 110),Z88⟩,⟨Z908,Z5047,Z908,Z908⟩,⟨Z1618,(R Z6178 u82 82),Z1618,Z1618⟩,⟨(R u37 Z2708 37),(R Z6988 u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3776,(R Z7838 u110 110),(R u1 Z417 1)⟩,⟨Z1154,Z5434,Z1154,Z1154⟩,⟨(R u37 Z1881 37),(R Z6510 u110 110),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2931 121),(R (R (R Z7152 u44 44) u108 108) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z608,(R (R Z4747 u8 8) u72 72),Z608,Z608⟩,⟨Z1324,Z5714,Z1324,Z1324⟩,⟨Z2341,(R Z6706 u118 118),Z2341,Z2341⟩,⟨Z3166,(R Z7333 u98 98),Z3166,Z3166⟩⟩,⟨⟨Z754,(R (R Z4849 u8 8) u72 72),Z754,Z754⟩,⟨Z1502,Z5860,Z1502,Z1502⟩,⟨(R (R (R Z2590 u82 82) u98 98) u118 118),(R (R Z6871 u110 110) u118 118),(R (R (R Z2590 u82 82) u98 98) u118 118),(R (R (R Z2590 u82 82) u98 98) u118 118)⟩,⟨Z3315,(R Z7501 u82 82),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R Z7737 u98 98),(R u65 Z127 65)⟩,⟨Z990,Z5177,Z990,Z990⟩,⟨Z1645,Z6288,Z1645,Z1645⟩,⟨Z2806,(R (R (R (R Z7016 u44 44) u70 70) u108 108) u110 110),Z2806,Z2806⟩⟩,⟨⟨Z480,Z3821,Z480,Z480⟩,⟨Z1183,Z5467,Z1183,Z1183⟩,⟨(R u104 (R (R Z2062 u72 72) u103 103) 104),(R (R Z6558 u98 98) u118 118),(R u104 (R (R Z2062 u72 72) u103 103) 104),(R u104 (R (R Z2062 u72 72) u103 103) 104)⟩,⟨(R u57 Z2948 57),(R Z7192 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4767 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1382 91),Z5748,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2404,Z6743,Z2404,Z2404⟩,⟨Z3233,(R (R (R Z7377 u44 44) u108 108) u110 110),Z3233,Z3233⟩⟩,⟨⟨Z775,(R (R Z4870 u8 8) u72 72),Z775,Z775⟩,⟨Z1524,(R (R Z6002 u44 44) u108 108),Z1524,Z1524⟩,⟨Z2645,(R (R (R Z6910 u44 44) u70 70) u108 108),Z2645,Z2645⟩,⟨Z3373,(R (R Z7526 u82 82) u98 98),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3443,(R (R Z7561 u82 82) u118 118),(R u1 Z7 1)⟩,⟨Z810,(R (R Z4898 u8 8) u72 72),Z810,Z810⟩,⟨Z1547,(R (R (R Z6074 u44 44) u70 70) u108 108),Z1547,Z1547⟩,⟨Z2665,(R (R Z6936 u70 70) u98 98),Z2665,Z2665⟩⟩,⟨⟨Z187,Z3670,(R (R Z7767 u98 98) u118 118),Z187⟩,⟨(R Z1036 u82 82),Z5334,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1737 u38 38),(R Z6354 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R Z7046 u44 44) u108 108),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R u27 Z531 27),Z3866,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1224 u8 8),Z5502,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2168 u98 98) u110 110),(R (R Z6638 u44 44) u108 108),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7242 u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z688,(R (R Z4795 u8 8) u72 72),Z688,Z688⟩,⟨(R u27 Z1403 27),Z5800,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u104 Z2470 104),(R (R Z6796 u82 82) u98 98),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3271,(R Z7441 u118 118),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R (R Z7669 u44 44) u108 108),Z35⟩,⟨(R u85 (R u65 Z875 65) 85),Z4988,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1580 91),(R Z6115 u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2687,(R Z6971 u70 70),Z2687,Z2687⟩⟩,⟨⟨(R Z322 u8 8),Z3749,(R (R (R Z7822 u44 44) u108 108) u110 110),(R Z322 u8 8)⟩,⟨Z1107,Z5405,Z1107,Z1107⟩,⟨Z1828,(R (R Z6391 u82 82) u118 118),Z1828,Z1828⟩,⟨Z2892,(R (R Z7092 u82 82) u118 118),Z2892,Z2892⟩⟩,⟨⟨Z577,Z4605,Z577,Z577⟩,⟨(R Z1252 u72 72),Z5606,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2281 37),(R Z6658 u110 110),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3101 u108 108),Z7292,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z731,(R (R Z4822 u8 8) u72 72),Z731,Z731⟩,⟨(R Z1469 u21 21),Z5846,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2548,Z6837,Z2548,Z2548⟩,⟨Z3292,(R (R (R Z7471 u44 44) u108 108) u118 118),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R (R (R Z7712 u44 44) u108 108) u110 110),(R u1 Z92 1)⟩,⟨(R u27 Z945 27),Z5091,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1623,Z6198,Z1623,Z1623⟩,⟨Z2758,(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z434 65),Z3786,(R Z7842 u110 110),(R u65 Z434 65)⟩,⟨Z1158,Z5440,Z1158,Z1158⟩,⟨(R u37 Z1887 37),(R Z6535 u98 98),(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u121 Z2935 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4753 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1331,Z5722,Z1331,Z1331⟩,⟨(R Z2350 u38 38),(R (R Z6717 u70 70) u82 82),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3175,(R (R Z7346 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z760,(R (R Z4854 u8 8) u72 72),Z760,Z760⟩,⟨Z1506,Z5869,Z1506,Z1506⟩,⟨Z2594,Z6876,Z2594,Z2594⟩,⟨Z3320,(R Z7508 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z149,Z3639,(R (R (R Z7750 u44 44) u98 98) u108 108),Z149⟩,⟨Z1000,Z5207,Z1000,Z1000⟩,⟨Z1649,(R Z6310 u98 98),Z1649,Z1649⟩,⟨Z2813,(R (R (R Z7020 u44 44) u70 70) u108 108),Z2813,Z2813⟩⟩,⟨⟨Z486,Z3828,Z486,Z486⟩,⟨(R u85 Z1188 85),Z5472,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2086,(R (R Z6574 u44 44) u108 108),Z2086,Z2086⟩,⟨(R u57 Z2952 57),Z7198,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z671,(R (R Z4773 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1387 91),Z5752,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2415,Z6753,Z2415,Z2415⟩,⟨Z3246,(R (R Z7381 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z780,(R (R Z4875 u8 8) u72 72),Z780,Z780⟩,⟨Z1529,(R Z6007 u110 110),Z1529,Z1529⟩,⟨Z2649,(R Z6915 u70 70),Z2649,Z2649⟩,⟨Z3380,(R (R Z7533 u82 82) u110 110),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R (R Z7565 u82 82) u118 118),(R u1 Z12 1)⟩,⟨Z819,(R (R Z4902 u8 8) u72 72),Z819,Z819⟩,⟨Z1552,(R (R Z6080 u70 70) u110 110),Z1552,Z1552⟩,⟨Z2670,(R Z6945 u70 70),Z2670,Z2670⟩⟩,⟨⟨Z191,Z3716,(R (R Z7778 u44 44) u108 108),Z191⟩,⟨Z1040,Z5367,Z1040,Z1040⟩,⟨Z1787,(R Z6360 u82 82),Z1787,Z1787⟩,⟨Z2860,(R (R Z7061 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u91 Z546 91),Z3875,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1229,Z5506,Z1229,Z1229⟩,⟨Z2188,(R (R (R Z6642 u44 44) u108 108) u118 118),Z2188,Z2188⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7253 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z698,(R (R Z4800 u8 8) u72 72),Z698,Z698⟩,⟨(R u91 Z1423 91),Z5804,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2488,(R Z6802 u82 82),Z2488,Z2488⟩,⟨Z3275,(R (R Z7447 u98 98) u110 110),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3548,(R Z7674 u110 110),(R u1 Z39 1)⟩,⟨Z890,Z5008,Z890,Z890⟩,⟨(R u91 Z1590 91),(R (R Z6142 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2694,(R (R Z6976 u70 70) u110 110),Z2694,Z2694⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3756,(R (R Z7826 u44 44) u108 108),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1111,Z5409,Z1111,Z1111⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z6465 u44 44) u108 108),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u104 Z2902 104),(R (R Z7121 u44 44) u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4733 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5653,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2290 37),(R Z6669 u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3110 57),(R Z7301 u110 110),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z738,(R (R Z4832 u8 8) u72 72),Z738,Z738⟩,⟨Z1476,Z5850,Z1476,Z1476⟩,⟨Z2557,(R (R (R Z6863 u44 44) u108 108) u110 110),Z2557,Z2557⟩,⟨Z3300,(R Z7475 u110 110),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3598,(R (R Z7716 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u91 Z971 91),Z5115,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,(R (R Z6208 u44 44) u108 108),Z1634,Z1634⟩,⟨Z2766,(R (R Z6999 u70 70) u98 98),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z450 65),Z3799,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1174 u21 21),Z5450,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1971 37),(R (R (R Z6543 u44 44) u98 98) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2939 121),(R Z7167 u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z630,(R (R Z4759 u8 8) u72 72),Z630,Z630⟩,⟨(R Z1355 u82 82),Z5735,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2355 u38 38),(R (R Z6725 u70 70) u110 110),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3188,(R (R Z7356 u98 98) u110 110),Z3188,Z3188⟩⟩,⟨⟨Z765,(R (R Z4858 u8 8) u72 72),Z765,Z765⟩,⟨Z1511,(R Z5954 u70 70),Z1511,Z1511⟩,⟨Z2623,(R (R (R Z6894 u44 44) u70 70) u108 108),Z2623,Z2623⟩,⟨Z3327,(R Z7513 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3645,(R (R Z7754 u98 98) u110 110),(R Z162 u8 8)⟩,⟨Z1005,Z5216,Z1005,Z1005⟩,⟨Z1653,(R (R Z6324 u44 44) u108 108),Z1653,Z1653⟩,⟨Z2825,(R (R Z7025 u70 70) u110 110),Z2825,Z2825⟩⟩,⟨⟨Z499,Z3835,Z499,Z499⟩,⟨Z1194,Z5479,Z1194,Z1194⟩,⟨(R (R Z2112 u97 97) u109 109),Z6586,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 Z2956 57),(R Z7203 u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z675,(R (R Z4780 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1391 91),Z5774,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2430 u103 103) u109 109),Z6762,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3258,(R Z7386 u110 110),Z3258,Z3258⟩⟩,⟨⟨Z789,(R (R Z4883 u8 8) u72 72),Z789,Z789⟩,⟨Z1534,(R Z6018 u118 118),Z1534,Z1534⟩,⟨Z2653,(R Z6920 u70 70),Z2653,Z2653⟩,⟨Z3386,(R Z7538 u82 82),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3483,(R Z7640 u118 118),(R u1 Z18 1)⟩,⟨Z826,Z4919,Z826,Z826⟩,⟨(R u27 Z1559 27),(R (R Z6090 u70 70) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2677,(R (R Z6950 u70 70) u82 82),Z2677,Z2677⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3722,(R Z7786 u110 110),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1079 85),Z5376,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1799,(R (R (R Z6375 u44 44) u82 82) u108 108),Z1799,Z1799⟩,⟨Z2868,(R (R Z7075 u44 44) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u91 Z555 91),Z3883,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1236,Z5574,Z1236,Z1236⟩,⟨Z2207,(R (R Z6646 u44 44) u108 108),Z2207,Z2207⟩,⟨Z3052,(R (R Z7273 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4805 u8 8) u72 72),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u91 Z1427 91),Z5812,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2511,(R (R Z6822 u44 44) u108 108),Z2511,Z2511⟩,⟨Z3279,(R Z7452 u98 98),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,(R Z7682 u118 118),(R u1 Z43 1)⟩,⟨Z898,Z5025,Z898,Z898⟩,⟨(R u91 Z1597 91),Z6154,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2698,(R (R Z6982 u70 70) u98 98),Z2698,Z2698⟩⟩,⟨⟨Z406,Z3763,(R (R (R Z7830 u44 44) u108 108) u118 118),Z406⟩,⟨Z1115,Z5417,Z1115,Z1115⟩,⟨(R u104 Z1863 104),Z6478,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2907 u118 118),(R Z7133 u98 98),(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨Z596,(R (R Z4739 u8 8) u72 72),Z596,Z596⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5676,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2332,(R Z6690 u118 118),Z2332,Z2332⟩,⟨(R u121 Z3132 121),(R (R Z7314 u82 82) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z750,(R (R Z4840 u8 8) u72 72),Z750,Z750⟩,⟨(R u85 Z1493 85),Z5854,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2563,(R (R Z6867 u44 44) u108 108),Z2563,Z2563⟩,⟨Z3311,Z7485,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R Z7721 u110 110),(R u65 Z117 65)⟩,⟨(R u91 Z980 91),Z5161,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1641,(R (R Z6268 u44 44) u108 108),Z1641,Z1641⟩,⟨(R Z2776 u38 38),(R Z7004 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z471,Z3814,Z471,Z471⟩,⟨(R u85 Z1178 85),Z5458,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 (R u102 Z2048 102) 104),(R (R Z6547 u98 98) u110 110),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R u121 Z2943 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z643,(R (R Z4763 u8 8) u72 72),Z643,Z643⟩,⟨(R u91 Z1378 91),Z5740,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2392,Z6731,Z2392,Z2392⟩,⟨(R (R Z3209 u110 110) u118 118),(R Z7360 u98 98),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨Z771,(R (R Z4864 u8 8) u72 72),Z771,Z771⟩,⟨Z1515,Z5982,Z1515,Z1515⟩,⟨Z2632,(R (R Z6903 u70 70) u82 82),Z2632,Z2632⟩,⟨Z3352,(R (R Z7519 u82 82) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3654,(R (R Z7758 u98 98) u110 110),(R Z166 u8 8)⟩,⟨Z1011,Z5221,Z1011,Z1011⟩,⟨Z1658,Z6332,Z1658,Z1658⟩,⟨Z2830,(R Z7029 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z509,Z3841,Z509,Z509⟩,⟨Z1206,Z5489,Z1206,Z1206⟩,⟨Z2126,Z6598,Z2126,Z2126⟩,⟨(R u121 Z2976 121),(R (R Z7209 u82 82) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z680,(R (R Z4785 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1395 27),Z5783,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,Z6775,Z2435,Z2435⟩,⟨Z3263,(R (R (R Z7404 u44 44) u82 82) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4887 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1539,(R (R Z6046 u70 70) u82 82),Z1539,Z1539⟩,⟨Z2657,(R (R (R Z6925 u44 44) u70 70) u108 108),Z2657,Z2657⟩,⟨Z3403,(R (R (R (R Z7549 u44 44) u82 82) u108 108) u118 118),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,(R (R Z7556 u82 82) u110 110),(R u1 Z4 1)⟩,⟨Z806,(R (R Z4892 u8 8) u72 72),Z806,Z806⟩,⟨Z1544,(R Z6066 u70 70),Z1544,Z1544⟩,⟨Z2662,(R Z6931 u70 70),Z2662,Z2662⟩⟩,⟨⟨Z181,Z3665,(R (R Z7763 u98 98) u118 118),Z181⟩,⟨Z1033,Z5321,Z1033,Z1033⟩,⟨Z1726,Z6342,Z1726,Z1726⟩,⟨Z2850,(R (R Z7035 u70 70) u118 118),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z520 27),Z3861,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1219,Z5497,Z1219,Z1219⟩,⟨(R Z2141 u44 44),(R (R Z6634 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2981 121),Z7234,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z685,(R (R Z4792 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1400 27),Z5788,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6790 u118 118),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3268,(R (R Z7427 u44 44) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,(R Z7657 u118 118),(R u65 Z26 65)⟩,⟨(R u1 Z840 1),Z4957,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1570 27),Z6111,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2683,(R (R (R Z6956 u70 70) u82 82) u118 118),Z2683,Z2683⟩⟩,⟨⟨(R Z272 u38 38),Z3745,(R (R (R Z7819 u44 44) u108 108) u110 110),(R Z272 u38 38)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5397,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1818,(R Z6384 u82 82),Z1818,Z1818⟩,⟨(R Z2884 u40 40),(R (R Z7089 u82 82) u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z567,(R (R Z4023 u8 8) u72 72),Z567,Z567⟩,⟨Z1249,Z5596,Z1249,Z1249⟩,⟨(R Z2220 u108 108),(R (R Z6652 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3096,(R Z7279 u110 110),Z3096,Z3096⟩⟩,⟨⟨Z726,(R (R Z4811 u8 8) u72 72),Z726,Z726⟩,⟨Z1447,Z5840,Z1447,Z1447⟩,⟨Z2541,(R Z6833 u110 110),Z2541,Z2541⟩,⟨Z3284,(R (R (R Z7468 u44 44) u108 108) u110 110),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3577,(R Z7693 u98 98),(R u1 Z89 1)⟩,⟨Z909,Z5082,Z909,Z909⟩,⟨Z1620,(R Z6179 u82 82),Z1620,Z1620⟩,⟨(R u37 Z2714 37),(R (R Z6989 u70 70) u118 118),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u1 Z421 1),Z3780,(R Z7839 u110 110),(R u1 Z421 1)⟩,⟨Z1155,Z5436,Z1155,Z1155⟩,⟨(R u37 Z1882 37),(R Z6512 u110 110),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2932 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4748 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1327,Z5716,Z1327,Z1327⟩,⟨Z2342,Z6710,Z2342,Z2342⟩,⟨Z3172,(R (R Z7336 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z755,(R (R Z4850 u8 8) u72 72),Z755,Z755⟩,⟨Z1503,Z5861,Z1503,Z1503⟩,⟨(R (R Z2591 u82 82) u98 98),(R Z6872 u110 110),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3316,(R (R Z7502 u82 82) u98 98),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R Z7740 u98 98),(R u65 Z129 65)⟩,⟨Z992,Z5190,Z992,Z992⟩,⟨Z1646,(R Z6293 u82 82),Z1646,Z1646⟩,⟨Z2807,(R (R (R Z7017 u44 44) u70 70) u108 108),Z2807,Z2807⟩⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,⟨Z1184,Z5468,Z1184,Z1184⟩,⟨(R u57 Z2067 57),(R Z6562 u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2949 57),(R (R Z7195 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4768 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1383 91),Z5749,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2405,Z6746,Z2405,Z2405⟩,⟨Z3234,(R (R Z7378 u44 44) u108 108),Z3234,Z3234⟩⟩,⟨⟨Z776,(R (R Z4872 u8 8) u72 72),Z776,Z776⟩,⟨Z1525,(R (R Z6003 u44 44) u108 108),Z1525,Z1525⟩,⟨Z2646,(R (R Z6911 u70 70) u110 110),Z2646,Z2646⟩,⟨Z3375,(R (R Z7529 u82 82) u98 98),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R Z7562 u82 82),(R u1 Z9 1)⟩,⟨Z813,(R (R Z4899 u8 8) u72 72),Z813,Z813⟩,⟨Z1548,(R (R (R Z6075 u44 44) u70 70) u108 108),Z1548,Z1548⟩,⟨Z2666,(R (R (R Z6939 u44 44) u70 70) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R Z188 u72 72),Z3703,(R Z7768 u98 98),(R Z188 u72 72)⟩,⟨(R Z1037 u82 82),Z5341,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1765,(R Z6357 u82 82),Z1765,Z1765⟩,⟨(R Z2857 u103 103),Z7049,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z534,Z3868,Z534,Z534⟩,⟨(R Z1225 u8 8),Z5503,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R Z6639 u44 44) u108 108),(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7248 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z689,(R (R Z4796 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1404 27),Z5801,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2471,(R (R (R Z6799 u44 44) u82 82) u108 108),Z2471,Z2471⟩,⟨Z3272,Z7442,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,(R (R (R Z7670 u44 44) u108 108) u118 118),(R u1 Z36 1)⟩,⟨Z884,Z4993,Z884,Z884⟩,⟨(R u91 Z1584 91),Z6122,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2690,(R (R Z6972 u70 70) u98 98),Z2690,Z2690⟩⟩,⟨⟨(R Z323 u8 8),Z3750,(R (R Z7823 u44 44) u108 108),(R Z323 u8 8)⟩,⟨Z1108,Z5406,Z1108,Z1108⟩,⟨Z1834,(R Z6394 u82 82),Z1834,Z1834⟩,⟨(R u104 Z2893 104),(R Z7093 u82 82),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z579,Z4653,Z579,Z579⟩,⟨(R Z1253 u72 72),Z5611,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2284 37),(R (R Z6662 u110 110) u118 118),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3102 u108 108),(R Z7293 u82 82),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z732,(R (R Z4827 u8 8) u72 72),Z732,Z732⟩,⟨Z1470,Z5847,Z1470,Z1470⟩,⟨Z2551,(R (R (R Z6841 u44 44) u98 98) u108 108),Z2551,Z2551⟩,⟨Z3295,(R (R Z7472 u44 44) u108 108),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R (R Z7713 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u27 Z947 27),Z5093,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1626,(R (R Z6205 u44 44) u108 108),Z1626,Z1626⟩,⟨Z2760,(R (R (R Z6995 u70 70) u98 98) u110 110),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z437 65),Z3787,(R Z7850 u118 118),(R u65 Z437 65)⟩,⟨Z1167,Z5441,Z1167,Z1167⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6536 u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2936 121),(R (R Z7157 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4755 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1345,Z5723,Z1345,Z1345⟩,⟨(R Z2351 u38 38),(R Z6720 u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3176,(R Z7347 u110 110),Z3176,Z3176⟩⟩,⟨⟨Z761,(R (R Z4855 u8 8) u72 72),Z761,Z761⟩,⟨Z1507,Z5870,Z1507,Z1507⟩,⟨Z2600,(R Z6878 u118 118),Z2600,Z2600⟩,⟨Z3321,(R (R Z7509 u82 82) u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z150,Z3641,(R (R (R (R Z7751 u44 44) u98 98) u108 108) u118 118),Z150⟩,⟨Z1001,Z5211,Z1001,Z1001⟩,⟨Z1650,(R Z6312 u98 98),Z1650,Z1650⟩,⟨Z2816,(R (R (R Z7021 u44 44) u70 70) u108 108),Z2816,Z2816⟩⟩,⟨⟨Z488,Z3829,Z488,Z488⟩,⟨(R u85 Z1189 85),Z5475,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2093 121),(R (R Z6575 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),(R Z7199 u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z672,(R (R Z4776 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1388 91),Z5755,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,(R (R Z6757 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3247,(R (R Z7382 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨Z783,(R (R Z4876 u8 8) u72 72),Z783,Z783⟩,⟨Z1530,Z6010,Z1530,Z1530⟩,⟨Z2650,(R Z6916 u70 70),Z2650,Z2650⟩,⟨Z3382,(R Z7535 u82 82),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R Z7566 u82 82),(R u1 Z15 1)⟩,⟨Z822,(R (R Z4903 u8 8) u72 72),Z822,Z822⟩,⟨Z1553,(R Z6084 u70 70),Z1553,Z1553⟩,⟨Z2671,(R (R Z6947 u70 70) u82 82),Z2671,Z2671⟩⟩,⟨⟨(R Z192 u72 72),Z3718,(R (R (R Z7779 u44 44) u108 108) u118 118),(R Z192 u72 72)⟩,⟨(R Z1041 u82 82),Z5369,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1788,(R (R Z6362 u82 82) u98 98),Z1788,Z1788⟩,⟨Z2861,(R Z7062 u110 110),Z2861,Z2861⟩⟩,⟨⟨(R u91 Z548 91),Z3880,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1231,Z5507,Z1231,Z1231⟩,⟨(R Z2193 u44 44),(R (R (R Z6643 u44 44) u108 108) u118 118),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7254 u98 98) u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z700,(R (R Z4802 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1424 91),Z5805,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2490 57),(R (R Z6803 u82 82) u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3276,(R Z7449 u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R (R Z7675 u110 110) u118 118),(R u1 Z40 1)⟩,⟨Z892,Z5011,Z892,Z892⟩,⟨(R u91 Z1591 91),(R (R Z6143 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2695,(R Z6978 u70 70),Z2695,Z2695⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3757,(R (R (R Z7827 u44 44) u108 108) u118 118),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1112,Z5411,Z1112,Z1112⟩,⟨(R u104 Z1850 104),(R (R Z6466 u44 44) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2903,Z7124,Z2903,Z2903⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4735 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5659,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6671 u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3111 57),(R Z7304 u118 118),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z739,(R (R Z4834 u8 8) u72 72),Z739,Z739⟩,⟨(R u85 Z1481 85),Z5851,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2558,(R (R Z6864 u44 44) u108 108),Z2558,Z2558⟩,⟨Z3301,(R (R Z7476 u110 110) u118 118),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,(R (R Z7717 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u91 Z973 91),Z5116,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1635,(R Z6256 u98 98),Z1635,Z1635⟩,⟨Z2768,(R (R Z7000 u70 70) u98 98),Z2768,Z2768⟩⟩,⟨⟨Z455,Z3810,Z455,Z455⟩,⟨(R u85 Z1175 85),Z5452,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1972 37),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2940 121),Z7169,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z631,(R (R Z4760 u8 8) u72 72),Z631,Z631⟩,⟨Z1356,Z5736,Z1356,Z1356⟩,⟨Z2382,(R Z6726 u70 70),Z2382,Z2382⟩,⟨Z3197,(R Z7357 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z766,(R (R Z4859 u8 8) u72 72),Z766,Z766⟩,⟨Z1512,(R Z5956 u70 70),Z1512,Z1512⟩,⟨Z2626,(R (R Z6895 u70 70) u110 110),Z2626,Z2626⟩,⟨Z3337,(R (R (R Z7515 u44 44) u82 82) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3649,(R (R Z7755 u98 98) u110 110),(R Z163 u8 8)⟩,⟨Z1006,Z5217,Z1006,Z1006⟩,⟨Z1654,(R Z6325 u110 110),Z1654,Z1654⟩,⟨Z2827,(R (R Z7026 u70 70) u110 110),Z2827,Z2827⟩⟩,⟨⟨Z506,Z3837,Z506,Z506⟩,⟨Z1199,Z5480,Z1199,Z1199⟩,⟨Z2117,(R Z6590 u118 118),Z2117,Z2117⟩,⟨(R u121 Z2973 121),(R (R Z7205 u82 82) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z676,(R (R Z4781 u8 8) u72 72),Z676,Z676⟩,⟨(R u91 Z1392 91),Z5775,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z6772 u44 44) u108 108),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3259,Z7393,Z3259,Z3259⟩⟩,⟨⟨Z790,(R (R Z4884 u8 8) u72 72),Z790,Z790⟩,⟨Z1535,Z6022,Z1535,Z1535⟩,⟨Z2654,(R Z6921 u70 70),Z2654,Z2654⟩,⟨Z3388,(R (R (R (R Z7546 u44 44) u82 82) u108 108) u110 110),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3486,(R (R (R Z7645 u44 44) u98 98) u108 108),(R u65 Z19 65)⟩,⟨(R Z827 u72 72),Z4928,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1560 27),(R Z6094 u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2678,(R (R (R (R Z6952 u44 44) u70 70) u82 82) u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3724,Z7789,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5377,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R Z6376 u44 44) u82 82) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2870,(R Z7076 u110 110),Z2870,Z2870⟩⟩,⟨⟨(R u91 Z557 91),Z3886,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,Z5576,Z1238,Z1238⟩,⟨Z2211,(R (R Z6647 u44 44) u108 108),Z2211,Z2211⟩,⟨Z3074,(R (R Z7274 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z4806 u8 8) u72 72),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u91 Z1428 91),Z5813,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2516 121),(R Z6823 u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,(R (R Z7454 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,Z7683,(R u1 Z44 1)⟩,⟨Z904,Z5027,Z904,Z904⟩,⟨(R u91 Z1598 91),(R Z6158 u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2699,(R Z6983 u70 70),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z408 1),Z3764,(R (R (R Z7831 u44 44) u108 108) u118 118),(R u1 Z408 1)⟩,⟨(R u85 Z1123 85),Z5425,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6482 u118 118),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 Z2915 57),(R (R Z7134 u98 98) u118 118),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z602,(R (R Z4740 u8 8) u72 72),Z602,Z602⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5677,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2335,Z6694,Z2335,Z2335⟩,⟨(R u121 Z3144 121),(R (R Z7317 u82 82) u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z751,(R (R Z4843 u8 8) u72 72),Z751,Z751⟩,⟨Z1496,Z5857,Z1496,Z1496⟩,⟨Z2565,(R (R Z6868 u44 44) u108 108),Z2565,Z2565⟩,⟨Z3312,(R Z7486 u118 118),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7728,(R u65 Z118 65)⟩,⟨(R u91 Z982 91),Z5163,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1642,Z6274,Z1642,Z1642⟩,⟨(R Z2777 u38 38),(R Z7005 u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z472,Z3816,Z472,Z472⟩,⟨Z1180,Z5460,Z1180,Z1180⟩,⟨(R u104 (R u102 Z2049 102) 104),(R (R Z6548 u98 98) u110 110),(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,⟨(R u121 Z2944 121),(R Z7188 u82 82),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z644,(R (R Z4764 u8 8) u72 72),Z644,Z644⟩,⟨(R u91 Z1379 91),Z5741,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2395,(R Z6734 u82 82),Z2395,Z2395⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7361 u98 98),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z772,(R (R Z4866 u8 8) u72 72),Z772,Z772⟩,⟨Z1516,Z5986,Z1516,Z1516⟩,⟨Z2639,(R Z6905 u70 70),Z2639,Z2639⟩,⟨Z3353,(R Z7520 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3656,(R Z7759 u98 98),(R Z167 u8 8)⟩,⟨Z1021,Z5257,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6334,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2831,(R Z7030 u70 70),Z2831,Z2831⟩⟩,⟨⟨Z510,Z3854,Z510,Z510⟩,⟨Z1208,Z5491,Z1208,Z1208⟩,⟨Z2134,(R (R (R Z6629 u44 44) u108 108) u110 110),Z2134,Z2134⟩,⟨(R u121 Z2977 121),(R Z7213 u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z681,(R (R Z4786 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1396 27),Z5784,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2438,(R Z6776 u118 118),Z2438,Z2438⟩,⟨Z3264,(R (R Z7405 u82 82) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4888 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1540,(R Z6054 u70 70),Z1540,Z1540⟩,⟨Z2658,(R (R Z6926 u70 70) u110 110),Z2658,Z2658⟩,⟨Z3415,(R (R (R Z7550 u44 44) u82 82) u108 108),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R (R Z7558 u82 82) u118 118),(R u1 Z5 1)⟩,⟨Z807,(R (R Z4893 u8 8) u72 72),Z807,Z807⟩,⟨Z1545,(R Z6068 u70 70),Z1545,Z1545⟩,⟨Z2663,(R (R Z6932 u70 70) u82 82),Z2663,Z2663⟩⟩,⟨⟨Z182,Z3666,(R Z7764 u98 98),Z182⟩,⟨Z1034,Z5324,Z1034,Z1034⟩,⟨(R Z1734 u38 38),Z6344,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2853 u103 103) u117 117),(R Z7036 u70 70),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R u27 Z522 27),Z3863,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1222 u8 8),Z5498,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R Z6636 u44 44) u108 108),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z2982 121),(R Z7238 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z686,(R (R Z4793 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1401 27),Z5796,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2460 u40 40) u44 44),(R Z6794 u82 82),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3269,(R (R Z7437 u44 44) u108 108),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R (R (R Z7667 u44 44) u108 108) u110 110),(R u65 Z31 65)⟩,⟨(R Z852 u21 21),Z4965,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1571 27),(R Z6113 u82 82),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2684,(R (R Z6957 u70 70) u82 82),Z2684,Z2684⟩⟩,⟨⟨Z300,Z3746,(R (R (R (R Z7820 u44 44) u108 108) u110 110) u118 118),Z300⟩,⟨Z1095,Z5403,Z1095,Z1095⟩,⟨Z1821,(R (R Z6389 u82 82) u118 118),Z1821,Z1821⟩,⟨Z2890,(R Z7090 u82 82),Z2890,Z2890⟩⟩,⟨⟨Z570,(R (R Z4035 u8 8) u72 72),Z570,Z570⟩,⟨(R Z1250 u72 72),Z5599,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2221 u108 108),(R Z6654 u110 110),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3099 u108 108),(R (R Z7280 u110 110) u118 118),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z728,(R (R Z4812 u8 8) u72 72),Z728,Z728⟩,⟨Z1463,Z5841,Z1463,Z1463⟩,⟨Z2542,Z6834,Z2542,Z2542⟩,⟨Z3285,(R (R Z7469 u44 44) u108 108),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,(R Z7696 u98 98),(R u1 Z90 1)⟩,⟨(R u27 Z938 27),Z5089,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1621,(R Z6193 u98 98),Z1621,Z1621⟩,⟨Z2755,(R Z6990 u70 70),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z424 1),Z3783,(R (R Z7840 u110 110) u118 118),(R u1 Z424 1)⟩,⟨Z1156,Z5437,Z1156,Z1156⟩,⟨(R u37 Z1883 37),Z6526,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2933 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4749 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1329,Z5719,Z1329,Z1329⟩,⟨Z2345,Z6712,Z2345,Z2345⟩,⟨Z3173,Z7339,Z3173,Z3173⟩⟩,⟨⟨Z758,(R (R Z4852 u8 8) u72 72),Z758,Z758⟩,⟨Z1504,Z5862,Z1504,Z1504⟩,⟨(R (R (R Z2592 u82 82) u98 98) u118 118),Z6874,(R (R (R Z2592 u82 82) u98 98) u118 118),(R (R (R Z2592 u82 82) u98 98) u118 118)⟩,⟨Z3317,(R (R (R Z7505 u44 44) u82 82) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R (R (R (R Z7748 u44 44) u98 98) u108 108) u110 110),(R u65 Z130 65)⟩,⟨Z995,Z5191,Z995,Z995⟩,⟨Z1647,(R Z6294 u82 82),Z1647,Z1647⟩,⟨Z2810,(R (R (R Z7018 u44 44) u70 70) u108 108),Z2810,Z2810⟩⟩,⟨⟨Z484,Z3824,Z484,Z484⟩,⟨(R u85 Z1186 85),Z5469,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u57 Z2070 57),(R Z6566 u98 98),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2950 57),(R Z7196 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4769 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1384 91),Z5750,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2406,(R Z6750 u82 82),Z2406,Z2406⟩,⟨Z3240,(R (R Z7379 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨Z777,(R (R Z4873 u8 8) u72 72),Z777,Z777⟩,⟨Z1526,(R Z6005 u110 110),Z1526,Z1526⟩,⟨Z2647,(R Z6913 u70 70),Z2647,Z2647⟩,⟨Z3376,(R (R Z7530 u82 82) u98 98),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3449,(R Z7563 u82 82),(R u1 Z10 1)⟩,⟨Z815,(R (R Z4900 u8 8) u72 72),Z815,Z815⟩,⟨Z1549,(R (R (R Z6076 u44 44) u70 70) u108 108),Z1549,Z1549⟩,⟨Z2667,(R (R Z6940 u70 70) u110 110),Z2667,Z2667⟩⟩,⟨⟨(R Z189 u72 72),Z3706,(R (R (R Z7776 u44 44) u108 108) u110 110),(R Z189 u72 72)⟩,⟨(R Z1038 u82 82),Z5364,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1773,(R Z6358 u82 82),Z1773,Z1773⟩,⟨(R (R Z2858 u103 103) u117 117),(R Z7054 u82 82),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u91 Z541 91),Z3873,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1227 u8 8),Z5504,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2170,(R (R Z6640 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7250 u44 44) u98 98) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z690,(R (R Z4797 u8 8) u72 72),Z690,Z690⟩,⟨(R u91 Z1421 91),Z5802,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u104 Z2481 104),(R (R Z6800 u82 82) u110 110),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3273,(R Z7444 u98 98),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R (R Z7671 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z885,Z5001,Z885,Z885⟩,⟨(R u91 Z1585 91),(R Z6131 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2691,(R Z6973 u70 70),Z2691,Z2691⟩⟩,⟨⟨(R Z324 u8 8),Z3752,(R (R (R Z7824 u44 44) u108 108) u118 118),(R Z324 u8 8)⟩,⟨Z1109,Z5407,Z1109,Z1109⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6396 u82 82),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2894,(R (R Z7111 u44 44) u108 108),Z2894,Z2894⟩⟩,⟨⟨Z582,Z4669,Z582,Z582⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5638,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),(R Z6666 u110 110),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3103 u108 108),Z7296,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z733,(R (R Z4829 u8 8) u72 72),Z733,Z733⟩,⟨(R Z1473 u21 21),Z5848,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2553,(R (R Z6842 u98 98) u110 110),Z2553,Z2553⟩,⟨Z3296,(R (R Z7473 u44 44) u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,(R (R Z7714 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u27 Z954 27),Z5098,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1628,(R (R Z6206 u44 44) u108 108),Z1628,Z1628⟩,⟨Z2762,(R (R Z6996 u70 70) u98 98),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),Z3789,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1169 u21 21),Z5442,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1969 37),(R (R (R Z6541 u44 44) u98 98) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2937 121),(R Z7159 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z618,(R (R Z4756 u8 8) u72 72),Z618,Z618⟩,⟨Z1352,Z5724,Z1352,Z1352⟩,⟨(R Z2353 u38 38),(R Z6722 u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3178,Z7351,Z3178,Z3178⟩⟩,⟨⟨Z763,(R (R Z4856 u8 8) u72 72),Z763,Z763⟩,⟨Z1508,Z5871,Z1508,Z1508⟩,⟨Z2616,Z6879,Z2616,Z2616⟩,⟨Z3322,(R Z7511 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z151,Z3642,(R (R (R Z7752 u44 44) u98 98) u108 108),Z151⟩,⟨Z1002,Z5212,Z1002,Z1002⟩,⟨Z1651,(R (R Z6322 u44 44) u108 108),Z1651,Z1651⟩,⟨Z2819,(R (R Z7023 u70 70) u110 110),Z2819,Z2819⟩⟩,⟨⟨Z492,Z3830,Z492,Z492⟩,⟨(R u85 Z1190 85),Z5477,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2100 121),(R (R Z6576 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2954 57),Z7200,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z673,(R (R Z4777 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1389 91),Z5757,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R Z6758 u110 110),Z2427,Z2427⟩,⟨Z3251,(R Z7384 u110 110),Z3251,Z3251⟩⟩,⟨⟨Z784,(R (R Z4881 u8 8) u72 72),Z784,Z784⟩,⟨Z1531,Z6014,Z1531,Z1531⟩,⟨Z2651,(R Z6917 u70 70),Z2651,Z2651⟩,⟨Z3384,(R (R Z7536 u82 82) u118 118),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R Z7633 u98 98),(R u1 Z16 1)⟩,⟨(R Z824 u72 72),Z4912,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1554 27),(R Z6086 u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2672,(R (R Z6948 u70 70) u82 82),Z2672,Z2672⟩⟩,⟨⟨(R Z193 u72 72),Z3719,(R (R Z7780 u44 44) u108 108),(R Z193 u72 72)⟩,⟨(R u85 Z1069 85),Z5370,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1789,(R Z6366 u82 82),Z1789,Z1789⟩,⟨Z2863,Z7064,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z550 91),Z3881,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,Z5536,Z1232,Z1232⟩,⟨(R Z2194 u44 44),(R (R (R Z6644 u44 44) u108 108) u118 118),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7258 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z703,(R (R Z4803 u8 8) u72 72),Z703,Z703⟩,⟨(R u91 Z1425 91),Z5808,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2493 57),(R Z6804 u82 82),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3277,(R (R Z7450 u98 98) u118 118),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3551,(R Z7676 u110 110),(R u1 Z41 1)⟩,⟨Z894,Z5015,Z894,Z894⟩,⟨(R u91 Z1592 91),(R (R Z6144 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2696,(R (R Z6979 u70 70) u118 118),Z2696,Z2696⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3760,(R (R Z7828 u44 44) u108 108),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1113,Z5412,Z1113,Z1113⟩,⟨(R u104 Z1851 104),(R (R Z6467 u44 44) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 Z2904 104),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z592,(R (R Z4736 u8 8) u72 72),Z592,Z592⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5660,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2299,(R Z6672 u110 110),Z2299,Z2299⟩,⟨(R u57 Z3112 57),(R Z7311 u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z747,(R (R Z4837 u8 8) u72 72),Z747,Z747⟩,⟨(R u85 Z1487 85),Z5852,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2560,(R (R Z6865 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3302,(R Z7477 u110 110),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3603,(R Z7719 u110 110),(R u65 Z115 65)⟩,⟨(R u91 Z977 91),Z5127,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1636,(R (R Z6266 u44 44) u108 108),Z1636,Z1636⟩,⟨Z2771,(R (R (R Z7002 u44 44) u70 70) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,⟨(R u85 Z1176 85),Z5454,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1973 37),(R (R Z6545 u98 98) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2941 121),Z7177,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z640,(R (R Z4761 u8 8) u72 72),Z640,Z640⟩,⟨(R Z1357 u82 82),Z5737,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2388,(R Z6729 u70 70),Z2388,Z2388⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7358 u98 98),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z768,(R (R Z4862 u8 8) u72 72),Z768,Z768⟩,⟨Z1513,Z5970,Z1513,Z1513⟩,⟨Z2627,(R Z6901 u70 70),Z2627,Z2627⟩,⟨Z3341,(R (R Z7516 u82 82) u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3652,(R (R (R Z7756 u98 98) u110 110) u118 118),(R Z164 u8 8)⟩,⟨Z1007,Z5218,Z1007,Z1007⟩,⟨Z1656,(R Z6326 u110 110),Z1656,Z1656⟩,⟨Z2828,(R Z7027 u70 70),Z2828,Z2828⟩⟩,⟨⟨Z507,Z3839,Z507,Z507⟩,⟨Z1201,Z5482,Z1201,Z1201⟩,⟨Z2122,(R Z6592 u118 118),Z2122,Z2122⟩,⟨(R u121 Z2974 121),(R Z7206 u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z678,(R (R Z4783 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1393 91),Z5776,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2433 u103 103),(R Z6773 u110 110),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3260,(R Z7400 u82 82),Z3260,Z3260⟩⟩,⟨⟨Z793,(R (R Z4885 u8 8) u72 72),Z793,Z793⟩,⟨Z1536,(R Z6030 u70 70),Z1536,Z1536⟩,⟨Z2655,(R (R Z6922 u70 70) u98 98),Z2655,Z2655⟩,⟨Z3390,(R (R (R Z7547 u44 44) u82 82) u108 108),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R (R Z7646 u98 98) u110 110),(R u65 Z21 65)⟩,⟨(R Z828 u72 72),Z4946,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1564 27),(R Z6096 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2680,(R (R (R Z6953 u70 70) u82 82) u110 110),Z2680,Z2680⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3739,Z7793,(R (R Z269 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5378,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6378 u82 82) u110 110),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2872,(R (R Z7085 u82 82) u98 98),Z2872,Z2872⟩⟩,⟨⟨Z560,Z3887,Z560,Z560⟩,⟨Z1240,Z5587,Z1240,Z1240⟩,⟨Z2214,(R (R Z6648 u44 44) u108 108),Z2214,Z2214⟩,⟨(R Z3075 u44 44),(R (R (R Z7275 u44 44) u108 108) u118 118),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z4807 u8 8) u72 72),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u91 Z1429 91),Z5814,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2523 121),Z6824,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3281,(R Z7455 u110 110),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R Z7685 u118 118),(R u1 Z45 1)⟩,⟨Z905,Z5042,Z905,Z905⟩,⟨Z1606,Z6174,Z1606,Z1606⟩,⟨(R u37 Z2703 37),(R (R (R Z6985 u44 44) u70 70) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3774,(R (R Z7832 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u118 118),Z5431,(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨(R u37 Z1879 37),(R (R Z6506 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2929 57),(R (R Z7138 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z603,(R (R Z4742 u8 8) u72 72),Z603,Z603⟩,⟨Z1307,Z5710,Z1307,Z1307⟩,⟨Z2336,Z6698,Z2336,Z2336⟩,⟨Z3158,(R Z7318 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z752,(R (R Z4845 u8 8) u72 72),Z752,Z752⟩,⟨Z1500,Z5858,Z1500,Z1500⟩,⟨(R (R Z2588 u98 98) u118 118),(R Z6869 u110 110),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,⟨Z3313,(R Z7487 u118 118),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3616,(R (R (R Z7734 u44 44) u98 98) u108 108),(R u65 Z125 65)⟩,⟨Z985,Z5175,Z985,Z985⟩,⟨Z1643,Z6278,Z1643,Z1643⟩,⟨(R Z2778 u38 38),(R (R Z7006 u70 70) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z475,Z3817,Z475,Z475⟩,⟨Z1181,Z5461,Z1181,Z1181⟩,⟨(R u104 (R u102 Z2051 102) 104),(R Z6550 u98 98),(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,⟨(R u121 Z2945 121),Z7190,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z647,(R (R Z4765 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1380 91),Z5742,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2398,(R (R Z6741 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3211,(R (R Z7363 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z773,(R (R Z4867 u8 8) u72 72),Z773,Z773⟩,⟨Z1517,Z5994,Z1517,Z1517⟩,⟨Z2642,(R Z6906 u70 70),Z2642,Z2642⟩,⟨Z3359,(R (R (R (R Z7524 u44 44) u82 82) u98 98) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3658,(R (R Z7760 u98 98) u118 118),Z175⟩,⟨Z1022,Z5299,Z1022,Z1022⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6337 u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2837,(R (R Z7031 u70 70) u118 118),Z2837,Z2837⟩⟩,⟨⟨Z511,Z3858,Z511,Z511⟩,⟨Z1210,Z5494,Z1210,Z1210⟩,⟨Z2135,(R (R (R Z6630 u44 44) u108 108) u110 110),Z2135,Z2135⟩,⟨(R u121 Z2978 121),(R Z7214 u82 82),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z682,(R (R Z4787 u8 8) u72 72),Z682,Z682⟩,⟨(R u27 Z1397 27),Z5785,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2439,Z6777,Z2439,Z2439⟩,⟨Z3265,(R Z7407 u82 82),Z3265,Z3265⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4889 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1541,(R Z6058 u70 70),Z1541,Z1541⟩,⟨Z2659,(R Z6928 u70 70),Z2659,Z2659⟩,⟨Z3417,(R (R (R Z7551 u44 44) u82 82) u108 108),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R Z7560 u82 82),(R u1 Z6 1)⟩,⟨Z809,(R (R Z4896 u8 8) u72 72),Z809,Z809⟩,⟨Z1546,(R (R (R Z6073 u44 44) u70 70) u108 108),Z1546,Z1546⟩,⟨Z2664,(R Z6935 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z183,Z3668,(R Z7765 u98 98),Z183⟩,⟨Z1035,Z5326,Z1035,Z1035⟩,⟨(R Z1735 u38 38),Z6348,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2855 u103 103) u117 117),Z7042,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨(R u27 Z524 27),Z3864,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1223,Z5500,Z1223,Z1223⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R Z6637 u44 44) u108 108),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨Z2998,(R (R Z7241 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z687,(R (R Z4794 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1402 27),Z5798,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 Z2469 104),(R Z6795 u82 82),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3270,(R Z7438 u110 110),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3508,(R (R Z7668 u44 44) u108 108),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4982,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1572 27),(R Z6114 u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2686,(R (R Z6958 u70 70) u82 82),Z2686,Z2686⟩⟩,⟨⟨(R Z321 u8 8),Z3747,(R (R (R Z7821 u44 44) u108 108) u110 110),(R Z321 u8 8)⟩,⟨Z1106,Z5404,Z1106,Z1106⟩,⟨Z1822,(R (R Z6390 u82 82) u118 118),Z1822,Z1822⟩,⟨(R u104 Z2891 104),(R Z7091 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z576,Z4107,Z576,Z576⟩,⟨(R Z1251 u72 72),Z5602,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2278 37),(R Z6656 u110 110),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3100,(R Z7282 u110 110),Z3100,Z3100⟩⟩,⟨⟨Z729,(R (R Z4815 u8 8) u72 72),Z729,Z729⟩,⟨(R Z1468 u21 21),Z5842,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2547,Z6835,Z2547,Z2547⟩,⟨Z3291,(R (R Z7470 u44 44) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R (R Z7698 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u27 Z941 27),Z5090,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1622,(R Z6194 u98 98),Z1622,Z1622⟩,⟨Z2757,(R (R Z6992 u70 70) u98 98),Z2757,Z2757⟩⟩,⟨⟨Z429,Z3784,(R (R Z7841 u110 110) u118 118),Z429⟩,⟨Z1157,Z5439,Z1157,Z1157⟩,⟨(R u37 Z1885 37),(R Z6534 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),(R (R (R Z7155 u44 44) u108 108) u118 118),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4752 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1330,Z5721,Z1330,Z1330⟩,⟨Z2348,(R Z6714 u70 70),Z2348,Z2348⟩,⟨Z3174,(R Z7343 u98 98),Z3174,Z3174⟩⟩,⟨⟨Z759,(R (R Z4853 u8 8) u72 72),Z759,Z759⟩,⟨Z1505,Z5863,Z1505,Z1505⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6875 u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3318,(R (R Z7506 u82 82) u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R (R (R Z7749 u44 44) u98 98) u108 108),Z141⟩,⟨Z999,Z5192,Z999,Z999⟩,⟨Z1648,(R Z6295 u82 82),Z1648,Z1648⟩,⟨Z2811,(R (R (R (R Z7019 u44 44) u70 70) u108 108) u118 118),Z2811,Z2811⟩⟩,⟨⟨Z485,Z3825,Z485,Z485⟩,⟨(R u85 Z1187 85),Z5470,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u57 Z2074 57),(R (R Z6573 u44 44) u108 108),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2951 57),Z7197,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4771 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1385 91),Z5751,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2414,Z6752,Z2414,Z2414⟩,⟨Z3245,(R (R (R Z7380 u44 44) u108 108) u118 118),Z3245,Z3245⟩⟩,⟨⟨Z778,(R (R Z4874 u8 8) u72 72),Z778,Z778⟩,⟨Z1528,(R Z6006 u110 110),Z1528,Z1528⟩,⟨Z2648,(R (R Z6914 u70 70) u118 118),Z2648,Z2648⟩,⟨Z3378,(R (R (R Z7532 u44 44) u82 82) u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3463,(R (R Z7564 u82 82) u118 118),(R u1 Z11 1)⟩,⟨Z816,(R (R Z4901 u8 8) u72 72),Z816,Z816⟩,⟨Z1550,(R (R Z6078 u70 70) u110 110),Z1550,Z1550⟩,⟨Z2668,(R Z6942 u70 70),Z2668,Z2668⟩⟩,⟨⟨(R Z190 u72 72),Z3710,(R (R Z7777 u44 44) u108 108),(R Z190 u72 72)⟩,⟨(R Z1039 u82 82),Z5366,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1786,(R Z6359 u82 82),Z1786,Z1786⟩,⟨Z2859,Z7057,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z544 91),Z3874,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1228,Z5505,Z1228,Z1228⟩,⟨Z2181,(R (R (R Z6641 u44 44) u108 108) u118 118),Z2181,Z2181⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7251 u98 98) u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z691,(R (R Z4798 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1422 91),Z5803,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2484 u108 108) u110 110),(R Z6801 u82 82),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3274,(R (R (R Z7446 u44 44) u98 98) u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R (R Z7672 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z887,Z5003,Z887,Z887⟩,⟨(R u91 Z1586 91),(R (R Z6141 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2693,(R (R (R Z6975 u44 44) u70 70) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z326,Z3754,(R (R Z7825 u44 44) u108 108),Z326⟩,⟨Z1110,Z5408,Z1110,Z1110⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6398 u82 82),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u104 Z2895 104),Z7114,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z588 u44 44),Z4671,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5641,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2287 37),(R Z6668 u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3106 57),(R (R Z7300 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z735,(R (R Z4831 u8 8) u72 72),Z735,Z735⟩,⟨(R u85 Z1475 85),Z5849,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2554,(R (R Z6849 u44 44) u108 108),Z2554,Z2554⟩,⟨Z3297,(R Z7474 u110 110),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R (R (R Z7715 u44 44) u108 108) u118 118),(R u1 Z101 1)⟩,⟨(R u91 Z967 91),Z5099,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1629,(R (R Z6207 u44 44) u108 108),Z1629,Z1629⟩,⟨Z2764,(R (R Z6997 u70 70) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z443 65),Z3792,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1170 u21 21),Z5443,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1970 37),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2938 121),(R Z7162 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z619,(R (R Z4757 u8 8) u72 72),Z619,Z619⟩,⟨(R Z1354 u82 82),Z5734,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R Z2354 u38 38),(R (R (R Z6724 u44 44) u70 70) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3181,(R (R (R Z7355 u44 44) u98 98) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z764,(R (R Z4857 u8 8) u72 72),Z764,Z764⟩,⟨Z1509,Z5872,Z1509,Z1509⟩,⟨Z2618,Z6883,Z2618,Z2618⟩,⟨Z3326,(R (R Z7512 u82 82) u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3644,(R (R (R Z7753 u44 44) u98 98) u108 108),Z161⟩,⟨Z1004,Z5213,Z1004,Z1004⟩,⟨Z1652,(R (R Z6323 u44 44) u108 108),Z1652,Z1652⟩,⟨Z2824,(R (R (R Z7024 u70 70) u110 110) u118 118),Z2824,Z2824⟩⟩,⟨⟨Z496,Z3833,Z496,Z496⟩,⟨Z1193,Z5478,Z1193,Z1193⟩,⟨(R u121 Z2106 121),(R Z6578 u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),Z7201,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z674,(R (R Z4778 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1390 91),Z5771,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2429 u103 103) u109 109),Z6760,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3257,(R (R Z7385 u110 110) u118 118),Z3257,Z3257⟩⟩,⟨⟨Z787,(R (R Z4882 u8 8) u72 72),Z787,Z787⟩,⟨Z1533,Z6016,Z1533,Z1533⟩,⟨Z2652,(R (R Z6918 u70 70) u82 82),Z2652,Z2652⟩,⟨Z3385,(R Z7537 u82 82),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3479,(R (R Z7636 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R Z825 u72 72),Z4917,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1558 27),(R Z6088 u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2673,(R (R (R Z6949 u70 70) u82 82) u98 98),Z2673,Z2673⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3721,(R (R Z7781 u44 44) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1070 85),Z5372,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1791,(R (R (R Z6374 u44 44) u82 82) u108 108),Z1791,Z1791⟩,⟨Z2866,(R Z7068 u82 82),Z2866,Z2866⟩⟩,⟨⟨(R u91 Z554 91),Z3882,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,Z5572,Z1234,Z1234⟩,⟨(R Z2195 u44 44),(R (R Z6645 u44 44) u108 108),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7272 u44 44) u108 108) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z709,(R (R Z4804 u8 8) u72 72),Z709,Z709⟩,⟨(R u91 Z1426 91),Z5811,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2497 57),(R Z6805 u82 82),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3278,(R Z7451 u98 98),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,Z7678,(R u1 Z42 1)⟩,⟨Z896,Z5022,Z896,Z896⟩,⟨(R u91 Z1596 91),Z6151,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2697,(R Z6980 u70 70),Z2697,Z2697⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3762,(R (R Z7829 u44 44) u108 108),(R (R Z352 u69 69) u103 103)⟩,⟨Z1114,Z5416,Z1114,Z1114⟩,⟨Z1854,(R (R Z6468 u44 44) u108 108),Z1854,Z1854⟩,⟨(R u104 Z2905 104),(R (R Z7131 u98 98) u110 110),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z593,(R (R Z4738 u8 8) u72 72),Z593,Z593⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5661,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2330,Z6674,Z2330,Z2330⟩,⟨(R u57 Z3118 57),(R (R (R Z7313 u44 44) u82 82) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z749,(R (R Z4838 u8 8) u72 72),Z749,Z749⟩,⟨(R u85 Z1488 85),Z5853,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2561,(R (R (R Z6866 u44 44) u108 108) u118 118),Z2561,Z2561⟩,⟨Z3303,(R Z7483 u118 118),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R (R Z7720 u110 110) u118 118),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),Z5151,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1640,(R (R Z6267 u44 44) u108 108),Z1640,Z1640⟩,⟨(R Z2774 u38 38),(R (R Z7003 u70 70) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z463,Z3813,Z463,Z463⟩,⟨(R u85 Z1177 85),Z5455,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1974 37),(R (R Z6546 u98 98) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2942 121),(R Z7178 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z642,(R (R Z4762 u8 8) u72 72),Z642,Z642⟩,⟨(R u27 Z1377 27),Z5739,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2389,(R Z6730 u70 70),Z2389,Z2389⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R Z7359 u98 98) u118 118),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z770,(R (R Z4863 u8 8) u72 72),Z770,Z770⟩,⟨Z1514,(R Z5974 u82 82),Z1514,Z1514⟩,⟨Z2630,(R Z6902 u70 70),Z2630,Z2630⟩,⟨Z3351,(R Z7518 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z165,Z3653,(R (R Z7757 u98 98) u110 110),Z165⟩,⟨Z1008,Z5219,Z1008,Z1008⟩,⟨Z1657,(R Z6327 u110 110),Z1657,Z1657⟩,⟨Z2829,(R (R Z7028 u70 70) u118 118),Z2829,Z2829⟩⟩,⟨⟨Z508,Z3840,Z508,Z508⟩,⟨Z1202,Z5488,Z1202,Z1202⟩,⟨Z2124,Z6594,Z2124,Z2124⟩,⟨(R u121 Z2975 121),(R (R (R Z7208 u44 44) u82 82) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z679,(R (R Z4784 u8 8) u72 72),Z679,Z679⟩,⟨Z1394,Z5780,Z1394,Z1394⟩,⟨(R (R Z2434 u103 103) u109 109),Z6774,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3262,(R Z7402 u82 82),Z3262,Z3262⟩⟩,⟨⟨Z796,(R (R Z4886 u8 8) u72 72),Z796,Z796⟩,⟨Z1537,(R Z6042 u70 70),Z1537,Z1537⟩,⟨Z2656,(R Z6923 u70 70),Z2656,Z2656⟩,⟨Z3401,(R (R (R Z7548 u44 44) u82 82) u108 108),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7648 u98 98),(R u65 Z22 65)⟩,⟨(R Z829 u72 72),Z4947,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1565 27),(R Z6098 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2681,(R (R Z6954 u70 70) u82 82),Z2681,Z2681⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3742,(R Z7794 u118 118),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5379,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6380 u82 82) u110 110),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2874,(R Z7086 u82 82),Z2874,Z2874⟩⟩,⟨⟨Z565,(R (R Z3979 u8 8) u72 72),Z565,Z565⟩,⟨Z1242,Z5589,Z1242,Z1242⟩,⟨(R Z2217 u108 108),(R (R Z6650 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3076 u44 44),(R (R Z7276 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z4809 u8 8) u72 72),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u91 Z1430 91),Z5815,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2529 121),(R Z6826 u118 118),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3282,(R Z7458 u118 118),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R (R (R Z7690 u44 44) u98 98) u108 108),(R u65 Z63 65)⟩,⟨Z906,Z5043,Z906,Z906⟩,⟨Z1614,(R Z6177 u82 82),Z1614,Z1614⟩,⟨(R u37 Z2706 37),(R (R Z6986 u70 70) u110 110),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u1 Z415 1),Z3775,(R (R Z7837 u110 110) u118 118),(R u1 Z415 1)⟩,⟨Z1148,Z5432,Z1148,Z1148⟩,⟨(R u37 Z1880 37),(R (R Z6508 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2930 121),(R Z7139 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z605,(R (R Z4745 u8 8) u72 72),Z605,Z605⟩,⟨Z1318,Z5713,Z1318,Z1318⟩,⟨Z2339,Z6700,Z2339,Z2339⟩,⟨Z3161,(R Z7319 u82 82),Z3161,Z3161⟩⟩,⟨⟨Z753,(R (R Z4847 u8 8) u72 72),Z753,Z753⟩,⟨Z1501,Z5859,Z1501,Z1501⟩,⟨(R (R Z2589 u82 82) u118 118),(R Z6870 u110 110),(R (R Z2589 u82 82) u118 118),(R (R Z2589 u82 82) u118 118)⟩,⟨Z3314,Z7488,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R (R Z7735 u98 98) u110 110),(R u65 Z126 65)⟩,⟨Z989,Z5176,Z989,Z989⟩,⟨Z1644,Z6286,Z1644,Z1644⟩,⟨(R Z2779 u38 38),(R Z7008 u70 70),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z478,Z3820,Z478,Z478⟩,⟨Z1182,Z5462,Z1182,Z1182⟩,⟨(R u104 Z2054 104),(R Z6554 u98 98),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u57 Z2947 57),Z7191,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4766 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1381 91),Z5747,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,(R Z6742 u110 110),Z2401,Z2401⟩,⟨Z3219,(R Z7367 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z774,(R (R Z4869 u8 8) u72 72),Z774,Z774⟩,⟨Z1518,(R (R Z6001 u44 44) u108 108),Z1518,Z1518⟩,⟨Z2644,(R (R Z6907 u70 70) u98 98),Z2644,Z2644⟩,⟨Z3372,(R (R (R Z7525 u82 82) u98 98) u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z176,Z3661,(R Z7761 u98 98),Z176⟩,⟨Z1025,Z5317,Z1025,Z1025⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6339 u118 118),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2839,(R Z7032 u70 70),Z2839,Z2839⟩⟩,⟨⟨(R u27 Z515 27),Z3859,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1212,Z5495,Z1212,Z1212⟩,⟨Z2136,(R (R (R Z6631 u44 44) u108 108) u110 110),Z2136,Z2136⟩,⟨(R u121 Z2979 121),(R (R Z7231 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z683,(R (R Z4788 u8 8) u72 72),Z683,Z683⟩,⟨(R u27 Z1398 27),Z5786,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2445,(R Z6779 u82 82),Z2445,Z2445⟩,⟨Z3266,(R (R Z7408 u82 82) u118 118),Z3266,Z3266⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4890 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1542,(R (R Z6062 u70 70) u98 98),Z1542,Z1542⟩,⟨Z2660,(R (R Z6929 u70 70) u118 118),Z2660,Z2660⟩,⟨Z3425,(R (R (R Z7554 u82 82) u110 110) u118 118),Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33336 ok33336)
