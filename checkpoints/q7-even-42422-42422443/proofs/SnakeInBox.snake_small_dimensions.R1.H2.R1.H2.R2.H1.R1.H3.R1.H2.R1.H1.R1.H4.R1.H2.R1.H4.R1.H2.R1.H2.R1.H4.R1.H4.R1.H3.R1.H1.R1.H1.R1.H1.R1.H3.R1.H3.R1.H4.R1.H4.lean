import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s31755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 103915728511141) (lf 12013600776) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302181903) (lf 8559982881516640485388) (lf 5302181903) (lf 5302181903)) (node (lf 8657952873) (lf 130857453863016) (lf 8657952873) (lf 8657952873))) (node (node (lf 11745222791) (lf 1135009370007896122) (lf 11745222791) (lf 11745222791)) (node (lf 12416622757) (lf 1112485875990003748) (lf 12416622757) (lf 12416622757)) (node (lf 14967070875) (lf 9445804899425009385484) (lf 14967070875) (lf 14967070875)) (node (lf 9445854497302812360888) (lf 8707908152260916215888) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 900814493943431196) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 1062963873282097232) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490653) (lf 9445777878926756741134) (lf 141302345490653) (lf 141302345490653)) (lf 2105473)) (node (node (lf 88255274414894044227608610) (lf 9372080988917983051816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 103363220307976) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 8781442902787499622436) (lf 8121032745) (lf 8121032745)) (lf 3440943))) (node (node (node (lf 89070240874630) (lf 1134990678310223896) (lf 89070240874630) (lf 89070240874630)) (node (lf 61026184060943) (lf 806222408020246540) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448521) (lf 108861046964236) (lf 14027448521) (lf 14027448521)) (node (lf 13577380159482921549872) (lf 8191291214212866113584) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 936845489046913160) (lf 1026937272601968724) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1564839) (lf 16577511494) (lf 1564839) (lf 1564839)) (node (lf 139103053766869) (lf 7674584203072756809742) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846119099) (lf 9445777922907221852254) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861581) (lf 9298023790048298139676) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021021) (lf 1112519965414375528) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772442787) (lf 140747824168986) (lf 15772442787) (lf 15772442787)) (lf 8658034753)) (node (node (lf 6912598055) (lf 8265096202707324796972) (lf 6912598055) (lf 6912598055)) (node (lf 127007083520135) (lf 7305757404690416893960) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 8781641061171104284708) (lf 1925227) (lf 1925227)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 810734803673841694) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 1071933684510515212) (lf 35737416622125) (lf 35737416622125)) (node (lf 2007253) (lf 9445525676248111906828) (lf 2007253) (lf 2007253)) (node (lf 2007157) (lf 8560181066288524214332) (lf 2007157) (lf 2007157))) (node (node (lf 116560313385106) (lf 6346382606463792283672) (lf 116560313385106) (lf 116560313385106)) (node (lf 12953526453) (lf 1112492473865175088) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 6936768483318561112078) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719085)) (node (node (lf 14966579351) (lf 1144024267119116318) (lf 14966579351) (lf 14966579351)) (node (lf 4362592303) (lf 9445363544462503018504) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079461) (lf 8117504225823265783834) (lf 134706081079461) (lf 134706081079461)) (lf 1157564758855778496)) (node (node (lf 57727112224777) (lf 1144024269400817728) (lf 57727112224777) (lf 57727112224777)) (node (lf 745551) (lf 8560280116893024223240) (lf 745551) (lf 745551)) (node (lf 139104127590573) (lf 140749300564016) (lf 139104127590573) (lf 139104127590573)) (lf 3260753))) (node (node (node (lf 221195) (lf 1026913083346157608) (lf 221195) (lf 221195)) (node (lf 864788446912544936) (lf 1112516660839645198) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885273) (lf 8781587004781436207116) (lf 8120885273) (lf 8120885273)) (node (lf 16443416757) (lf 8707863110767084290118) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893321) (lf 8265096191712208519192) (lf 10268893321) (lf 10268893321)) (node (lf 855787295844221082) (lf 1112503470458011718) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161129118) (lf 9445624756539425865742) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2089087)) (node (node (lf 1581209) (lf 1035937876733116456) (lf 1581209) (lf 1581209)) (node (lf 70922862567473) (lf 7674539163777948139528) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407143297191) (lf 96768029491236) (lf 131407143297191) (lf 131407143297191)) (lf 3162383)) (node (node (lf 8560118009301034123428) (lf 1144040762612105318) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1053962173398220938) (lf 6493893502061884063756) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 69826438324271) (lf 120960238452816) (lf 69826438324271) (lf 69826438324271)) (lf 3539303)))) (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 103915460010125) (lf 846775145363636232) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 90169349013516) (lf 14027448519) (lf 14027448519)) (node (lf 8657952817) (lf 140753461313646) (lf 8657952817) (lf 8657952817))) (node (node (lf 9597722761) (lf 1026926277485690944) (lf 9597722761) (lf 9597722761)) (node (lf 9002857885867424759972) (lf 1112510065246175268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 6936669404126758780942) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 9445804936808404729936) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384569869) (lf 9297933718055750565916) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 1112511168515915868) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821471) (lf 6493992588950267789338) (lf 17248821471) (lf 17248821471)) (lf 70927023841345)) (node (node (lf 99517145063587) (lf 9297969755648862617644) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369674957) (lf 122054918258696) (lf 15369674957) (lf 15369674957)) (node (lf 128108608659625) (lf 8781496945983028166692) (lf 128108608659625) (lf 128108608659625)) (lf 3424565))) (node (node (node (lf 1105927) (lf 864776894858919964) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 16577036300) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698586323) (lf 127552744914956) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 8191345257408394657840) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 1026943869671735392) (lf 10403111059) (lf 10403111059)) (node (lf 2023591) (lf 16577593424) (lf 2023591) (lf 2023591)) (node (lf 123709890928797) (lf 8781388847497343172622) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889361469) (lf 9445795942803289505896) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14832345229) (lf 9298113862040845713436) (lf 14832345229) (lf 14832345229)) (node (lf 103915996946589) (lf 5239505895649074839560) (lf 103915996946589) (lf 103915996946589)) (node (lf 15638241507) (lf 8117360110635189665818) (lf 15638241507) (lf 15638241507)) (lf 141304359002337)) (node (node (lf 15503532199) (lf 9298167914032467279916) (lf 15503532199) (lf 15503532199)) (node (lf 1035941177416278150) (lf 8117459179931387346952) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726115) (lf 9445732855025110859812) (lf 15906726115) (lf 15906726115)) (lf 3162439))) (node (node (node (lf 1188963496369373188) (lf 1026907585788018718) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362477615) (lf 1152998479011700748) (lf 4362477615) (lf 4362477615)) (node (lf 5839052823) (lf 8781496932788888633356) (lf 5839052823) (lf 5839052823)) (node (lf 8121131061) (lf 8781695117560772362300) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838675991) (lf 7084324427007554584600) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 936845487502917680) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195735) (lf 8191147080333092323342) (lf 123710025195735) (lf 123710025195735)) (lf 141304224653501)) (node (node (lf 105014032031887) (lf 7822194198753371848744) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 7305550239107557474312) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 8781587012478017601562) (lf 1892455) (lf 1892455)) (lf 3383707)) (node (node (lf 92919941079177) (lf 9298276011418640646208) (lf 92919941079177) (lf 92919941079177)) (node (lf 745483) (lf 8560289124092278980616) (lf 745483) (lf 745483)) (node (lf 1067481769849749676) (lf 122058407919676) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3244381))) (node (node (node (lf 1155085) (lf 864785695783780396) (lf 1155085) (lf 1155085)) (node (lf 417811) (lf 738675004706947098) (lf 417811) (lf 417811)) (node (lf 8120967193) (lf 8707854071681992327180) (lf 8120967193) (lf 8120967193)) (node (lf 974935) (lf 8781695123058330501190) (lf 974935) (lf 974935))) (node (node (lf 12416393353) (lf 9150593950447406153752) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 1112516664597741638) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 9445669792535699652622) (lf 6510338141) (lf 6510338141)) (lf 141304358985967)) (node (node (lf 1008911880251736216) (lf 7896161319033439420456) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 11806492703664705568816) (lf 8707556831907562078216) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9076870068535266164902) (lf 120957285662756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162395)) (node (node (lf 8560118009301034107016) (lf 8265105231896812109908) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1810637) (lf 8190993956846249820172) (lf 1810637) (lf 1810637)) (node (lf 140203773452463) (lf 130855843250256) (lf 140203773452463) (lf 140203773452463)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 702645114081869848) (lf 286739) (lf 286739)) (node (lf 846773498580074636) (lf 1112503466297262088) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 7674584201973245181964) (lf 16040714439) (lf 16040714439)) (node (lf 7315726385) (lf 8707709976285125509168) (lf 7315726385) (lf 7315726385))) (node (node (lf 1450127) (lf 117661167083606) (lf 1450127) (lf 1450127)) (node (lf 1515699) (lf 1071946879254511652) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 8559982882616152113166) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114833147) (lf 9445732885811436437596) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832345243) (lf 9297969746852769595420) (lf 14832345243) (lf 14832345243)) (node (lf 68723570745373) (lf 1044957166320730163) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821457) (lf 8781388854094412939290) (lf 17248821457) (lf 17248821457)) (lf 8658083937)) (node (node (lf 125906229469349) (lf 8265006130714777223212) (lf 125906229469349) (lf 125906229469349)) (node (lf 15302557896) (lf 140746616209416) (lf 15302557896) (lf 15302557896)) (node (lf 136904835899561) (lf 9445624768634053771300) (lf 136904835899561) (lf 136904835899561)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 1008892087766876188) (lf 9597689991) (lf 9597689991)) (node (lf 131404458745999) (lf 1112497969007476748) (lf 131404458745999) (lf 131404458745999)) (node (lf 981902380739747986) (lf 6936768482219049484300) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056439) (lf 8560289146082511536176) (lf 2056439) (lf 2056439))) (node (node (lf 12147990675) (lf 1035953267949748324) (lf 12147990675) (lf 12147990675)) (node (lf 3825639465) (lf 15570231400) (lf 3825639465) (lf 3825639465)) (node (lf 8265136760400524181660) (lf 108861181181966) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 114852675792889672658288700)) (node (node (lf 17044242358287) (lf 8486529180390187106332) (lf 17044242358287) (lf 17044242358287)) (node (lf 7084401006900703232156) (lf 6493884492663606050824) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789605) (lf 7305757414586021543962) (lf 15369789605) (lf 15369789605)) (lf 141304358772929)) (node (node (lf 15503581351) (lf 1144024268192858158) (lf 15503581351) (lf 15503581351)) (node (lf 15638012103) (lf 9445624753240890982408) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 103365904662576) (lf 1941613) (lf 1941613)) (lf 3342663))) (node (node (node (lf 13490004103) (lf 774711504212951080) (lf 13490004103) (lf 13490004103)) (node (lf 4362477609) (lf 1112497969141694478) (lf 4362477609) (lf 4362477609)) (node (lf 1108007568553951382) (lf 8560181039900245147660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 8707800060372300988486) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 8264916047727113371672) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 1112511165563125808) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862863) (lf 7305757407988951777294) (lf 140202833862863) (lf 140202833862863)) (lf 139104664395965)) (node (node (lf 1302685) (lf 8486276985408123666472) (lf 1302685) (lf 1302685)) (node (lf 17114341567) (lf 8559928836122088685576) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118798886) (lf 8707854079378573721626) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293449)) (node (node (lf 101716705222821) (lf 1008923977697722454) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925325) (lf 8707908112678497615880) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 140750105870396) (lf 1957999) (lf 1957999)) (lf 3211615))) (node (node (node (lf 9887652997285959254020) (lf 1026916381881040942) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466515) (lf 936833390257528858) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 8707863078881247084556) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 8560280156475442823248) (lf 2023639) (lf 2023639))) (node (node (lf 50029859676187) (lf 7084306414808068325404) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723839311931) (lf 1153057307581481030) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838175) (lf 8781641049076476379150) (lf 8657838175) (lf 8657838175)) (lf 141304358756543)) (node (node (lf 15235080355) (lf 9150548923247225389096) (lf 15235080355) (lf 15235080355)) (node (lf 106115557171377) (lf 6936714436824497684488) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 130852890460196) (lf 66527500755045) (lf 66527500755045)) (lf 3195173)) (node (node (lf 59926672416805) (lf 9372063005305799114848) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738445) (lf 9445372553860781031436) (lf 14832738445) (lf 14832738445)) (node (lf 1076488969238724782) (lf 129757136912476) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 954846693215076376) (lf 1335431) (lf 1335431)) (node (lf 1062952877763625100) (lf 1062947927477813256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714383) (lf 8781388846397831544844) (lf 16040714383) (lf 16040714383)) (node (lf 8657903697) (lf 8560181059691454447664) (lf 8657903697) (lf 8657903697))) (node (node (lf 1712269) (lf 138551888011388) (lf 1712269) (lf 1712269)) (node (lf 2023609) (lf 16577331248) (lf 2023609) (lf 2023609)) (node (lf 12839492372788973043740) (lf 90169483231246) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816747) (lf 8781713149551467921500) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506572230797) (lf 9297996768450533867548) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399665325) (lf 1062977062656868403) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 114359544709146) (lf 15504023779) (lf 15504023779)) (lf 70926889590849)) (node (node (lf 1026919682362613922) (lf 1117002670294368300) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12027664488512300269574) (lf 8191147077034557440008) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1049465172316979368) (lf 8781587017975575740452) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359035))) (node (node (node (lf 10134610055) (lf 1144000076588236828) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410574) (lf 1112510063635562508) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1745107) (lf 8191147079233580695564) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 8781695110963702595632) (lf 2056371) (lf 2056371))) (node (node (lf 14295670937) (lf 1135043454868357240) (lf 14295670937) (lf 14295670937)) (node (lf 8120705081) (lf 15972810803) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976408625308) (lf 127552879132686) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224768189)) (node (node (lf 10671579279) (lf 9372062967922403770396) (lf 10671579279) (lf 10671579279)) (node (lf 9298010295745849426076) (lf 8190984947447971807240) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16443580645) (lf 8117459189826991996954) (lf 16443580645) (lf 16443580645)) (lf 1157564759124410592)) (node (node (lf 22542605918217) (lf 1144024268595511348) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077641) (lf 8707800026287440527368) (lf 15638077641) (lf 15638077641)) (node (lf 13429788191944845590572) (lf 122057602613296) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342667))) (node (node (node (lf 900812294652502150) (lf 109962437615656) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12953460911) (lf 1112510063769780238) (lf 12953460911) (lf 12953460911)) (node (lf 8120885333) (lf 8117504218126684389388) (lf 8120885333) (lf 8120885333)) (node (lf 16980549845) (lf 8560280150977884684358) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 1008916277895102488) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091634) (lf 1071955129416925232) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202699579551) (lf 8191246159524894654478) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345000124)) (node (node (lf 1843359) (lf 900825489865179176) (lf 1843359) (lf 1843359)) (node (lf 12819226783) (lf 6051225685288554807304) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777063) (lf 9445777885523826507802) (lf 131407277777063) (lf 131407277777063)) (lf 3244301)) (node (node (lf 128104447385737) (lf 1144037464077221984) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695883) (lf 9445804897225986129928) (lf 1695883) (lf 1695883)) (node (lf 8523735143) (lf 127556637229126) (lf 8523735143) (lf 8523735143)) (lf 3514795))) (node (node (node (lf 9961448981879698046982) (lf 109963646165050) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11363716799950966136882) (lf 1062934181702950938) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846135515) (lf 8781695091172493295628) (lf 16846135515) (lf 16846135515)) (node (lf 141303956283625) (lf 8560289163674697580624) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8043492070650799079562) (lf 9150341751067296202780) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064438813) (lf 1112510068198965328) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010313297) (lf 8781650056275731136526) (lf 70925010313297) (lf 70925010313297)) (lf 9445881521099734106302)) (node (node (lf 29140078370853) (lf 8486529186987256873000) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559293) (lf 8191093033839028895752) (lf 17248559293) (lf 17248559293)) (node (lf 66527500754985) (lf 7674638258362913259556) (lf 66527500754985) (lf 66527500754985)) (lf 3424553)) (node (node (lf 33538124849165) (lf 806221308240166920) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449747535) (lf 7305604284502109274124) (lf 7449747535) (lf 7449747535)) (node (lf 7449976937) (lf 129757271130206) (lf 7449976937) (lf 7449976937)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 130304007577765) (lf 16577003528) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 8707556834106585333772) (lf 7449862223) (lf 7449862223)) (node (lf 7449944145) (lf 140753058660456) (lf 7449944145) (lf 7449944145))) (node (node (lf 13892706439) (lf 109964048818240) (lf 13892706439) (lf 13892706439)) (node (lf 12685058213) (lf 891811143516471332) (lf 12685058213) (lf 12685058213)) (node (lf 14698569883) (lf 6051225688587089690638) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 8781695128555888640080) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537051025421) (lf 7822194192156302082076) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 1112518864292118608) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321437) (lf 8781713106670514438158) (lf 15101321437) (lf 15101321437)) (lf 70927023841401)) (node (node (lf 88255274378863047984037892) (lf 7895990184446622285868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295867593) (lf 108860778528776) (lf 14295867593) (lf 14295867593)) (node (lf 13282196222757368004648) (lf 7305757420083579682852) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457327))) (node (node (node (lf 872488965) (lf 711654512359882780) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 1112467182681440268) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 114358605185036) (lf 15101206729) (lf 15101206729)) (node (lf 1007733) (lf 8560226095687728234544) (lf 1007733) (lf 1007733))) (node (node (lf 1237139) (lf 1117009265149542484) (lf 1237139) (lf 1237139)) (node (lf 1564823) (lf 13959299123) (lf 1564823) (lf 1564823)) (node (lf 121510733455517) (lf 8117306060842591354894) (lf 121510733455517) (lf 121510733455517)) (node (lf 9372081034554964132026) (lf 8781713150650979549278) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14832345229) (lf 1117002669220626460) (lf 14832345229) (lf 14832345229)) (node (lf 106115557138605) (lf 1153049059969204328) (lf 106115557138605) (lf 106115557138605)) (node (lf 1053968771944571042) (lf 6936768489915630878746) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70926620958785)) (node (node (lf 11342766243) (lf 9150539918246993887276) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044231) (lf 8117414143935113560072) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 9445723847825856102436) (lf 7449976939) (lf 7449976939)) (lf 3440961))) (node (node (node (lf 7305658333200028598407) (lf 837756401438113822) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719405) (lf 1071933685114978316) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 7305757406889440149516) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 8560280145480326545468) (lf 8389599349) (lf 8389599349))) (node (node (lf 116560313417874) (lf 6346436649659320827928) (lf 116560313417874) (lf 116560313417874)) (node (lf 12416622761) (lf 891811144321777712) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 7305703364793423233038) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719069)) (node (node (lf 12819095695) (lf 9150539910550412492830) (lf 12819095695) (lf 12819095695)) (node (lf 4362592287) (lf 6051171642093026263048) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 8191291202118238208026) (lf 15906676901) (lf 15906676901)) (lf 1157563659344150720)) (node (node (lf 57727649128457) (lf 9150593972437638709312) (lf 57727649128457) (lf 57727649128457)) (node (lf 876623) (lf 8707854069482969071624) (lf 876623) (lf 876623)) (node (lf 139104127393965) (lf 108864268189756) (lf 139104127393965) (lf 139104127393965)) (lf 3342673))) (node (node (node (lf 1155211) (lf 1116985075893731368) (lf 1155211) (lf 1155211)) (node (lf 434227) (lf 1112518859862933518) (lf 434227) (lf 434227)) (node (lf 8120967253) (lf 9445669791436188024844) (lf 8120967253) (lf 8120967253)) (node (lf 991351) (lf 8781650087062056714310) (lf 991351) (lf 991351))) (node (node (lf 10268893321) (lf 9150539907251877609496) (lf 10268893321) (lf 10268893321)) (node (lf 1126004373065261234) (lf 1112511167039520838) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918370892693662) (lf 8117504219226196017166) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023726687)) (node (node (lf 1843353) (lf 1117002670025932840) (lf 1843353) (lf 1843353)) (node (lf 96718788228421268288241712) (lf 8117261021547782684680) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266394310) (lf 103365099356196) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211535)) (node (node (lf 8560081976655523119240) (lf 1135043458961997944) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1712333) (lf 7305550241306580729868) (lf 1712333) (lf 1712333)) (node (lf 131407411994799) (lf 122059750096976) (lf 131407411994799) (lf 131407411994799)) (lf 3178857)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 130304812884133) (lf 891811141637423112) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966989007) (lf 6493992581253686394892) (lf 14966989007) (lf 14966989007)) (node (lf 7449747505) (lf 7305757426680649449520) (lf 7449747505) (lf 7449747505))) (node (node (lf 1171597) (lf 1116998270033264704) (lf 1171597) (lf 1171597)) (node (lf 516153) (lf 1044933530847346724) (lf 516153) (lf 516153)) (node (lf 68725987057749) (lf 7305604285601620901902) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 8560289170271767347292) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286299) (lf 7084333436405832597532) (lf 1286299) (lf 1286299)) (node (lf 33538661785629) (lf 1044956071842349148) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345474257) (lf 6936714446720102334490) (lf 141302345474257) (lf 141302345474257)) (lf 8658083961)) (node (node (lf 99517413499043) (lf 7084387488397454164012) (lf 99517413499043) (lf 99517413499043)) (node (lf 125358554317000) (lf 127552476479496) (lf 125358554317000) (lf 125358554317000)) (node (lf 136904835915977) (lf 7674737337554715590692) (lf 136904835915977) (lf 136904835915977)) (lf 3473717))) (node (node (node (lf 1006706695) (lf 109961632899100) (lf 1006706695) (lf 1006706695)) (node (lf 131404458762415) (lf 806241099718197260) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 129751768203276) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 8560280138883256778800) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 1117015862219309152) (lf 14161240211) (lf 14161240211)) (node (lf 2023575) (lf 14899634270) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 9445471634152094990350) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329235005) (lf 9445804952201567518828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832607389) (lf 9150593952646429409308) (lf 14832607389) (lf 14832607389)) (node (lf 139100905971885) (lf 5682227753418909384712) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108474425509) (lf 8560081968405024210970) (lf 128108474425509) (lf 128108474425509)) (lf 141304359002305)) (node (node (lf 11745419427) (lf 9371954890327439704108) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575462789254) (lf 8191246156226359771144) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16846266603) (lf 8781713118765142343716) (lf 16846266603) (lf 16846266603)) (lf 3211591))) (node (node (node (lf 1188972292462395396) (lf 1116979578335592478) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35737416605737) (lf 12013649934) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631495) (lf 7674737324360576057356) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 8117504250012521594950) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838725143) (lf 900814493674995736) (lf 5838725143) (lf 5838725143)) (node (lf 16711688377) (lf 1112503468981616688) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 8560081961807954444302) (lf 140202833862875) (lf 140202833862875)) (lf 141304224522429)) (node (node (lf 122608365592731) (lf 7895981175048344272936) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341871) (lf 7674485120582419595272) (lf 8523341871) (lf 8523341871)) (node (lf 61029942616135) (lf 9445669799132769419290) (lf 61029942616135) (lf 61029942616135)) (lf 3178761)) (node (node (lf 128104447402149) (lf 9372062987713613070400) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175328519692063621130) (lf 8707863076682223829000) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135037413930401964) (lf 127555966140476) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3277149))) (node (node (node (lf 1206980094170578948) (lf 1008900883859898412) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1482931) (lf 738675009270349850) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 8781641047976964751372) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 9445777909713082318918) (lf 2040055) (lf 2040055))) (node (node (lf 12416393353) (lf 7822131141761518780444) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026805) (lf 1062958375723958342) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 8191345238716696985614) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985951)) (node (node (lf 1335331) (lf 8265096200508301541416) (lf 1335331) (lf 1335331)) (node (lf 11806492703664571351088) (lf 9445426594857286320136) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 9076870067985174806694) (lf 122056797306916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195163)) (node (node (lf 1417261) (lf 9150548947436481200212) (lf 1417261) (lf 1417261)) (node (lf 1941709) (lf 8559928838321111941132) (lf 1941709) (lf 1941709)) (node (lf 140203773255855) (lf 140751448047696) (lf 140203773255855) (lf 140203773255855)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 756688309610414104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877965025444) (lf 990890333439754248) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893165199) (lf 8117306059743079727116) (lf 13893165199) (lf 13893165199)) (node (lf 8657936465) (lf 7674737344151785357360) (lf 8657936465) (lf 8657936465))) (node (node (lf 1712271) (lf 123158725222496) (lf 1712271) (lf 1712271)) (node (lf 1564857) (lf 1112519960850972708) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861204) (lf 8707556835206096961550) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 8707908158857985982556) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361549) (lf 7084387479601361141788) (lf 10537361549) (lf 10537361549)) (node (lf 106115557187765) (lf 1044957171353976926) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564942032) (lf 96767358402586) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 8658083905)) (node (node (lf 125906229502117) (lf 9298023798844391161900) (lf 125906229502117) (lf 125906229502117)) (node (lf 15302557900) (lf 7305703361494888349704) (lf 15302557900) (lf 15302557900)) (node (lf 128108474212521) (lf 8117504231320823922724) (lf 128108474212521) (lf 128108474212521)) (lf 3473719))) (node (node (node (lf 10134560903) (lf 1026906486276390940) (lf 10134560903) (lf 10134560903)) (node (lf 855780697969049742) (lf 936847138179645452) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 7305703363693911605260) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 8707863098672456384560) (lf 2023651) (lf 2023651))) (node (node (lf 14295670931) (lf 1117018061242564708) (lf 14295670931) (lf 14295670931)) (node (lf 8120639541) (lf 16577790056) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344028) (lf 114358739402766) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 114852675792886373586534460)) (node (node (lf 52228882915343) (lf 9150611967044938924060) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 7305541231908302716936) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081112293) (lf 8707709964190497603610) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751841)) (node (node (lf 15503515783) (lf 7084387492795500675124) (lf 15503515783) (lf 15503515783)) (node (lf 13490512009) (lf 8117504215927661133832) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478765) (lf 108863462883376) (lf 68726792478765) (lf 68726792478765)) (lf 3162443))) (node (node (node (lf 11342651529) (lf 783718703467708456) (lf 11342651529) (lf 11342651529)) (node (lf 11879702701) (lf 936847138313863182) (lf 11879702701) (lf 11879702701)) (node (lf 1108003719927611542) (lf 8707754992490189996044) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114389) (lf 8781587036667273412678) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429708439) (lf 9150359763266782461976) (lf 14429708439) (lf 14429708439)) (node (lf 9150449853405299277976) (lf 1112516663121346608) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612375) (lf 8560136005003482988558) (lf 140202699612375) (lf 140202699612375)) (lf 139104127525053)) (node (node (lf 1302681) (lf 9150359772062875484200) (lf 1302681) (lf 1302681)) (node (lf 12819325103) (lf 8707502788712033533960) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777123) (lf 9445723842328297963546) (lf 131407277777123) (lf 131407277777123)) (lf 3326217)) (node (node (lf 128104984289445) (lf 1117010368754810966) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679499) (lf 8781695088973470040072) (lf 1679499) (lf 1679499)) (node (lf 7449960551) (lf 114362497499206) (lf 7449960551) (lf 7449960551)) (lf 3277151))) (node (node (node (lf 11611119757) (lf 963869285632622644) (lf 11611119757) (lf 11611119757)) (node (lf 1482805) (lf 936847139119169562) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 8781650055176219508748) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 8707854109065387671632) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 900812294920142876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064504365) (lf 990906273405468723) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329681) (lf 9445723835731228196878) (lf 70925010329681) (lf 70925010329681)) (lf 140204578824415)) (node (node (lf 1017911383462019235) (lf 9150593959243499175976) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953559225) (lf 7305649318299359805448) (lf 12953559225) (lf 12953559225)) (node (lf 57731273498665) (lf 140748495257636) (lf 57731273498665) (lf 57731273498665)) (lf 3227941)) (node (node (lf 33538393350157) (lf 9372081019704308629600) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480269) (lf 6051225687487578062860) (lf 15906480269) (lf 15906480269)) (node (lf 1144045712696787118) (lf 130856648556636) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 1008889888743620632) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 1112518859460280328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 9445471633052583362572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8657903665) (lf 8707755012281399296048) (lf 8657903665) (lf 8657903665))) (node (node (lf 1450121) (lf 139651399639166) (lf 1450121) (lf 1450121)) (node (lf 1564851) (lf 12617932860) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441811996) (lf 6493992582353198022670) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816731) (lf 9445795936206219739228) (lf 17114816731) (lf 17114816731))) (node (node (lf 1286285) (lf 7822284264148849655836) (lf 1286285) (lf 1286285)) (node (lf 103916399665309) (lf 1062977067421630568) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789603) (lf 120956614574106) (lf 15369789603) (lf 15369789603)) (lf 8658067553)) (node (node (lf 1026919682631049378) (lf 1135017068803883052) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736546106338197510) (lf 8560081958509419560968) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150634525732254580904) (lf 9445669804630327558180) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 756691608145297438) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 1112516660705427468) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482325) (lf 8560081960708442816524) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 9445777897618454413360) (lf 1859795) (lf 1859795))) (node (node (lf 14295670941) (lf 1144050654123114616) (lf 14295670941) (lf 14295670941)) (node (lf 3825541145) (lf 15972884590) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 129751902421006) (lf 1826911) (lf 1826911)) (lf 139105067180253)) (node (node (lf 12819095707) (lf 9372080982320913285148) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808193998979228) (lf 8559919828922833928200) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134705812644005) (lf 8560181047596826542106) (lf 134705812644005) (lf 134705812644005)) (lf 1157564759124410560)) (node (node (lf 26940786647049) (lf 9298023806540972556346) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399305) (lf 8781587002582412951560) (lf 14027399305) (lf 14027399305)) (node (lf 139104127639781) (lf 127555160834096) (lf 139104127639781) (lf 139104127639781)) (lf 3178833))) (node (node (node (lf 1138699) (lf 954855489308098600) (lf 1138699) (lf 1138699)) (node (lf 11879686313) (lf 999897533097164814) (lf 11879686313) (lf 11879686313)) (node (lf 5839167513) (lf 8191291194421656813580) (lf 5839167513) (lf 5839167513)) (node (lf 16980549813) (lf 8707854103567829532742) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910025) (lf 1117002668952191000) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558541550665754) (lf 1112519961656279088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194702) (lf 8560181040999756775438) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513899808129212)) (node (node (lf 1286297) (lf 8265006128515753967656) (lf 1286297) (lf 1286297)) (node (lf 17114325167) (lf 84671522357256) (lf 17114325167) (lf 17114325167)) (node (lf 128108608413863) (lf 8781713113267584204826) (lf 128108608413863) (lf 128108608413863)) (lf 3260685)) (node (node (lf 128105521225897) (lf 1035953272043389028) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925339) (lf 5682236762817187397644) (lf 1925339) (lf 1925339)) (node (lf 7449927727) (lf 129755660517446) (lf 7449927727) (lf 7449927727)) (lf 3539297))) (node (node (node (lf 9961593097067773902854) (lf 1008908580441292858) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11363716797751741530148) (lf 1062934182441615386) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832853147) (lf 9445777877827245113356) (lf 14832853147) (lf 14832853147)) (node (lf 136905641238713) (lf 8707863116264642429008) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043618172539944263818) (lf 6641602571436743295004) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860077) (lf 1112511167710609488) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838161) (lf 9445732842930482954254) (lf 8657838161) (lf 8657838161)) (lf 9445881521099733975230)) (node (node (lf 55528357437477) (lf 9150611973642008690728) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248559289) (lf 8707601867903835865096) (lf 17248559289) (lf 17248559289)) (node (lf 8121032805) (lf 8117360116132747804708) (lf 8121032805) (lf 8121032805)) (lf 3457321)) (node (node (lf 59927477723173) (lf 1112466082901360648) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465167) (lf 7674539165976971395084) (lf 5436465167) (lf 5436465167)) (node (lf 8657952877) (lf 130856782774366) (lf 8657952877) (lf 8657952877)) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 130304812916909) (lf 806241099449761800) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989263) (lf 8781343810401557757964) (lf 6375989263) (lf 6375989263)) (node (lf 7449944113) (lf 130857722298476) (lf 7449944113) (lf 7449944113))) (node (node (lf 11745353871) (lf 109964048228416) (lf 11745353871) (lf 11745353871)) (node (lf 134702859460773) (lf 936847139790258212) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 84671925010446) (lf 16846119067) (lf 16846119067)) (node (lf 1121531563521933496) (lf 9445777915210640457808) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237069837) (lf 8264916049926136627228) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 1153035865829670992) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345490641) (lf 9445795893325266255886) (lf 141302345490641) (lf 141302345490641)) (lf 8658083965)) (node (node (lf 88255274414894044227608580) (lf 6862999537914772619308) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15369609417) (lf 114358336749576) (lf 15369609417) (lf 15369609417)) (node (lf 136904835916005) (lf 8117414159328276348964) (lf 136904835916005) (lf 136904835916005)) (lf 3506479))) (node (node (node (lf 2483101701) (lf 756690503801831452) (lf 2483101701) (lf 2483101701)) (node (lf 61027123585039) (lf 806234502648332300) (lf 61027123585039) (lf 61027123585039)) (node (lf 1008921229322191048) (lf 120955675049996) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 111830139851395718072385586) (lf 8707800048277673082928) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269907) (lf 1135023663659057236) (lf 1269907) (lf 1269907)) (node (lf 2023615) (lf 13960110160) (lf 2023615) (lf 2023615)) (node (lf 123709890928845) (lf 8191093037137563779086) (lf 123709890928845) (lf 123709890928845)) (node (lf 2072701) (lf 9445804944504986124382) (lf 2072701) (lf 2072701))) (node (node (lf 14832607389) (lf 1135017067730141212) (lf 14832607389) (lf 14832607389)) (node (lf 106115557073053) (lf 1112519965682810988) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 7305703371390492999706) (lf 1876069) (lf 1876069)) (lf 8657838145)) (node (node (lf 11745435815) (lf 9150548925446248644652) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575865450695) (lf 8781496930589865377800) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13355992209000642732130) (lf 8707863092075386617892) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3522881))) (node (node (node (lf 1122313) (lf 864777999202385950) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 1112519959240359948) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839151175) (lf 8560136003903971360780) (lf 5839151175) (lf 5839151175)) (node (lf 8121131109) (lf 8707854098070271393852) (lf 8121131109) (lf 8121131109))) (node (node (lf 116560313417880) (lf 900812294651707416) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416622745) (lf 1112497971423395888) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 7674638246268285353998) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224719037)) (node (node (lf 14966579343) (lf 9150548917749667250206) (lf 14966579343) (lf 14966579343)) (node (lf 8523358271) (lf 78074452492296) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 8560226083593100328986) (lf 16443547813) (lf 16443547813)) (lf 3162371)) (node (node (lf 89464347826477860678582308) (lf 9298167925027583557696) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 745539) (lf 8781641045777941495816) (lf 745539) (lf 745539)) (node (lf 1135037413930598604) (lf 114361826410556) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3178845))) (node (node (node (lf 1171595) (lf 783720902490964012) (lf 1171595) (lf 1171595)) (node (lf 483379) (lf 1112519959374577678) (lf 483379) (lf 483379)) (node (lf 6510256153) (lf 8191345237617185357836) (lf 6510256153) (lf 6510256153)) (node (lf 1040503) (lf 9445732873716808532038) (lf 1040503) (lf 1040503))) (node (node (lf 1253513) (lf 8265105198911463276568) (lf 1253513) (lf 1253513)) (node (lf 1126003273486450842) (lf 1044943972181000243) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371950412022486253726) (lf 8191291195521168441358) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711704186634747966)) (node (node (lf 15101075609) (lf 1135017068535447592) (lf 15101075609) (lf 15101075609)) (node (lf 11806492703664705601592) (lf 8191047997842755108872) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266394278) (lf 108862657576996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244303)) (node (node (lf 8560118005452542083208) (lf 1144050658216755320) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832771277) (lf 7674485122781442850828) (lf 14832771277) (lf 14832771277)) (node (lf 140203773485231) (lf 127557308317776) (lf 140203773485231) (lf 140203773485231)) (lf 3441003)))) (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 130303739076749) (lf 1112497968739041288) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 6936714439023520940044) (lf 16040730831) (lf 16040730831)) (node (lf 8657936489) (lf 8117414165925346115632) (lf 8657936489) (lf 8657936489))) (node (node (lf 1171593) (lf 1135012668542779456) (lf 1171593) (lf 1171593)) (node (lf 466983) (lf 1062947929356861476) (lf 466983) (lf 466983)) (node (lf 53332555767837) (lf 7674539167076483022862) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 8707863122861712195676) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361549) (lf 6862999529118679597084) (lf 10537361549) (lf 10537361549)) (node (lf 68723570810925) (lf 1112518865097424988) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305041) (lf 7674584209669826576410) (lf 15101305041) (lf 15101305041)) (lf 70927023808609)) (node (node (lf 99517413531813) (lf 9297996777246626889772) (lf 99517413531813) (lf 99517413531813)) (node (lf 14228750536) (lf 129751499767816) (lf 14228750536) (lf 14228750536)) (node (lf 136904835915945) (lf 8707755005684329529380) (lf 136904835915945) (lf 136904835915945)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 954848892238331932) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 1112485874379390988) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 130851279847436) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 8707854091473201627184) (lf 2007251) (lf 2007251))) (node (node (lf 12147957907) (lf 1135030260728823904) (lf 12147957907) (lf 12147957907)) (node (lf 9076653869361316282518) (lf 15570108467) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 96766553096206) (lf 139103053717661) (lf 139103053717661)) (lf 68726792364093)) (node (node (lf 121508719730829) (lf 9298167905236374257692) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905971869) (lf 6051162634893771505672) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906676963) (lf 8707655920994969059354) (lf 15906676963) (lf 15906676963)) (lf 141304358969569)) (node (node (lf 15503515811) (lf 9372062976718496792620) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575865442438) (lf 8560181037701221892104) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943843) (lf 9445795905419894161444) (lf 16040943843) (lf 16040943843)) (lf 3227975))) (node (node (node (lf 1188972293469052934) (lf 1134993976845107230) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288703017) (lf 16577052686) (lf 3288703017) (lf 3288703017)) (node (lf 122609976533143) (lf 8117459182130410602508) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 8191291226307494019142) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893319) (lf 7822194189957278826520) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 1112510066051481648) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 8707655914397899292686) (lf 140202833862871) (lf 140202833862871)) (lf 139104664527069)) (node (node (lf 122608365592719) (lf 8264916056523206393896) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 8117206978352254140424) (lf 12953575611) (lf 12953575611)) (node (lf 57731273252903) (lf 8191345245313766752282) (lf 57731273252903) (lf 57731273252903)) (lf 3211529)) (node (node (lf 128104984289447) (lf 9372081002112122585152) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695949) (lf 8781650052977196253192) (lf 1695949) (lf 1695949)) (node (lf 9298226494919463764140) (lf 129754989428796) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342685))) (node (node (node (lf 1206988890263601156) (lf 1026915282369413164) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1532083) (lf 12013748250) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 9445723834631716569100) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 9445795924111591833670) (lf 2089207) (lf 2089207))) (node (node (lf 17044376608787) (lf 9150296715071022415900) (lf 17044376608787) (lf 17044376608787)) (node (lf 35738222026797) (lf 1071965574978715718) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329693) (lf 8560280120191559106574) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887647)) (node (node (lf 11208532131) (lf 9150539916047970631720) (lf 11208532131) (lf 11208532131)) (node (lf 12953575613) (lf 90169080578056) (lf 12953575613) (lf 12953575613)) (node (lf 1908841) (lf 127554355527716) (lf 1908841) (lf 1908841)) (lf 3440927)) (node (node (lf 33538393350181) (lf 9150593983432754987092) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679501) (lf 8707502790911056789516) (lf 1679501) (lf 1679501)) (node (lf 1144045712696983758) (lf 122060555403356) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 837753102903230488) (lf 1138823) (lf 1138823)) (node (lf 1062946280693858444) (lf 1112510063367127048) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 8191093036038052151308) (lf 16040845519) (lf 16040845519)) (node (lf 8657936433) (lf 8117459201921619902512) (lf 8657936433) (lf 8657936433))) (node (node (lf 1155209) (lf 125357748478052) (lf 1155209) (lf 1155209)) (node (lf 1515687) (lf 1153019921904435236) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669852) (lf 8781343811501069385742) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599003) (lf 8781695135152958406748) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861595) (lf 7822257242551085383708) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187757) (lf 1044957167327445086) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040483) (lf 103364428267546) (lf 6913040483) (lf 6913040483)) (lf 8658067577)) (node (node (lf 810742502202319010) (lf 963880282963492908) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 7674638242969750470664) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 8191291207615796346916) (lf 136904835670185) (lf 136904835670185)) (lf 3522871))) (node (node (node (lf 11208302727) (lf 1116978478823964700) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410598) (lf 1112503466565697548) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832804051) (lf 7674638245168773726220) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 8781650074967428808752) (lf 2056419) (lf 2056419))) (node (node (lf 12147990681) (lf 1135032459752079460) (lf 12147990681) (lf 12147990681)) (node (lf 4362543145) (lf 15839158380) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811278492) (lf 120955809267726) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224768237)) (node (node (lf 10551960982613777399830) (lf 9150620974244193681436) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808194401697948) (lf 7674476113383164837896) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906709733) (lf 8781496940485470027802) (lf 15906709733) (lf 15906709733)) (lf 141304224751809)) (node (node (lf 8486285992611741450374) (lf 9297996781644673400884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035271) (lf 8191291192222633558024) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389501029) (lf 114361021104176) (lf 8389501029) (lf 8389501029)) (lf 3195211))) (node (node (node (lf 13490135177) (lf 864783496760524840) (lf 13490135177) (lf 13490135177)) (node (lf 106114751783081) (lf 1112503466699915278) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553853078) (lf 8781541968785162420236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114357) (lf 9445669823322025230406) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642887) (lf 9297933715856727310360) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 1062947930162167856) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 8781496933888400261134) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345131228)) (node (node (lf 15100797081) (lf 8264925063722461151272) (lf 15100797081) (lf 15100797081)) (node (lf 12819325087) (lf 8781289765007005958152) (lf 12819325087) (lf 12819325087)) (node (lf 128108608643271) (lf 8707908122574102265882) (lf 128108608643271) (lf 128108608643271)) (lf 3178765)) (node (node (lf 101716168319113) (lf 1144031966519083094) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794255) (lf 8781713103371979554824) (lf 1794255) (lf 1794255)) (node (lf 8523735147) (lf 120959567364166) (lf 8523735147) (lf 8523735147)) (lf 3318163))) (node (node (node (lf 918828892453707914) (lf 1026919680415924276) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11363464596172608782372) (lf 936833392875012122) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14967087323) (lf 9445732841830971326476) (lf 14967087323) (lf 14967087323)) (node (lf 8658034793) (lf 8781641085360360095824) (lf 8658034793) (lf 8658034793))) (node (node (lf 85232590957988797898440714) (lf 8412471988117571960860) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064504349) (lf 990906279244038224) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321745) (lf 8560289127390813863950) (lf 6510321745) (lf 6510321745)) (lf 140203773386943)) (node (node (lf 1351717) (lf 9298167911833444024360) (lf 1351717) (lf 1351717)) (node (lf 12953559217) (lf 7674584199774221926408) (lf 12953559217) (lf 12953559217)) (node (lf 8121032807) (lf 6936768495413189017636) (lf 8121032807) (lf 8121032807)) (lf 3309861)) (node (node (lf 59927477755949) (lf 9150621013826612281444) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465223) (lf 84671790792716) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 140752253354076) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3408249)))) (node (node (node (node (lf 1335435) (lf 1026904287253135384) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1071955126732570632) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 96766418878476) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 8781541988576371720240) (lf 7047094321) (lf 7047094321))) (node (node (lf 1712265) (lf 139651399532611) (lf 1712265) (lf 1712265)) (node (lf 1466535) (lf 16577429564) (lf 1466535) (lf 1466535)) (node (lf 123709890978005) (lf 6936714440123032567822) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 8707908159957497610334) (lf 17114816699) (lf 17114816699))) (node (node (lf 1548445) (lf 8265006121918684200988) (lf 1548445) (lf 1548445)) (node (lf 139100906021045) (lf 1062977063395098728) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772475619) (lf 127553684439066) (lf 15772475619) (lf 15772475619)) (lf 8658067521)) (node (node (lf 1026919682631073957) (lf 1144024268058640428) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 98531217821735768159698950) (lf 8707655911099364409352) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129196200) (lf 8191345250811324891172) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 774706006654812190) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 1062947927746248716) (lf 1450033) (lf 1450033)) (node (lf 1810645) (lf 8707655913298387664908) (lf 1810645) (lf 1810645)) (node (lf 1728691) (lf 8781713125362212110384) (lf 1728691) (lf 1728691))) (node (node (lf 98966516727954) (lf 1144052853146370172) (lf 98966516727954) (lf 98966516727954)) (node (lf 8120639529) (lf 16577839214) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 130851414065166) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180221)) (node (node (lf 14966579355) (lf 6346436652957855711262) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 8707493781512778776584) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 8707755000186771390490) (lf 15638241445) (lf 15638241445)) (lf 9482770506747171569856)) (node (node (lf 57727649128485) (lf 1144024268998164538) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012041) (lf 9445669789237164769288) (lf 15638012041) (lf 15638012041)) (node (lf 130307900350637) (lf 129754184122416) (lf 130307900350637) (lf 130307900350637)) (lf 3211601))) (node (node (node (lf 106507) (lf 963862688562855976) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 1112511163281424398) (lf 12953460909) (lf 12953460909)) (node (lf 8120967255) (lf 8560226075896518934540) (lf 8120967255) (lf 8120967255)) (node (lf 16443547861) (lf 9445723866517553774662) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410057) (lf 1144024266716463128) (lf 3825410057) (lf 3825410057)) (node (lf 105016045559963) (lf 1112519962461585468) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 8707754993589701623822) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9335178535360133824700)) (node (node (lf 1581213) (lf 1008916278968844328) (lf 1581213) (lf 1581213)) (node (lf 17114325151) (lf 6493947543058389352456) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526599) (lf 9445795899922336022554) (lf 131407143526599) (lf 131407143526599)) (lf 3293453)) (node (node (lf 128105521160329) (lf 1144039663100477540) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794187) (lf 6051171644292049518604) (lf 1794187) (lf 1794187)) (node (lf 8523735087) (lf 130855172161606) (lf 8523735087) (lf 8523735087)) (lf 3359079))) (node (node (node (lf 9961593105863866925062) (lf 1026922978950807610) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103916265447589) (lf 1112518860668239898) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070931) (lf 8781713105571002810380) (lf 14967070931) (lf 14967070931)) (node (lf 141303956185273) (lf 8781650092559614853200) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618171440365453450) (lf 6862963500321660567580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 1044949474772582480) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695248) (lf 8707908115977032499214) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 9445881518900173848766)) (node (node (lf 55528894308389) (lf 9150620980841263448104) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559281) (lf 8781388844198808289288) (lf 17248559281) (lf 17248559281)) (node (lf 7047258153) (lf 8191147092427720228900) (lf 7047258153) (lf 7047258153)) (lf 3522857)) (node (node (lf 59926403915789) (lf 1112467182413004808) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 8117261023746805940236) (lf 6375989319) (lf 6375989319)) (node (lf 7449976913) (lf 140752387571806) (lf 7449976913) (lf 7449976913)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 130304007577741) (lf 1112485874110955528) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731087) (lf 9445426597056309575692) (lf 7449731087) (lf 7449731087)) (node (lf 8657952849) (lf 140753327095916) (lf 8657952849) (lf 8657952849))) (node (node (lf 7600842271574514024582) (lf 1008911878976176192) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443220149) (lf 1112503468176310308) (lf 16443220149) (lf 16443220149)) (node (lf 9224371956933029675162) (lf 6493947546356924235790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 9445795929609149972560) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569883) (lf 9150359765465805717532) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 1153057308252569680) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101321425) (lf 9445804900524521013262) (lf 15101321425) (lf 15101321425)) (lf 70927023841377)) (node (node (lf 95119098552483) (lf 7084360466799689891884) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369674953) (lf 120955406614536) (lf 15369674953) (lf 15369674953)) (node (lf 128108608659657) (lf 8707709969688055742500) (lf 128108608659657) (lf 128108608659657)) (lf 3391797))) (node (node (node (lf 2483134469) (lf 774704902311346204) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567662002214) (lf 12013633548) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430150867) (lf 122055186694156) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 8781587024572645507120) (lf 2023669) (lf 2023669))) (node (node (lf 1728659) (lf 1026938372113596502) (lf 1728659) (lf 1728659)) (node (lf 1368215) (lf 13959618640) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 8707601871202370748430) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492573) (lf 8781713156148537688168) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12684861581) (lf 1144024266984898588) (lf 12684861581) (lf 12684861581)) (node (lf 139101174472877) (lf 1153052358504087662) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132963) (lf 7674638252865355120666) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002361)) (node (node (lf 11342766215) (lf 9150593961442522431532) (lf 11342766215) (lf 11342766215)) (node (lf 963883583378350214) (lf 7674737322161552801800) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16040960235) (lf 8781650068370359042084) (lf 16040960235) (lf 16040960235)) (lf 3547567))) (node (node (node (lf 9740061028098481635332) (lf 1008893187278503966) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719401) (lf 1152998479011143692) (lf 3288719401) (lf 3288719401)) (node (lf 6376054855) (lf 8707709956493916209164) (lf 6376054855) (lf 6376054855)) (node (lf 8121131093) (lf 8781641074365243818044) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080579607) (lf 6862963498122637312024) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 936845484885434416) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 8117360104038119899150) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224653533)) (node (node (lf 14966841503) (lf 7084324435803647606824) (lf 14966841503) (lf 14966841503)) (node (lf 4228341807) (lf 6493893499862860808200) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229092) (lf 8707800036183045177370) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567)) (node (node (lf 97318121824421) (lf 9371954901322555981888) (lf 97318121824421) (lf 97318121824421)) (node (lf 876635) (lf 9445723832432693313544) (lf 876635) (lf 876635)) (node (lf 1135037413930598572) (lf 120958896275516) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195229))) (node (node (node (lf 1269899) (lf 810742500255236140) (lf 1269899) (lf 1269899)) (node (lf 417827) (lf 1153057303823384590) (lf 417827) (lf 417827)) (node (lf 8120868889) (lf 8560280119092047478796) (lf 8120868889) (lf 8120868889)) (node (lf 974951) (lf 8707908146763358076998) (lf 974951) (lf 974951))) (node (node (lf 1515673) (lf 9150548914451132366872) (lf 1515673) (lf 1515673)) (node (lf 1126004372998078618) (lf 1044943973187911750) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 8560226076996030562318) (lf 1843297) (lf 1843297)) (lf 115457138711704186634616894)) (node (node (lf 1843393) (lf 1144024267790204968) (lf 1843393) (lf 1843393)) (node (lf 11806492703664705601584) (lf 8559982879317617229832) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 9076843046387410583718) (lf 114360215797796) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326223)) (node (node (lf 8560118009301034123400) (lf 1144052857240010876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906513101) (lf 8117206980551277395980) (lf 15906513101) (lf 15906513101)) (node (lf 140203773452495) (lf 129756331606096) (lf 140203773452495) (lf 140203773452495)) (lf 3309933)))) (node (node (node (node (lf 548871) (lf 3539327) (lf 548871) (lf 548871)) (node (lf 130304812884109) (lf 936847137911209992) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972615) (lf 7305649320498383061004) (lf 14966972615) (lf 14966972615)) (node (lf 7315726417) (lf 8191201142220318539824) (lf 7315726417) (lf 7315726417))) (node (node (lf 11879440521) (lf 1144019867797536832) (lf 11879440521) (lf 11879440521)) (node (lf 93696104730989123072213014) (lf 1071955128611618852) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057693) (lf 8191048001141289992206) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 8781650099156684619868) (lf 8523833403) (lf 8523833403))) (node (node (lf 12684861595) (lf 7084360458003596869660) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810909) (lf 1071977669606621276) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821469) (lf 8707601877799440515098) (lf 17248821469) (lf 17248821469)) (lf 70927023808577)) (node (node (lf 125905692598437) (lf 7896071249239915102252) (lf 125905692598437) (lf 125905692598437)) (node (lf 15302492360) (lf 130851011411976) (lf 15302492360) (lf 15302492360)) (node (lf 136904835899593) (lf 8781541981979301953572) (lf 136904835899593) (lf 136904835899593)) (lf 3408183))) (node (node (node (lf 4764852231) (lf 963856091493089308) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 891811141905858572) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 140746884644876) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 8781641067768174051376) (lf 2007219) (lf 2007219))) (node (node (lf 14295441555) (lf 1144037459983581280) (lf 14295441555) (lf 14295441555)) (node (lf 4362543157) (lf 15570722920) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344076) (lf 103363622961166) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792889672658419772)) (node (node (lf 1302559) (lf 9371954881531346681884) (lf 1302559) (lf 1302559)) (node (lf 139100905906333) (lf 76974940848136) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681061) (lf 8781442897289941483546) (lf 130307497681061) (lf 130307497681061)) (lf 141304358969537)) (node (node (lf 11745419399) (lf 8265006131814288850990) (lf 11745419399) (lf 11745419399)) (node (lf 14027399367) (lf 8707754990291166740488) (lf 14027399367) (lf 14027399367)) (node (lf 16846282987) (lf 9445804912619148918820) (lf 16846282987) (lf 16846282987)) (lf 3260743))) (node (node (node (lf 1188972293469052932) (lf 1144001176099864606) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4362477613) (lf 1112485874513608718) (lf 4362477613) (lf 4362477613)) (node (lf 1108007568553951430) (lf 8191246158425383026700) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 8560226107782356140102) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 7895981166252251250712) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 999897535378866224) (lf 16711622825) (lf 16711622825)) (node (lf 123710025162911) (lf 8781442890692871716878) (lf 123710025162911) (lf 123710025162911)) (lf 139104664527037)) (node (node (lf 8191210140077751713934) (lf 8412490009113151242280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 8190993954647226564616) (lf 12953575599) (lf 12953575599)) (node (lf 61029808365639) (lf 8560280126788628873242) (lf 61029808365639) (lf 61029808365639)) (lf 3227913)) (node (node (lf 128104447402121) (lf 1144030867007455316) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794253) (lf 9445732839631948070920) (lf 1794253) (lf 1794253)) (node (lf 1135037413527748780) (lf 130854501072956) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3162463))) (node (node (node (lf 1206988891270258698) (lf 1116987274916986924) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466531) (lf 1112485875318915098) (lf 1466531) (lf 1466531)) (node (lf 8255152219) (lf 8560289126291302236172) (lf 8255152219) (lf 8255152219)) (node (lf 2023655) (lf 8191345275000580702288) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 6420223628153316507676) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026781) (lf 1112519963132674118) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338129) (lf 8707854072781503954958) (lf 6510338129) (lf 6510338129)) (lf 141304358887615)) (node (node (lf 15235063971) (lf 8265105207707556298792) (lf 15235063971) (lf 15235063971)) (node (lf 17248559295) (lf 6493992579054663139336) (lf 17248559295) (lf 17248559295)) (node (lf 7047274597) (lf 129753378816036) (lf 7047274597) (lf 7047274597)) (lf 3490079)) (node (node (lf 26941055082509) (lf 9150593984532266614870) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906611405) (lf 8781289767206029213708) (lf 15906611405) (lf 15906611405)) (node (lf 1144045712696983726) (lf 127558113624156) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 864774700667502616) (lf 1204359) (lf 1204359)) (node (lf 1062952877965025420) (lf 1112511162878771208) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972559) (lf 8707601870102859120652) (lf 14966972559) (lf 14966972559)) (node (lf 7315529777) (lf 8191246178216592326704) (lf 7315529777) (lf 7315529777))) (node (node (lf 1450125) (lf 136352864755832) (lf 1450125) (lf 1450125)) (node (lf 1515671) (lf 12013928496) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861148) (lf 9445426598155821203470) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980598971) (lf 9445777921807710224476) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 9150422815860589019164) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472891) (lf 1112518865231642718) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181492323) (lf 108861986488346) (lf 7181492323) (lf 7181492323)) (lf 70926889590881)) (node (node (lf 1026915284316102818) (lf 1008916279237279788) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12027736550504854511682) (lf 8117360100739585015816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129425576) (lf 8707800041680603316260) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309881))) (node (node (node (lf 13355786375) (lf 1134992877333479452) (lf 13355786375) (lf 13355786375)) (node (lf 1071953480082833550) (lf 990890333708189708) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832804051) (lf 8117360102938608271372) (lf 14832804051) (lf 14832804051)) (node (lf 2056403) (lf 8707908134668730171440) (lf 2056403) (lf 2056403))) (node (node (lf 14295474329) (lf 1144039659006836836) (lf 14295474329) (lf 14295474329)) (node (lf 4362543129) (lf 16577822828) (lf 4362543129) (lf 4362543129)) (node (lf 9298154428528259072156) (lf 122055320911886) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224768221)) (node (node (lf 10671579287) (lf 9298275991627431346204) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401632412) (lf 8117197971152999383048) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307766132901) (lf 7674737332057157451802) (lf 130307766132901) (lf 130307766132901)) (lf 141304224555201)) (node (node (lf 1384489) (lf 9298023803242437673012) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 8560226073697495678984) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389500973) (lf 120958090969136) (lf 8389500973) (lf 8389500973)) (lf 3244363))) (node (node (node (lf 13490266249) (lf 109962438205480) (lf 13490266249) (lf 13490266249)) (node (lf 11879702697) (lf 990890333842407438) (lf 11879702697) (lf 11879702697)) (node (lf 6510272597) (lf 9445624755439914237964) (lf 6510272597) (lf 6510272597)) (node (lf 16980549861) (lf 8191345269503022563398) (lf 16980549861) (lf 16980549861))) (node (node (lf 7895918115861830975622) (lf 963880281621315608) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11584834534455804051482) (lf 1112518862144634928) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 140202699612319) (lf 8117459183229922230286) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345131196)) (node (node (lf 1581215) (lf 8264979106917989695528) (lf 1581215) (lf 1581215)) (node (lf 17114325179) (lf 9445372551661757775880) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 8781695098869074690074) (lf 131407277777095) (lf 131407277777095)) (lf 3195149)) (node (node (lf 128105521160357) (lf 1117015866312949856) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925327) (lf 9445795890026731372552) (lf 1925327) (lf 1925327)) (node (lf 7449960495) (lf 122059079008326) (lf 7449960495) (lf 7449960495)) (lf 3342687))) (node (node (node (lf 1171471) (lf 864793392365174842) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1112503467505221658) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 8707908114877520871436) (lf 14832853203) (lf 14832853203)) (node (lf 113643749955258445950943288) (lf 9445723872015111913552) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6862900449933387776138) (lf 8486258964412544385052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860085) (lf 990906275217506384) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838173) (lf 8707863079980758712334) (lf 8657838173) (lf 8657838173)) (lf 9445881521099734106334)) (node (node (lf 29140078338083) (lf 9371954888128416448552) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197728433) (lf 8117306057544056471560) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274537) (lf 7305703376888051138596) (lf 7047274537) (lf 7047274537)) (lf 3375401)) (node (node (lf 59926672416781) (lf 9372081032898448162936) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 6493947545257412608012) (lf 6376005711) (lf 6376005711)) (node (lf 9372022478413690945710) (lf 127558247841886) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 1116976279800709144) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 1153057303420731400) (lf 26941189316623) (lf 26941189316623)) (node (lf 184724396580942) (lf 103363488743436) (lf 184724396580942) (lf 184724396580942)) (node (lf 8657707057) (lf 8117504237917893689392) (lf 8657707057) (lf 8657707057))) (node (node (lf 1712305) (lf 1008922874092453972) (lf 1712305) (lf 1712305)) (node (lf 1466519) (lf 13289021510) (lf 1466519) (lf 1466519)) (node (lf 139103322218715) (lf 7305649321597894688782) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 8781695136252470034526) (lf 16846250171) (lf 16846250171))) (node (node (lf 1810589) (lf 9150449837458353291292) (lf 1810589) (lf 1810589)) (node (lf 139100906021037) (lf 1071984266676387944) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007331) (lf 129752707727386) (lf 15504007331) (lf 15504007331)) (lf 8658034785)) (node (node (lf 3154452519) (lf 7896161321232462676012) (lf 3154452519) (lf 3154452519)) (node (lf 127008023060679) (lf 8781442887394336833544) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020815994978472) (lf 8707854084876131860516) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 783713205909569566) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365801) (lf 1112518859728715788) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482325) (lf 8781442889593360089100) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056518695862450) (lf 8117459208518689669180) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 116558702772370) (lf 5829873772398985314328) (lf 116558702772370) (lf 116558702772370)) (node (lf 94300641436780481642561560) (lf 17181892736) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 69825498701855) (lf 140747018862606) (lf 69825498701855) (lf 69825498701855)) (lf 139105067049149)) (node (node (lf 10671546511) (lf 9150359766565317345310) (lf 10671546511) (lf 10671546511)) (node (lf 4362592315) (lf 8781280757807751200776) (lf 4362592315) (lf 4362592315)) (node (lf 16443613413) (lf 8781541976481743814682) (lf 16443613413) (lf 16443613413)) (lf 1157564759124213952)) (node (node (lf 31338833158153) (lf 1117002671636545600) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249747592) (lf 8191345235418162102280) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 130853695766576) (lf 139104127639725) (lf 139104127639725)) (lf 3244369))) (node (node (node (lf 122891) (lf 1008898684836642856) (lf 122891) (lf 122891)) (node (lf 12953460905) (lf 1044933529370951694) (lf 12953460905) (lf 12953460905)) (node (lf 6510272537) (lf 8707800028486463782924) (lf 6510272537) (lf 6510272537)) (node (lf 16443547829) (lf 8560289158177139441734) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253527) (lf 7896161310237346398232) (lf 1253527) (lf 1253527)) (node (lf 138001394393243) (lf 936857586157355078) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194654) (lf 8781541969884674048014) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872510601273245884)) (node (node (lf 1843357) (lf 1026930677478359080) (lf 1843357) (lf 1843357)) (node (lf 1581121) (lf 7305604282303086018568) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 9445804907121590779930) (lf 131407143526567) (lf 131407143526567)) (lf 3326221)) (node (node (lf 6789194545579406164104) (lf 1117019164847833190) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925259) (lf 78074720927756) (lf 1925259) (lf 1925259)) (node (lf 61030076833839) (lf 140750776959046) (lf 61030076833839) (lf 61030076833839)) (lf 3424615))) (node (node (node (lf 9961593105864873598986) (lf 1116994971498381370) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685090997) (lf 12013830180) (lf 12685090997) (lf 12685090997)) (node (lf 16846151899) (lf 9445795892225754628108) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284712) (lf 9445732879214366670928) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043618172539877081226) (lf 7084324429206577840156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977645) (lf 1112516665268830288) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025212113) (lf 8781695092272004923406) (lf 123710025212113) (lf 123710025212113)) (lf 9408965512754617893054)) (node (node (lf 88253503491431971867082756) (lf 9298275998224501112872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933595545776) (lf 96766150443016) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500738601) (lf 8707655926492527198244) (lf 66527500738601) (lf 66527500738601)) (lf 3359023)) (node (node (lf 59927477723149) (lf 806234502379896840) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731143) (lf 8191048000041778364428) (lf 7449731143) (lf 7449731143)) (node (lf 7449976881) (lf 129757942218856) (lf 7449976881) (lf 7449976881)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p31755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201c02d872d109e199434486e50ba2177441f405b8d061c043978e0f0d6621143fb82e91e720d9c3d287a70fb6213408083dd07a6018c02d8065096a211c2478169186e331c06c80e501422e5c20e8023005613f42028f3a8d671acc3418e0f1a461fdc080872f07ba0f4c03183d900ca03bc42184b502d20394050878909c21c3a3c4c3df07a6018c1ec866d1e1a0cdc19a887f05060a1c34282150b8a163c21246b38d06383c691872f0ce62014359884501de210c3c48876900b1a0c7078d230e5e2134077884311021e26786873c8d671a0c38087f705d20ae41b587a50f4e20143d187f90f1219cc7078d230e5e190c13c86b31e1a1cf44218841109e0a0c18c8689107a1abc2d88ef290870194284850f0e1f1c3c0828cc7026638a2387c06300ca2f840998c388d671a0c3808e0f1a461fdc17481010e5e018c0328337066a0a0c10a85b10d661abc082848f0d1a2f8443d88430266142461c46839c1e348c3978dc10d06212c077870f1e1a21dc440871910fd1c3e45c870f111a1c0c44746838fee040400d866b0d060a1c32980c28e1f1c3c38c88bc9e7701ec788c0490ec31d843fe874a9c1f383c788806318393c4669181051b6d383e1e983dd0202056425a484b908a213438c884a9c1b140c25a4d2380ce344a660c02b158301b43ab87ff0e9a01223dcc7b907951fde03387f71a2520e60368823883e20463af879d0f850b861aa82e08fef018c40883d302020f7425a85030e5e01940ac87f702062f8461c8133108a0c2442647f787a60f7425a816302b2143c6e08503096e1cbc00d806519822b047078133017a10fc422884d0e32212c16386828e5f0f741e9806302ce057425a8f110e5e1fdc408c811020e04146184811986e040c70647f780ce018c691472f9e22055c0b0815d02ce20c440887f71b82208c39784691069208e411883107ba0f642708839097e36e23fbc8370e023cec3fb82cb06a20dfa788c16702ba058400d837906e637047a08f11106a3d0c32980be9e8719ac3414f419e820de46e083d302ce0f740ae84b502ae3d0c27b8db69e87019c4238f4310f53d060ae81611e813d0e0778d129e83006c18980bc91d319ac4744f3f80da1d640258f3d8fe21d3a79dcf11106920fe11b883e9a47348c5fb81091a513b1611981b10bd922ee3358ec490773bec13c42d185a23b123fbc8310e0e20e216dc7051175099613282da8e5b3ce438080631e1a1cb4421884b0d1a0bc433182b90c860d8c3d187a50ff21e9c3fb88050cee1abc2c0857b0b6216dc41d8849107a063c10a4f39867e0d144218f0d109d3cde40488069e6b19ac16786809e6711cc09980f29e633ae43aa48e98b2a23a2797c0d31e5b109c2294f2b8f5a1fc43b24f298f9e1ff43dd4f278f4a1e9c4024f258ff21e223ccc8090f313c8e0d2823305260782790c35904653c7e033831d1ddd3c76293863e9e373c1413c4f198aa618fa78bc66b0b221a0278ac8bb0e2222aa789c1a50465222e1ad85f0910f222c390871f110d22be38f88ae9d8307141478ec10eed3c464188717106d3c361ab8f0c84f3098c13c47ed8cda1a4437b477b8fda1dea787c29504653c36033826d0d3a0b9a785c7a31b0b1fe43fb4d0b80ce018c6c28d0b020a3032784c6570db122be38588ae9e03019c1368f009e0f1a4436b4f058f0e1fd2781c65b0db11d1e3a387a49e030d341704eff8cd6195416386809dfb14642b34efb8f421e1e40187868f1b1a7437d47498e921e3414747798ff21de23eec8090fb93be6348863e9def1a4436a82050db1222e44587251155219e06b82ac82f709b4336869d0c7d05e6433817b02f221d2433c86d02fa219a144c26b05113bd609286d69de7018c778cd611b7a07f460e48b9917222ec384888a8df307fc6d842d98d1a099416c42398d221be211bc237054208e236fc8d308c623320dac16d03691b6e36f86290db53bbe136869705c93bb633880cf084e1142775c66b0ca2238a774c26d05c13b8e3358ee290bf196436e485b90be218c231885a9dcf0d041b4828f1d821e7a4b5c66b12d53b9633781ad0a3e1592771c2cf0ca61a124b8c11f087a12c2398c73106a21bea4b7c2a106fd1a1e165868692db19ac474c2cf0d0d239e47382a30df91e0e3f6878291cf19b422886370ded07a60d4856883c7078c14a81e891c70b3c34248e191c2238c473845711d125ae168868491cb23944b8897308ae25b2472c8e512de11644b548e588ba118c4b448e191be239422c88e091bf117423188de9dc3194433f4edf8eb61f2e3f487ca9dbb169c76e81730ace150c2f683930b8a1a6c32c84290c7d3b760d681ab0be13b6e01281c100953b661f3801d081a3b5e2d383e09dab039405e47758faa1dd2769c47d0c7d3b462d385c89d9f00bc766c2211d853b2e24083e08d63009c358806d80ba01b2764c1bb1d8f00b40254ec58c9e1a0a761c05f00f91ea63fe87a88ee31dc43ff874c9d8320243c64ebf805e01f275ec7551d771ff43b040e381c60ab275cc7fd0ed11dce3b587ff0ec51ac60c187590fe21dca325c48b0c961ac275bc33f04ca0bb416c42d784ca0bb416b4eb58832021a759c3ed071d3ac62ed81a1044d25f62b7857d12f93abe0d4856483b7033c22841cd83b607341564ead855e0bac1b145158a2a15420c3c1870041) (ReplayFast.packedGroup 6 0x1bb47e944db8dda136a7f4cebb00f53f9e2ab83a49fcb13a424a4ecb882a3b2a7f1c38d1fc319742a34fdf806e00827eec3db0fc93f6e77683a69fb302fc32f8193058a0a227ebc74b0f520e62440c41511013f560158ecc9fa70f6c2f6452b82de14aa7e8c3b107213f3e2be804a9f9b042c7da4fcb8bee137c2a48fc988860e6a7e3c16d00413f1621c863e9e67042c7994fc38a62151431f4fc189021f927dfc6510b0a3ef628c85469f771bb439f4fb98a9609d27dbc02b00913ed605280f89f67008c0354fb187d210f41c94f75888e21127adc3b10f19212e208884a9eab00ac03d4f5383ee21da7a8c0df01ce0ab27a7c411074d14ae29585530a453d1e0158ec29e73104c01e80869e67029405f4f0788ee11e4298863e9dbb1a741ab82e29d83088475f4ead82661b9c005807a91cf007c05e48df8a0611d420a84e0917b155c1d4488d807a1e9a422c02f0731202601587551d763b0a402c3e9071d200e0118ec090030f5476e47ff882a3c1a3fec4191ee91fe62d788bc8fe310547a747e5882a21123eac4191eb51f3e20a8f5085b71c5416d46e780c23cca372c66d11cd19de23488de8a2b199c28a45518cce1542331c6630ced199633286e6873b1994372439b87020e7207ac06101e90e5e1c0839684eb0e041cd40f380c203ca03fc05f00fd098e131827484ef098c13b427b84c609ea03cc05f00f101ee02f807a87330e041cc4347867e3ab216bc34705ad01ae02e806a80df0174037407180ba01c23dbc26d1e8d1ed67aa83f51ea51e9e20888048f3b1054446477d8f4e1df23c7c7f90f1d1d9e3ce87668f271ffc3c94625900618923d9c80310011e6e401879a8eff20243bf42bf8faa0afa3d6c7f10f591e463fe879080271ff400947978ffa1f3a2d2c7e50b490f2e3db83ca8f271ed41e547918f660f2a15fc797057d0a3e3c9828e8f1f1e4414747458f1e0a3a009c74500253afe200805f1d7d0b4633582d089c7018c271468386961a0a387c42d0e1d08e633682389e2f0b3c78b4efd8cde3bf2398c66d0e613b863358ee08d0f19ac34348e38cd6238a0f4c66f03d103ee03380fa81ef019c07b40fd80ce03f207fc06701fd3ad60328eb4810f019404346f78cda1bda173c26d05cd0b9613682e48dff19b437f40f980ce03e203ac06300e91a1633586848d0319ac340467f8cd619fa37ec66d0df9159e33785668ad719bc2b545638cde158a757c66f1d5d159633785648ad319bc2b4417384de05ca0edc67103b5113e338844e88a319c422844558ce21152775c3431e711fa62c88eea8fa71fa43e94faf855a039c14080bc9f5b0fa421d8fab8a8a0e4a7d4c41107c13e1623c8f849f4f04dc1564fa58d22195c294863e9f47111c1e583990f6a1ffc3d54fa1879a0f542584f9f8a5214e431f4f9d87d21fde1df838e8193105c23a85030fed01f6017805f07021d343b187ab0092012c03d807d073203241a4819f1d813e660198f989f370efc3c64f99806a0ab2760c84700920aec7604f97882a11d428184dc9f2b116c02447538f3a1d4a7c9c67513ad3e460fe8d629f1f1ab424b4f8d805a211a7c5c1d705593e2632b86dc9f0f10a42434f8588ee18fa7aacf5507fa0ffc73e41dd83ba0ab23cac28f0f4e1e527a6c73f1e9a1d023b5c7ff0ed53e0e00f80c09f0319e43a14f7f886e18fa7bec3e307193dee0e1804c9ef31d343abc7ff0ead3dde0c781e28fdf008c3f74d4d88ca12625ffcd4d18ca041c5ff4d4d820604246a649818d361aca3b4c0230ed125fe4bf89750e1a26027bac6ef046217ca440c88d11011f7e3fc87de9ee7109c31f47ef83863b1a312c7ef0c493dc608980a501851f6600c81968edf1f643b74f6f877a1e327b6c4951ec71f1c3de474f87d23d8a027c7f10e9e0136027800100993dae1f18f69877210927b1cf63095d3d9e21d84351eb93d9621e84ae9ec710ec21a8f5e9e5f19c47974f61834a08d2171c26d05c5383623a8e0c9ebf3d741f04f2d8ce23cb27aec5af0b5a18fa7adc14510893d6600c8217032d3d5e0cc828105593d567a98e53080639327a9c3f907ee398a783c475111a3c1c27048458a1221127a8c6f509c13d3e37685f29e9b193c36e4f4b8a0625c61f489709e93196431f4f478d2e0b8a7a2c4ed092d3d0621e80be9e770eec3c64e0f886612623afc79d0ebd348e1fd8cb0917b1ba42f947c78ffe1f1a45cc10709ea125a229c67108a5223e23a84e0911b11d4376850109c1220628183f1024611d427084b1096a1bcc43fc6590dad21ee1f6853d071d21de011806c909f19c433684e4909b19c433684da9097155c2f8476980d61d543ab87fd0ffe1da43a680f30016012a33dc67b0c7d211e011804a908b1bb427048438d721b1431f4841806e0ecc1d4483f846617da41ec36f06f60ab2403c27104de0082402c55707620ea23fbc14509b91f9e3e187cd083e0f0424a47db8fb61f9c27784f51d211f9e3ed8e7709d239fa3edc4f109f613dc73747a583ba03a402c478d87d210f41c64789827e050c156472d8faa1f9a271c3ed00e9137e27183d509bd1c3e06884508df719b41ab878c8d6719b437d46838d12199438285dd0dc913f603382e184da0b8202dc01b02021fdc02d827f01ce02f202dc7f705d21cbc0328e0f0d061c043598845109a3ce41b3879f1012)) (q (ReplayFast.packedGroup 6 0xf6c1ea866f0cda17da606c1ff03fa35d24e9c9d31c2207e46bf49d383e607bc6c348db981a311c46cc1ed182d01e6015807891af235c4e988d908ba236a4e9c46108be275a46bc9d111ae11a44e95177848a067c7734c0d83ee07c40fa8c0ca17b192485e49df8b0215dc4ef517587b60f548b9c66f0cda17b28b8c02f00562e4a8b7c02522db00ac025516b820601ba8b4c03f0751459e05180bca2cb0f7414f89ed8086201a4f5c58b0d091dce3b986e691c3238433b89e993d2117c22d89ec93d327ac23289ee8cef119c33b846113d1458e2c38efca1b3031405f826b21b145867cc8058a2bf111c61c515d881a10928adc12f09b9456608e837902d1455e76f8494a2ab1ef48a7515388da0fdc3c95151805e09d225cd14510ed12ce25983cf0971453e27a841ea29b1b9c001806aa2971b8c2635149859a07928a3c481027a13728a2c02300563d1c03d884700920d24063823f033e200a074c0e9228709fc05e5141805a0e622e7c59511c5171e2e383d10b9d1cc60d88564899b1a442668730a27f120407d513d8042201c0d582aca2771a4c34a83e086970d2c1ce51398ae2145289bc019033544d61db8037117944ce1f483e0a2630fc4897c123096144b63a0873f0c9e238a895c6910e521b52894c68f04c91a26344839c86870d0c1b2512787c60e3a794cf29098544962d385caa2471a44359512187ce10927a2c46d1e89447e23a841507c1447601381fd00d9446e20c85f0a1ef0e0487b50b7a16e3ed288cd08701f1445e1ed85c8a22b044423d84b0a2270f6c25851118cc63c2c1b1510f8a02136a886c12900e9442e2d585a9221311047e2510782263ed2882c75f0fcd43fe01190fea1e71f0c20f4c1fa1e6307a26dc41509b53fa67f4874a983f307c5c04cd1820a11c424a4c1f9b86334460f4d63821604f47da4cd19b8a33446b183bea2074334831c66b0b2d358e011802d21f601ac03681011ac63ec46e384f5020a107c68a87bb014a1ea41cc84471b9212048314d638a7a14d46b181fd1b99440629a8ed0a1ff01b487dc75721f61ef420f50fd895e3dfe2d585a908763dfa87dc02d0eaa1d643d48f3d0092117c1cc50f987f6107c3dd8ebb1ea943de7dc85a307951f0e3a987c2a1eb1bb426f50f3812e36c2877c3f521dd43b636384aea12b150c84a4f9d8a863e72668c3fb19a141ae1fa802320d643b2878c7ad0f7d43b6016874d0f5643b2877c02d00d61d543ac87a91e7a43b613a85771f1943ae8238f5ca1d320440364e0b88e21e4a668c3f51c1602446684ff9828a3fe2873c51b0a3200841d583a9081e1c3a872c55b0559438e20783a8a1c33aec86250df802e016286ec1930189436e2d385f2a187197c861418783aa07240c390d981460ab286bc3b110f54356171869f07c1434e35285cc8ee31dc40c150d18882433e21c90cda0d21722865c5190c7d432623f847d2165431e0d58172a18b00bc200807a87971eb41e54fd9814a3dc47ec84e2a187064c1445079877a41e2860c6ed0bd942fe2088f5e80ff088403f508581fa421407c4ecd880e3b3285ec2b30cc542ee1538234a17312d425886590d2618fa85bc35501f942d62428483216714b429f863e88af115c1cc50b18a7a0662857c1ad0a3e05ca856c3b30f1907760e781dca157100c3c850a9890a0d4c17150a7845e08c415650a5885a114a851c0a501f93f5e1fe84471fad428623a84aea13f1d343ab8fb2a13b029c2258430a13700e401d82aca0430fac8105099879e121424190979f860e4a7dcc3ff1f714256101819ca12741a41f0509180320662847cf5d1d95423602082aca11701ec75e806a887f0fbc366843f096d42262d38ecb80ce3b2a843c4b701fa42161aa87b6a107411c31f50218a864082840c1c11d8d22f620888bc89db13b4249507f87e6083403a507d8b4e3ea283dc1ef00d9412632a9048a0f30fac83bc535071d41b6223906ca0eb019c05280bd03120082839c0bd0cc202fa838c50f096941be1618288a0db0ffc2a58396a0d71d5c03650698b5616a431f5067817a02fc3308288a0cb172c1f086a508d61262831c13d01f1418613a821d20bf15242f8505d8d4a124a3e4c7ad0f91416e2238398a0b312147da50578a6a3ec282ac7930fa1414e1f583e0a0a310147a3504f836e012a826c3eb2021412e2d3884aa03b101480e5049858e3d0a823c0a70861411600f8196a03f07bc0dd901f1f19410e13a8f2b1d7d41060bf8273018940fe0f7903d837640ee43b8f79108d40e600686b0a06f04e4043503587d614b429f83871f0a12dc2dd83e0a0670414818c4331fc940be241863ea05b3de4036502b87de1714814c6cd1f0a0f82813c1391f9940961a987b6a047407c3f74f4988523d22810c5a70406172280fcf7910ed4076099807aa037150c7d850199d7a3afa80bc3ef202b1b1c2e2501387d60ecc808c543071d403e21584d308a13d2634a8f48a01b1a942e2500b8eaa01c2804c5430725401e3a187410d221bfa802c151010d3c762998f1ca00714642b250018e4e1b627ffc3cd07ae17227fec42708a13fee05d819c9fab101c7ea4ff9882e1382071c0eb01c53f962368fe482ef05dc0094ff78ebe01aa7fac5370b913fce26287d30f5d3fc63d5875700d53fbe32c86d89fdb1ea43a54feb87d614d42e44fd38fca) (ReplayFast.packedGroup 6 0x65c40582b710da0bb419f8701049e0d8c3cf87991e6e12fc2ca825710e2486c75b88e3916e1a3439488b49017015c44a459580c6019428880a0897f22a41a3c895242a238c2ca88b2856f0f4c03183d900ca0ae415b88b3103a1954029896b03a61654050816308490b6634784bf10160d1c3cf8799067e1e8c7928d850ef23c9c16c88b48e671ccc43a52298c8616043314f278e02018c39388b305723c4c19588750c9242f413b858102ea218412d82149e27018c10c821702ea08f412d825310c221c42c0819f0389202e17882eb05de22d443a88330e521c9c05a88a91e4e22ca1a3c33f05aa1c04031801d00ca199410b821510161cdc194887503320d1c124887106b63c4a405c0630e02199410b832b10ea0abc1b2479b82ea22d439b832910ea0abc32682768e6f0d7c419805b066a09440c688608e67193413c4665847a096c1b182b510c112fe38088b7073a203c3a3880b0f360d7c332883302be22a439f832f097d199619f82ef0cc91a3e38083df07a6019c2e285c90d923bbc43e8737116648ac3938733111222dc454833f097e20cc177839d1016203c3cd87470ccb44a41b280ef056e21240a9881c873b1a3c19f806524360e7443885d104a608da25fc0671dde21f4347833f02b6054440e8849056e12fc332880f0e8e0da41b2825105d648a4430818d10e91cde03383df07a617143648eef10fa17243808737111248e4419815f02b648da91cc33f05720bbc1b287a30f3e3c946c287992472099431182790cc621d42c088ad10c148e6077884902b2054c91b473787be0f4c2e28737247148f6444923b82ce48e60b0923791523c9e234881c8d5f0ae432182f10d1a0d9479386aea46b1d1c1b2523380ce3ba417282930c521a12918c64904ed48be160922d8cb60a22915c735059622ea914c2eb10ea481c45982eb05de21d441980b50176489e40e846711414896181887d23be22d2911c8b50b6e0bec6e6522183fa359a90fc46311654876327867ea4371774389868f069520de0338836a4330cd490bc35305cd238e90a88b30caa238a90ac46308d2228405c881c9de7018c779821510d93bee13b8efb06c9484e00e904912da06628efc067063e3bba798c47123be3cc40374f418d9612d278ac01b1e8122be4578f14a13f008c015909f009548461918216a41f057c212520d876a22f2904c6552411482e0a8815f09c148261638684a40f0b1c32a8288a40b10048305203865612da900c6b30bd947fe3c78781044d22b61ef83d300c60b0c0c682190512197c32d85c489230c4c780448b891622b4248889ea3fb1b242e547779e6e1dda452c3dd07a6143425840479e7a011a41bc3531dd120b60a887e4891b1b4c2e5448b8916123424788a4891720b42458836a3f71bc40a384e0a3f33cac7dc47d78ece1f5a096c12d23e547de0f9810900dd41ee013907a8da31b4431f476980ba1da28fac03d004146462029190a3e7082403a51f1805e3ee28f7cf63092d3fa67f48048a3db04bc06c816893af19d427b89d6a3d7006477283a8a103009484051e987fe470a77ac4af096218b431b8ef48ac714642b14ec7805a3b1c7f68fb8a3cf02a409b80f8a3cb0a0c0ca51e3807a22f28f0c0a301c203028efc10501e5477676f806ea3b71504297863ea3b305640435117879e445a13dc2b304f5475e1418199003e09bc8eac16d1f5d474e20c803d0aba0ea28e8c15f20fd21162008844a39f169c1f7911f13020f828e6c53707e608347685061805e3aec3d490611d85472e0cb819d02de0a1431f51c9805a111c7f98398a38f13ec20f51c5877a0e3a8adc3e3075e0e2a422c7a91d7600bc422807b0886456a8e1c02d04e947060dd804aa37f07dc03651bd9f0a12ba8ddc0d308a146e629b85c6a36f0f8c1d7838ca36b125c7fbcff70f9946ce1f385050849455e8ab8070a363070c423437186e209828d7c6c90b8d43b623a850121d946b68ab806ea3570ec41c7508d804643ca01fc03f211946a61f6838ca34b054c26e491b9236469448e51a782063ab28d2c463123d26864d38467134143a620f81eb21d1468e3e0841ea34300f420983a69fcf10447f3519f819e114a879c02b07f643cc024519d8c163aaa560c02b00462b028cdc3e90725466600f8198a32f1004422519587f6107a027c04f0eb1464e23d8fcca32304cc7aa518f83f201c2871c3e9071523fe25386590da923f622990e308a10c2e0578020860b114447042f9860a0c2c17c89b291f723f44c388fb05d623fa4c3c8fd05de0bd44c3518b83fe462a4efc9df12c615d44b0498d80563fa4025498b9bfe07fc6e5498987ee0c3e277841e85fb09ac187898d13120bf447d49858aae17c4119803d08a20eb247ec8fd130a0c044c5498d861e0bdc17a8908861f09b4135898d130a0c3c47e518183e61be46de517f84da09ac8c048dba31e45fc46d518fa2be1be460e515f93a630f27c0d15f18651b0e3618f80a31b049419b518b83f235ba4c9d18b13262624175898ca317462c4c582f7130d462e17883031309462608f843d0185461e1fd8ec29e2300ac7888ec2a30b09ac13880c2a307049436584b2a30304941bc86cb066945fe0fb89d29d5b3ae475d84051d59149e2938f84a2fb00ac0178b32a2f70344010517987b60f546c3c5530be135d62ae83ac988f))) (q (q (ReplayFast.packedGroup 6 0xfcc03a42b1814a03da157c0411f8d09de1fe905a84cb0fac2a3425f8bca17ac1f042598342176c28a42398c8a15fc0bcc2bd0cc503be1ef83d900ca3b1411b405b82f222cc11c825910c2097c444872107a60f7c07785c910da016c031801d185e381c0ff81fd1ba235cc131c28303350966077886d00b60f7c1e9806304b2098c2e48c2f03fa381a131c25901de00740db819700b635ca12cc0ef07be0f4c2e481791166016c39087150e3e1c2c44488b5115222dc2668691114e23fc22c88a082f303bc02d83df07a60074824819b0b92096445a922b0c9e22ec44482cf10c205e46b987130e4a22dc4548f0d0d2244ac36b84ab066109661e983df01de172411c886d00b60f642db826304b2218412f82570b1a222443888b10be21c742ed8eaa84b3098c2b680ef10da16dc02d904910ea193418683d307be172400e819b047208f4158817904ee36b43c5871d0ef622240e28259033e21c2131c0ef10da16dc1e983df0b92007402d9049033625b43438861111205e438e8dac847303bc1ef83d30b92098c45982392479098e11c888901de21b402d8063003a48ac16590490e5e3d0c0cd862911b6098c121887084c7019c1a7815d05ce0ce211cc0ef10da016c00e8239116641240cd824f1de508e639080ef10da016c1278dc081df03bc13282af11120adc45982b9047222d438c82d504c621f419f82d70f460d9216bc0ef04ca0abc44482b7116608e445a871900c60b5410b821504c63c943cd42d584720f7c1e985c484730abc44482b711660ae4077805b00c601948ef887d04720b54108832b10ea1c843248dc1049221c40d28f23046615b41ad8663116e1fcc79b839c85ab099415b88b3055e222415c817500b603bc11c818d10ea48c43c387a123be21f419f872106c90ade077805b0036412415b82d505a20cbc05e42d5916a016c07782b720920abc44483df07a6018c00e83d900ca171438e821504c60664909873711d2076490780a0856f41241ef83d300c6007410b821103320b3c45d85c4855f03bc02d83df07a6018c157923b116648ac1658f430ca60adc2e28216856f006c19280c2855f016c824923b1165099602d82e9055e22240ae8f0102ce0584419887d1152207417a887520920992157c2e901de016c1578875209222b4459823984722182157c2eb244908e612887211b8103be02d825d111203bc45a91df10fa08e417582ef10ea20cc82480b50176489c459423984ba222402d82af047222cc3908dd084730abc07788b504ba2224129805b1ba21c4c11c88b6855f03bc45a825d1112094c438834104b6218411e805b00360cac1978875055e22cc16880bc855f0ad42c086490e42444211cc05b07be0f6432788bb0cfe0a4c11c85f10b162252077c25d1112094c438834104b6218415a823d00b61c7407783630f463c946c292291166412439940ef87be0f4c35285c504ba222412d8861056a094c438805b05d20bc4181887d10ea3c3482488b711661a0c3bb8f1280b7018c380868f01de21f478688b700b6477c45a8263047a096c12e825310c22224438873b056a067c1a28683101a203c3bc87470cca0ba410c923302ea15b40e242639e1a22dc8ef88b500c6085c10a82e9062a0c640ba888910ea0d14157864d1df5016e077887d0d1e019c031886d00b63c047778837111222d443883070482098c61886f91c21098e077887d00b63c04444886d106e21c412080671dde22d418384fd1dd63c3445b870104c621d415783630f3e3cdc341426381de21f4033805b05ca18a4774829310da007415b81970511016e43680ef10fa3c3445b868f0e020194174805b047a0ddc444834504c63c7c45a82b710c20ad41b1879f1e6e1a242e882d506a608ec2ec81b111610b5613180ef10fa1a3c02d837710da098415bc0ef10fa3c7c45a8f0d116e1a3c1ef83d904ae17cc43885b70bba3812131c0ef10fa3c3445b868f00b60ddc4448345047a0ba43808875055e0d8c3d1879f1e4a3cdc131825710e217741a5862304f1098e11e88891e1a22dc1a2870110ea0abc1b187a31e4a019c430817904ee193445a869705ce0d4c130405b803a21b402d819b1de6093c1bc888880b7019478f849106362224419805b049609044308871034a0d4c11940ef81de22241bc868f01de222413182b710da007416a825f032e48bc91142d58d1e03bc4448263056e21b4031801d11b6065c4058595097d0ade031825d2421098e07788890d1e018c131825d06f2085a131c0ef11121a3c00e886d0336018c1be837911b503be16c886d05da03bc19f8875055e1c041b287a31e4a09e413186410c9205e445988610b9e2252077c2d910da0bb419f835f05aa1c0415b82d710c20ad412583630f3e1e843cc87b3068e22a4077884904d60f7c00e815302a22074234846508be22cc44a88a1114e19ac1638655240e27ac21383370a46210a077c8a905da0cfc1af80ef1066056c196881d240e099623488b281df04bc454810101de05a48948265116e1a3405c88b511421c9c90f432d91520bb4380832d116a1a3432588e2868f0bb419f834702b22124077815f1065238e05d88a0868f44a4471826485af0b6443682ed067e1c040318065068e22a444a842300ae028411e825702be05644388367106621243cf80ef0f320b5a15bc2d9003a) (ReplayFast.packedGroup 6 0x4a6e1ed84b6a5330fe467c524387f64654921807aa52f029494ac10b01794a4e1db83a6a523181c6e8524389ce490a947c6d307de1732944cf47251245b2946cf5102d14a2e3118cb6a51308740db8260a50f1eec8e3514b880e11cc099914aa2ef15248bb528586a217ca93ec401082a4182114c22924f94a0e09780f6822b04547da528184d609bc0ca527f825e431293ec22b055949ee0ff8b808bb73afc2ed88e29eaf443400c80391ead49e63a98fb6836b00ec0da437786ee098293bc0d9210d49d608481031a8149ce24383e084fb080413e52718aae3f9c8b485ed1086114431b86b2a4df10143c8526d8ebe21da935c037075549a631b86d4a4cf00fc22683ac9fd300ac7f452658cda0b5a931c46d0925498613f82aca4bf1eec3df925d9d763cf48a2525b8506239a92cc01f0185495e3098dd0a3cb09ac136833091cf239c8f24ceb8bca33aa92ac5e519c9494e2198f32a4a319ac3368740a48b08044454803880e00ac3aa87591d763cf403d8ec3100601227ecc2011fb13b9e1118ee6917b10442ab88bd22d249140e6524f8f523842926c7650f5a3842925c09b168904de09b8faea493041484f524783fa326232dc623190514ee29d865b033922f62088557117a16748b480410cfa0ab4922c22b0dde0b5a03cc12f043a01e2921c12f02d1200e06383490446200a920c5fd1979421e1419086873300b41cc450b87ca142a850c3e509fe42828f0c08d16dd41060069040a3af04748eb40e1889e18b421380e123c20474144404f8376013c83d4f959e6200b47ca523f828a0b5291ec3790e7d48ee9018bd6a47318746ff523786f2043c0b44317869a0c5c3db44b3823e12ca919c1c31d8d48c62ff86111d0548be0b780208bab1754261522b824a12ca914c1ef1b19489e0f78d6ea44b45d442752238a0611d43e7521f882e0514043521b8502031290ac45309c9484e2fe8dbea42343c413b520f8ce219b426f5203828a1e728fdc6ad020e125a8fcc54905a9477e1b98168a3930234597433b842a0cea8d9c7a90bc9468e21381db0179460e2ff8de8a303168c1ff87908dfb0d4437e5177843a0b5a172c69f05c945ae2b083aca2cb0cac062400980120c528aac16f0a45454637985ec8d471bcc351512b8186007c0cd50a38226428a894c6e10bed42ee15190baa2230c0c159510d84d609bc0cc50ff84e209ac06040e181c2028c05f50ef83aa07241564955a3262fda125c11501f90906125824112a9439e1418216a1cb038405180d6a157183c2fe8e389c77183c3098e3a9d4f182c30e8ea68f4b0edc3d290e507510d4e1a98234829b05347e0c2311e713dc62098fc08d133dc408983f108f622c490186889f1708c40a68eb48ab3072c7c541b58ab206d2843c0a5022a02f283bd0b907c1418e08982b090fb0fc443e48ff8b4e23fa82dc0650062201a827c1d105020672817c029209e1f62812c1f91acd404676f8070a01311c408284969feb19b4338814509c93f66141811d1fa70dd419d4fc7879e0f6c2e54fc18cde19c401e83ac96cb11c42368b649f73180c3038e969f230dd41be8dd09eeb08144444f5f8cde0eb279bc3ef0b8a0f6c25748a1879a2282798c3ff22813c9e0168fb884fb074413e4f2588e211b46a14f2384e209b407e4f1f814a045414180c29e2f12148174f13879e0f6c2e6427d84fa0672786c65f05113c16199810f05cd3c0633880d305593bee36491229de719bc83148ff8aae23fa777c3ef0da60494706431f87fe0c7a15ac2b522ed18ce31990e69dd7041479846af8e321aba4c3c3fd23910be617c89869d9f008c8774ec59fb222b216ac4151fa50ace15982d4891704042454ebd9dc2484a75bc50923f538462008f749aeb07fc8b54d6385d24602606c1f718191be60fb86f88cef036433b4c3183fe3e424f5c29d22c923fe116911a91d3080c7fa42598ade0962471c40122a109ee324827a91b7102c8d948b7882235d245ac50f230522ce09e8fc091630fc4886412d87e204b2456c3ed072522a60678f2c8a5716b4295470f8ce21c3a453c6511e2d22861eb85ca912b1b4c1f782050b95222e141819c91131b4c2e342858c7e0a140cd448d87de123243ec47b1f5121d623d8111096921c63168f42898b11b4262486d8bae3b0a430c0a501ca042c04d8059017a0b0c83a81e0909303947994843911617b2419c5190b123aba40ec475101f140c258480d85060abc7a880bc901714f41c847b387660e3a3cdc3bb224d142e28584248f3311e4859478b87ea470a3bdc10f05ba04ec07b4779827a120408780f88eef169c2f84737805e10048fc8ece8e671ef4397c3fb229d0e667ca83988d1f3af48c840ad815a0082346c3f709d6107a344c3f10252029423d9087220d1a0e329867e8ccb48143a5449d886a12747af464d8772193232ac3f521fd193629e91268c97008c3f78f79237d190660f90108c4712046b145f587d60e4a2f7c3f50bd73cf43df914e8bcb00b413b45cf877244822cac3eb077241da28ac02d0eaa1ea413b44fd88da1262266c49507ee12fe3e591a289230fec082839d9f660d2e3ab9154868f0fac804434587660e32196c40500f50c961dc878c863f017c01790f68637109c227431588da42aa17ac5251f610b6618f902485af17d41eb85ee85ab48c478290bc856f)) (q (ReplayFast.packedGroup 6 0x1e6a17cc8fb05f2244c48682ed121d244e17f82f31225270e5458a8d13861c4c4f84a8f83f236c2546c7110e4a272a545c7210e3e1c2c4e34a838b52148a53fd0b30f6529b66e886192521292e23a84db1e5e1e7251ec3e9223d134684880588997134426583e0946f150c0cb4a2b87de1b1c8924a29820a01aa196c02b06590bf63298f4283cb0bf40f280550bfa183c5478a29163d079617e81e500aa184c3078a9514522c8a0f2c2fd1496079453f8a2983a642c20f2ca290f7a1eec75d83fb04da09c40f28a6d00ce201c014810b250601ea0f2c75700aa35d453f81e5153528a61be80550b6218e48ca860f09ce2a2c0418b0b0d1a2c4c3768f4d03cb04740f242fd80aa28a430985fd14962abc02a81fd004e01b43ab87bd232a0bf4135827109ea462458742fd80aa07f40ba80690b6218e43178a2b06fa0dd47c882190dae057417e4a2b80aa009c0fe806d0eae1ef41fd87551d7628ac10e85b100d205d451b8cc100561d6479e916d036e03649218261023a086251bc09b140128ae75f8f47153e44d45004a298c1e0152513c03d08260ea2079c76b01e52876135827101ca4a52504c3fb1e8d2816240826d04e24bfa4ffc097144d21ce369922a90bb051479c426f80ca09bc13891f490270444791429b8b4e0fbc88f41e584da09ac1ba82010661020e13582712311015655a805507d6020c0f2819510ba14d414e829f00ee010c40383df1fd607ac02d83931e5a025c4098a0105360a445148025005609ac0368cc11e7e1d5c0be87bd10e6117c8ca41e583ca2aba431c7eb238e18820f2c08300aa21744098175140200ac1fd8edb03821d2c75d8ec3043a218c81d81e525c5218e1fd8a010056204c76d8f3d0f7e217404b826b04e246248a78a3690bb204c500802b10ba4b8457588770eb23cf476d8aaf032a2b5242ec077053a0a7c9748043032a2a5c30e8aae9027204c53f829d05360a4414f92ed1451204e500802b07d601dc14e829f0046204c0ca8043100e2b541ef8feb11d207ac9638a82902729fc13ac29d05224b9c546820303cd015602a827514fd0156978808307f627fc1d9809b00aa2bac013806d0c3a180c3aa8ac315b21ea42d390611c2210545674055853a0a4483c817503c20ecc31e829f08a618bc3428a05037a4b7c02a886310ba118440949ff8106026c4ff829d05360a4414f80951451281604a8a2a93ff0a74148907902ea0784575802700da1d543ab8ebb0f521ef48ca86030c3a2b642d389ff158643148cb9205097a105455549ff8c5e3f7c01b885700b216044b5889681074c1c0418a4a84eb413402b8a8c832b0fac981408384de09c4032905b004200a401e8195147a02040418ad515d628145058275004e28244ff427580da1d5450e87a90b4e0fd482f827495ab2bac81d81b7151a195456a4aeb83d64b9c97d4a13a5fa4bda504c27104d64624509806925e60d1c50492f50866042403784f522092b569778ac2951b09bc1358543033128f614e829b05220a7c0458a28832b09bc1388065004200a482d8a1915aa065454680250376012c3a6875720f628f20cac26f04e20194010803d15d6416c50c819503d6195451ec08b1479065614e829104de09ac0ca53078122292a982c4f50fcd4c0e29a91aa83cb0a7414881e5040a4c061ba8260a5ff04f407f52fd8d92084297dca9703de29fa97cc1bb1f1906560cd81950a7a079a97bc3eb0a6a171297ad2e103e62a6a979c20b25cd4bc655a9079155d4bbe50581bb15054bb610692e6a5d710f48c252e980c6201a87fc43d21fd43868708754a5cf09bc1358543033542c6137826b21614b161f583b125894b961f7907ca5c707e454d52e1853a0a6c148829f14511dde11684190eed208e4118fb29fbf09bc1388fdea30b04a48c2492192420bdc48952df80a2201a791c47b1e452876502860b14390b1605f82c501854b760e0804c8497029416f824aa5b71d0c39f867d0de20ab296cc3b125ad147628e8564a5af14f44024533811e2e1a293c5330a4d158e0478b8c83d307a42b18ee5032d4b561f5853525430e4c21c92a0a5a70fac09586d30f1a10f47d8903525a30f5425b48e780460a0c0168f8d009206dc06c88e6a48b074c29e9244a59f1e347d8853d077d4b362fe860317a14b2e1df904c9e6f1b1c79b52c9836e165a3ccc4770f314b1e87d806ca58b14d41c552c3840a14d444443ff87fe111c2f286e325831ebc3e984c2a57f009495f50f7805a0ffc87b52bf83823b1a95ec38108da4aee1e585e493df19d422389eea31f009c8c745d38ba60e5a95cc6370dad4ade0678454945328a451382ac9903186464052ada55a35b26d7c42b08a11b4630186191b5d1afe35f86d0a317376c0fe8d64986330c48c54e45823a0a0c1984d51886e029c05f4d339a66040c0848d509a6734cc0828e44a56b07448224329865203028c5d18b1b994ace30c8dd0a563101c7f441d183a2071c15652af8c46324a956c1f91b954a469488e48a04b40946e2513da27a06bc15652ab995e07e464c52a98d8e143c79b52a7970207e45b6423b852a08ea951d16d043a06dc95152a5820a3ab211dc29304754a8e0b38260a107007c7c1815b018510fe1f7843f096e1aec84152a1840a171c36790cc901f11d408f880ea53f1aa47a250fb87ea43ea94ec205235d) (ReplayFast.packedGroup 6 0x111c1e187af0ba50ffe27883fea66f0df456c53358b4625ea999c6a523691ee62d184070f714cbe9028754a5a313d4804523389ea46d2707c6a51c1d27fe54b92d1013e4cbc4ff49cd939227dc4e6488f882e140c0a2888e9013202443b4ed5804648ca138c26b04e23b52998c7a105154cbe0f28aa4a5a3024454b529b87623f9c1e885af071a0e3c2138f9e8e930d240638748829714fc0a5492392461604479491583fa37fa246c91509190996132838ca0bf30946db81ef1ad13bc60fb8db6988331043538c3c98273bc40f88c08926307f46f84917a0be31a40f88c12920f43b477848f787a60f7425b482b966230ec0e08c0a8f0713dc2748c748af320ac01045738af215cc49945798af223d42b888f68af315e42bf89308e2f1e0c11342fb922e24dc17d890682f316040bc47078e2e1c1c49c525787e617128b5c3cd25a1353e1e983dd09612e8e0b7863e96c72d8c59b8103174531166d88109020e2fda5ffc3cd079e138249dcbff1b9124b66e88dc909e63712386c70d12751c0e495892d0e0624ba4fac041082245aa494c929180231140838c669253372c08181091a9d24561e8929a9207240c48a82fb12510c461888dcc93b70f341d4497d9b9a495c6e249798cd619b439c49618a6e167a49ac70312ed15ce49a857311f10e8e1d1897d12f227d24afc5fd1d2915be2b7895f0aee276a4afc95f0adf15bc2be8960869b0d34171532d804620e2889c1a722254cae09990f8a65316bc1f05327804e20e2992c5051ed535362388d4d2011400e27b86a720113d163538f449f530e941d38519036618fc80184850b5e3ea2991c441212d4c868598fb0a63f009498ec1c121254c2e099930aa63704bc19653198802465c97d844307b6136a897c43d225d410e017840120854c5e33f8ee10c9e171295ed0c5232e12f420f436b87ea4bec959418d831a0daa889c1a300413b5e322857b0cc51a6634c86f6897f019420c8ed6830b12fc24d418187a2444a002c185000a0602912d2bd1af648945bb52bda57a38ac0dd8bc0a57b06f40e08b96a4e7110445650d58a3605ca851c63b0c6a121a4bdc3fd257914860b9863b0c6a148493949798aee25ea1d1c5810aea15ec4bc41278e1e00841d180d508a901d60938074a12704cc4c6414ba192424a08bc481220e428c0a5811721a916f686485bd20a54c560fe8838a627070484f4ff180463fc447153118b4e1054829530f8be617b40d88566a61b42cc1c7530b89de43e285ec3d520693c6e7ae8a3c908b21141ed920493e7102c21249b584623ad24d9c48509063e7a03ac3f300e9244e2bf817d12250dae161922c86cf09ac16182ac85170dac1458366927f1c4c4f9430d861a0bec4d944c1927e26b426089a49123225c230889090cb192478d90bc90a72194126824310a52196428824710c90bb6176830705fe26d2320c3eb0c814bbe21984929d9300947644a7f87d629fa971c3b3006e0162918c1bb244b070c6b64d639ac64bba7a5c3ef1e95072e0f78a8e836b072c0da52238c2e48c2753c6171d4d38ee30b90aa93d3185c71d487d80ce21f2357c33f0d5d19de33b89e89d8b044c76251318a0644c2872c52f25c542de05290b6a13b11f484e50a5828e488a7fac415244900ce01990e49f97105c7fa44cf840646e2069c0d3099d034606890a496030154580407d880201f24c2c411130920061f58800894b10547e5449d894a1272406c11d1019472e88691caa1730f6c85c53098d320f82023c1bb004641ec3588759001a011a983c4391f3d4c0e29e81d90722067405c8058861f1eec18752ff826611cc2778a8aa5fb008c87d8fb282ab11ec21e919312e20554799513188ea44c297dc02f0dda1054821c5f30bda08742a490429ecf0fec7b352f587fa00b47ddc4ef1f751e9601b87a4a3030e048c052f18eae1cca977c6f91b994bb625f84949fb70ecc01b81d90a7a01643d98391079a3f6a8e0c02523814ba610688b0a5cf008c87d52e382de4b862ae8a82a5bf1b1c7e38f4aa58f046c83f516f837645ba45ec3b111791dc6012877122d94a5631d8546a52308342e45283908608ca921c5ed1086260225cc7ab0f621d5c3a9876720f612e2915c51122b948a61eb85c4a44f3b843418392a4230ee48ae51f5887a46da03fc40700fd46261d29111a2d23ff2267c4cf1ff944160fb9228a1e30a4c11950ed83ee489a865c109231d42c67959196a0e31b84261506188e213a4606c1331515274e60689d2a033406483d505f83de07dc6cf49f78e4227da4e4c70b0e261c144e449f78e3a27da31ec29f0c7a1142344c43d0d113fce2f181b10a39092e242824a955f1ecc1d980370c662aba7f0cf85087d3eee908841e9ecf13bc20f90f11c213d2e36390709e8722b427185c1096d3cfe45685c51e5f10cc82e4f239d861f5c2614cc18aba3f82591c4150be1083e23a8f4a80eb083c03a4b1f8ec61eac2ed4b1380822c3e801838e90071d5475d8fd510052c2e3ab8a2895b314247dd4ad588fa11fc1ed84150dda44942e485ed0d82432a567cf6714792b0e282915c955f1ecc7f08344955713fc23a86d3025612d254dc1051f652a561fc914e822f045c8f94a8d87de43b228fc1ad0a3e159a545c405088e3fcc8cb40e181c211524f8c1ad0041244e38c911091f70f9c2e5479b8a86)))) (q (q (q (ReplayFast.packedGroup 6 0x192216cc61f05b1200e2d58c12900304947a0430d840a47f2183c30706191fee38989f68feb102c99247f38a7a46aa3eec40d22411e861f59100836b08bc0da42458c9e091226ac42b09a91e1e208935080fb008c03e477d87e63cfa3a3d17510011cd601188028e47494496d471988024bea36fc41124e11b5e1e78ad48cbf00ec7ab4649852e499a323c3d12171190e1de93028bb70fbc96f45c387d23d0a2bfc5011495151e3b78784895b0d3c94244ab82ae021a1b4c29512dd0d96808849686c73aec3d485da86833cac7a3433f80463c4219ec66f054a0aa4336883e8653024465f43038c0a3a22180c1c325ad0bfe20b806505df11fc994414b87d6052a0c5c18b00410bae01b929285b3184c3038e3c859b2484175830312310b26033847b25c90af631692b8857304f489f42b38b4e10342f9427b8c3e31ea13cc6191b81096623891b484ab1034129c1b11dfa17b2122c735267d08e611c89ab0e16269a11cc7110e3e26b2104d37b07d60e3a0e2c0c10652481a069c32f01a5063e15086ef0ac906362f292790f6105f61d88fe682f31a4432787270dad034e2568fee819f082427140b78dbe119423489a2816b0954164405380a627944e082b9016a279c3218719016e26e48bd8319137a0cfc0678663246a1fea067c56d0b0215ec2ba896713ba278416181910cbe06a428c81e1040a151a05bc0cf1282279405b815311ba119c23080d3139d033e4f28053016a279c4e087190c860ae441d9340816b014c05b89e513820ae439080b5019e273c0bc8865137105e639082b9031a0cac05c89671ba22374128850905161e8c6c284611dae27544ee8ffd052e430a067c0b50e420ae432386630fea1fec3c3874704f226e40c6832b12ce09440e282391b6102d62bd80b50cae277205ac56d0b0215ec2ba896713ba27840c785c11f79014e05b89c113ca033c4f38053124e02d425389cf0c8e0bbc4de82d913620c044dc818d12ce09141a082b90e4205e43fd874706d102d606789e705de26f416c89b1060226e40c68967048a0d0434b82e90e420acc78589dc80a727944e080b7019e279c17482b909561c8412980b513720bac4de82d90d2e26c415989dd02fa259c76b87f30fba09644f081a9059a0ae476b87f50f0e09ec029825b02ea077a159c5c11f11094e4f289c1016e237412989bd05d60acc4dc4253819e279c255826d0d2e033c4f382e908ce273c230885f13aa170c33884272619033e1848303124e26e405a82b311b902de4f280b7019e26e211cc2531361033e4ec823913b2118c05c89ce816f27944ec89c10e4602dc32482b9019e09e43c39330819f27944e089d9016e192415c82790f0e1e8411e89c1016e1c8c15c834306ca250419e8341067e26c44de826d010a3c3c06740b78602249c234846311ba02dc4e742b38176119c4e740d381a627520c6c32b031908e623488dc819f226c231846908ba273c46e89d5115219c40678427015e00fc15689f111f907161a0836282fb26e40be89e50afe071439082b2838b244c4f3817d0afe0af417582ff137a267416c89b1038a1df43fd872104713c2e15c83691e163b5a84dd09b010d0c8e00d80bc85830b04191837e836317b40d885f2a74f0fac2a185c8a74b009c0fc806ca7470fac98653a187d60e329cfc5a70bd9304e35a85c4920f304c4838c2a9827241c609539d8a4e12fa783cfb112e23eb4783539b9f6210dc7e1539988f244ec25b5397a21617d29bbc14502d12e8e35e86cf068e150c21c8ba326ed3f7e1fd88389e83143c7a0463387d20d1421a843b0f6600dc1d983d507ba11e49c48fdf0c6618fa9cac37915b14e4e03693918eae4e3e3de8988a71b3aec2d18791001e3b329c5c43520ef3e1483b53898ce219bc1d247998f323c4a9c3d0b30b894e1620483b522410ea630b805487170fa423b84791f3e0e2c21d83a8808f07bc02343a987aa0f6c7c285550a4600641d45383a3da01ea9c0c55d22a94dfe8cd937d9f0a10d47ae9132891b1b4c2464329865202fa9bdd0c926214de623a8501149612ba9bbc20b04c513b623686a709d94dd60dd802525ad21fe89d887ea3770a8414981e689ab13548dd41c5833e09140e2537387c60e2a9b8c2e706694dbe2d383e7262d4db610382b6a6d711ac2495369890203e29b3c02d009615dc3c544cd89d611b426653658dc217ca9b1c037076e01629b0c0a521094d7e0f88db0a6bb3dfc80b535ba536212a9acc3cf13660e3a854c1390216409c85482b0a6af10ac269848685930b240d281de850b3f0c14240f381e61d8a21bc0a7086d4d5622583ac886f04ac141843701854d4e1d7904c93df13c44f747c98bca1f247f25351808215841d442f585ea060a251c41909454b5e015916d0ec23b323a7c4f5107112a61de92d6894712a425184ad0e9d4d3e10388b0a69b44748a2534b8b4e2252816c027205a42029a4c1fd10ed127621d849ca1a3150c86883468ccb00b4332804aa68f0f8c1dc838e8b6711c408284f500ba0e0420f87bd0eae1f1c3c9806f0b6640229a2c3eb0bea42740a553438d5a46d295ac439017d02a605492b4a4df017c937534185720d0a99fc2cb0d014cf61a88980a677444c02c517b86be1cec4fb8dd081ab03548bd53398d321fb42e545d3888e0f1c1e184ef0ba617563e985d48ba7) (ReplayFast.packedGroup 6 0x1a346dc4117812a025c08b41a39e06031208bc11700ea1db42d383f30e520f2453e80550236018c29a92f724e6457c0d1872f0b4e1ef43dd87c71d76481486283d5025e3ed45b284f50ef9068e7b9876d0b4e4bdc29a85f500ea29f402a811b1d76361490290c50cda1a4432285e7025e068a08bc729079229f45c68a7d0eda046c2e881170ada1cbc02f878b1add045e0678dcd022e3d9c6fc41178a7a0fb41c984330a56015403184bb082a0bbc08b847114c7041c7b64729879229f402a876d00c60fb453185a700ea1ca429a92f724e6457c7b38bbe8e531db453e80550e521d2c1f680750eda47342d38a7d00aa018c29a92f724e6457c5418f671c512a0e7648d688e53046c03a85a71d761ea48628ebf11c604bc10e85490a6a17d497b82d70d22191433681a39f8a3fbc2cb8a830dde1cac39481a32519298e53e8df08793022c1e483f5229e0fb453e80550eda018c6778b4d250a169c03a85350e964bdc93987a922be33aa1e4c76d14fa1efc79e92850f761ea43de805502360fd41c08a6324da01d41e4526d999a2d4c7648ca68793138c1f687c700c6084c2d3853525ee49cc8af84f50efa0f1c1e4846b26c249b28afc41505de457c36c85532181298e1f6806320fe14f42958a6316a63f142f282ef19ed4a166778b4d198e47347648ca2a4db454c0308c8ea3e70f3c1e686f5028e139253ec09714f93d3608d87190dda0f441ed85af23e61f940ab8f4c94fb1db49368a7d0c2e49e47b38db8a4f31cbc3dd8ebb0f524314471812f0a920b5616a86131b8122e623886ad117149c629e852b1f890bbe20a82eea4db022c30b8caca4cb11fc1f0476d812a49c4936876d24ca2f52938c09724da1db404a92650c162e72936c76d0bfa02545c7476d8eda17f404b876d0c2e36fa933ce350c4634ba3b6c76d012e38143058dbca4cb046c9b6876d171e182c5bf476d8ada046c9b6907f01161db43058cad1b6e1f84397476d957249946c08e2f199e1db439752659ae20fd47648f3d0f7e49943978df2a4cb453c67849af847e26ba321d079042e190a445c20b111548d62d08060a447106403285a7068e4bdc82984330d4a4daa8ffc3471e93414c7a492f694fb185c6db411787da018c7e28b17022e29f259fcc7d23fe2cfa56ac065006205b24f2c41907de169c4f284bf22e62b52887c06505352b5656a8527221d47fe83c8c788b87018c2e150158b4e40528fec58d108607728f7c78d20ae0efa0efc5351efe0a6415481df1de5226e30b889aa35702949b48e32a34b08cc16b519f8872092c7cf517b88360f82334c6670cd20e5a8bbcd850e953cae376871907b6136c2708443025e450479590c4a2eb10548ba884c9f8b22b49398fc4a2bf105489d8ed2a27f11b422384c3072e1b842a4939ea273154c5414ed3882a45cc76983e09e331b0478c512fa15e0082705d0891a5501860308e0aa2332f143058b96a21f1b4c2e2510184020dda86ec2050d7a4492861c3f50e9d42f62778838a17310541fa806d10721d5427388448b3719bc335859a894b04bc10e84a4a02344ec243500187d23f8e2bf838c974706a42f8416d877a076402c853d07220c2c0b6816f0ad616622e6c20b17461732408c81114513ef610885c895ab0fbc25f852715a91dce3b9901c82330fc408c80ab22313e8e21d8539115930362398c0c9f1f3b7416b4f899d763dce3dd872e9edb13d47b6872e9ecb3aec80e4f579d5a1eea7a1c5a70e313d0635484f923de4652251d0b30fed12767d683e9083201941c7838d0a62128c24e938a8a0300b423a879d0a023d0426d4c1398261e2e012802d07021eec009876d8f761db43d486670f153d06097844300f63cac8a04f3f8cde499279ac3f1225d27962d384190eee45cc2a989e49e231bb46c24d87896206047d08d871f093c3e25e91408fc30d8c3dd4795a29e1db602f8025005a0fd41c087bd0f761efc75d87a91e7a3afc862878b2282012c0d08349019606fc3c787950eda1f842a885170f26454c23881349e1710747cd4ed78f761efc3d48f3d26cd0d461a8872b224536160168ebb0f52461c8bb878a997f1bb41294c1387ea453a589c475221d04a6458843d025243747d84ad58422445a2e1c78d087a04a47d890bd0b85292e2f58ec893ef1f0c34649f182123e3a4f3d26d0f9927962d3841900ca0fbc9ce902a8b1313d439790f30f761efc06e80db1d763cf403d8ec300960d240dc91fe85630294010426982160ac2133cedd0e81004e1338269002506a60d485891df9278627385b100aa1b1c296853f12f20fbc7c28f6493bb3f8c1c749d582661014082908a939f16a482949c180ce121485f465d8cba3dca2b8ce4b09d23932146cd850fbe15c41469138937b0ac47e68485069926e630e8e0283230b0c0c88f0c9363163479a41ad835a06cc010498193024c2435949ad89d2111c26149a7870211b47d1499d8dda3e024b7d0031b8125063aa911c924f10241f183af074e2c4c1d24921a46238c40e181c11af91996011866492330de43a141fb83f64d7a489d19f23492376284873e90070a64152837e8cc714dc40146458d22193c80045718c8a15c433148d99152388c9118e8091533a9c71d8e36913717f461f48659b9a274c46c915e907f19ac336873a90770a5c15381e68cf319e431f4649853e)) (q (ReplayFast.packedGroup 6 0x188c5ac4ca7804643ec876887696870fd497a84ef16ee107c3dd86170f521e5c89f8b7a944b284c10f83f5072a28941f48b43194e009c83d81ef0eae1ef452591c70c2e346c67a8d0119fa1b1c9bc4d1b87d241e41de8d051fc633da653cf6f1ad92d0e5a1901f20f61d6479e86170c3e49b468d8b5717c3169c80b4b439ada2d0c011861721f6329c7fd8876944b0fd45128027203e41ec0f787570f7a2f8477a874f19d93bd61fa90790c2e20e427a8cee97c30fd48a78b4c94970fd485e4a2587ea35b465184f5083e1ef43ab8a25194a292c5a19079194e16cc32d4a4b9536196a512d2f51e6a2d0c0009079237e329a509c21f022e284c5f08c3b18160234598802d004a289461b8f35041e30e2512c02d022e0fd41c084f5229e3cd43de87bb0f7e30e43e387a91e7a470c1cc86230a922fdc91f847100c2124c2d086a525ee3102509c11714262fac6b68a4b18ce289463780c9011a110c9498b3a944b045c22392931449292e08b83f509ea107c3df8f3d1d9228960468b3a94270e5408b929f00ca023450983e9144a3e8c5258ff50192223c23a92030a06097c90f80391e5a3bd42294ff5822e185c6384fa38b6201544f24a4b822e3e8c5974a25944a279430b8c1694274a7c0468117122e284c5258ff50c3e2d027fac11707ea3b2479e87bf0c3e453c6364a4b94960514032923f0faa185c7fa8553079e0f6c23f847d00aa47e47698f9f16731b042e24a4b822e0fd46328a4b1671284e08b8a130c3e2d047d1c4472525284e08b861714263e8a95cc5c51e5f3cbc2fa529f822e2f7a949c3f51d923fb48a05071888641c28fcc11707ea2cf45f68c711d9205143a5861f0f5231fc8fc91c29f47045c6348b3d13ee3b2210fc21f1f464a4c6b6929f1ece083c718529f87ea41ec3aa87571d761ef4862812f1ece37dc3ce91c71c054a4e7d1928d822e30a27d1c21f1ede3e8a088c1111e954a1608b8c26a4f3107405051778f4236f27fdc1eb0f413f2636982109c1709dc6384917822e302210fc21f1bde087c8bb8fa3005e0fd483c8917152e2b347168d7b223a1d5475d87a91d86431410e812f1ece184c7148fc91b81245e83c8117122e185c6cf8f67004e42e4746421fa2ee0fd410f8ffb1ada009c7b38e3109ea1cbc41c87bd03fa1d5c71b8a2907d6382a7fdc21f22ee3e8c7b390791ff635fc719872f004e1ef43ab8a290c4634b27fdcfb524f13f2620a86ed0ff20b5c7fd85491f92139293cc3f51afa16cc91ac6231a11486e084929e843f45dc10f868b1ad946ae2d387f0843f3d9c8bb821f1f453d8e7b19008843f41e430b85d1043e1a2e978907a843f0fd41c08da509ea1cbc3de87bb0c461f1c687900900c21a2c10f4fdd9fba1fc28bbcfa3022e45dc61d8c3720f230f47b39279187145de7d181170c2e30a486cc11720f230aa252c02f1d761ea476184a521893fee1e7847d1f3e47127ebc3f5107242e48cb84bd177d3eee3de87bf0eae3cf443b824d108d284e2d38a130f413ed6978911c9f47107408b8f7380ee028235bc117165d127620c849d0b4a0efa25ac6b709693d5e7eb8ec89e9b1bd42f94d1b96a614d45a84ab78dd63e7a3efcb9d0a6a2e6a2d2cfad0a5614f49be83928aa32b3c8984121812232e2067c121019d145e30786031c79087e75d87a91d7e238c10f85170aa21f7c2d248b19eae1a323b9c02f0ee5045e08b8689156e00b4458809701163d3468d8cc91e6b0fd47dd4d1b9a363d347b3860f1e693d3610781169e6b22c44ff8117012e346c5688e311f623e8c29486131f0a37042878f349a3722c468d8117012e022c6968ccd041e4bfc7194ab7812a025c5bf88b18c2e045c68d805511622adc09481631e0d22c608b8d1b116210f411e861f042622d47034d1b9a36045c20e8395012a3e6a788c29b1791361630e8b8a9a37415c08b43c98c3e2e4208bc0970792045c0458cac822f187408b4a8387da2a0a08bc3c9022e022c65c4c138c1e37c21e4c09707912d9676d8da0950741fc1068543209a0d1c3fb80571ff51df668d90891bd90f261e4877d115318746db477d95060f2604a83c88e530fb403183931f8a10cc2d6849508d60f8227cd1ab1a590f2604b84f90c1e0f2427c87290c06187471e88a9232a1a3430c877c91530fd41c087bd0f763aec3d48ebf11c608742a48f671c66188c59192351a591ca604b84f907921ca430e860f1afd1ca601784f90c060f2439488a90c1e1a3430c8b9d1c66370476d874b1e2238f2454c7bf1e7a42045bf47298c3a13e604a80970792045c5b28d6d1b7622a41e481171ece304c8ca84e709f2185c3948ea898270fd41c087bd0f763aec3d48ebf11c608742a48df70c462c8c91a8d1c96cb017c5b28b9b1c6e17f46094b6591523d9c5b2919509f2185c7548bd11d3a1bb48bb8ec896cb174402f878b17150f2608b8b65012a4b1c1e44ceb9a2642246dc43c9812e0f2265fd37b0fed0f2630e86030b6201541f98063083a0e541e48a811b021fdc9bd8f671af90f2630e83f300c6180c2d88055083a0e545bf8a991b7e1fdc012937b1dae0f225b2c1170236025404b907f1ada36ec30f8b651c024dd45c54b658ba2017c5c58e030f163d0c3468df69507045c6f74a7da43643623bece331b82139c7a6476d8c3a2dfa394cf4d1d39179e20a8cbe8793) (ReplayFast.packedGroup 6 0x290608b83f51482290c3ca8c6a908b105442247e194d624c4090820f022e0fd43f08a6894d7077c0908091253d29a68a78c248f171e2c6344a178a1e2cfa509cebb0f523c3c86249fd8bfa181c63f49318fd6048408b92f5184d219e07188668fd704845e686b6897b04246b44121824235b402e81df047a0fd41c089ff097a00bc3f580230caa07ac49889fd1426453c3dd87bf1d761ea40098f3d2386199c8a24a139512367c29a93971fd527f632a8f6707ea35ac3118d69229e16cc3dd87bf14d629a492e49319ece083c6b547eb9ece35b40ef87eb126227f404d8b7716f614d431185f516b210cc08284711ed927f60ef8f670fd624c404d83f51a362dda498c09b16f11fae6b68f67041e3dbc5bc46218c46343a25ec1df024206860488c988243068425e81df024237bc04d86211715048609081de897b068425e81df12623b243f586218c421cba3f5c1fd01362e3429a87ea9263077c4fe81eb03f224c429a87a11b8e37cc94e86071be927f60138bcd0caa01b43aa8ebb218a1ea43ab8b1f1fae2f12310c05d0fc21e2a25ec1a103be12f40488027196a158e97a90fb196e28a43118c848a674bd487d8cf714524aba25ec027097a023c29986210ac614d486187eb87d608f44ff92a714064a8225ec4bd0fd641e45a244bd8c4212f23f5c09b16a518861fa834b223912f604d8b4c834327f425e81a103be188497a8df71dde4ab2310c09b1715068625e85b1004e077c11e83f500da20e43aa87571d761ea45098b1f11c63afc86281a1069213ec31087eb0efe089a509c02707ea20e425e89fd03be08f44ff84ef09f602445308cf51a0224564f08a12897b27f448a81df0caa245401383f500da20e43aa8ebb0f520484862919706c612f404d8bd321722f224fec1df047a27fc013841d072a27f450b92c320f214d458b865503d607e47f58a9d183e3dfc8714b17a0f24b0c1fa92a700da20e43aa84e71d761ea41b18b3f218a465c25e8b17217213ec5e74b1789f62f6250bc9fd03be285c11e89ff03fa07e46e683e9024a3d9c21e8fb1041e14e42948b171f0a25c425b81631aa21afa50bc1df047a27fc01383f500da20e45e686550eaa139c1b18ebb0f523afc8629197043a12f45a190b91796285c3098bcf0d870df436183e9087a047c6c34bcd8136077a59fc535047a27fc1be92a9202e49447bf49fd83be2cfc048823d13fe009c96189fd0caa2d5e0fc8cae93fb14d483c83f513fa4a9c41c8a4b09f62d3c5098b56967f077c0488b3e9687083c5e64b3f83be492c32a81fd19752c2e589879d023e35440a08452951f1b8486d47df9da23f242e2421f811a33fa0efc117167e307459f821f03be38e46c080270fbe38bc5478b9f21f64bd45149266951f38bc6c0802707ea41e471e888983fa1d3a3efcb3f043e077c6c08e391ede2e7c32a92f503fa07e471a8ca71dde36c20efcb3f03be22243ef8b6f1af6008c87d8a248fbf22240ef8b3f004e1f7c5cd8e2b21f600245148e310c4634aa3efc5fd004e1f7c29a8a8f161619540f581f91b6246bc3038dc096170fd400484f51732107c31187bd16162d72547c117172e417c32a4889967e358459f81df0bfa009c1fa87df20f238ac00484f5083e38c43de87570c4628a469547df822e0fd471684f5120e20e20efcb3f0fbe077c1078d7c83bf2cfc5a185fd0fbe329c0ef8e3117363bbc547865483bf14d454b86071b824aa40ef90168fbf2d0c59f87df25ea2dba3efcb43167e009c52581eb03fa07e46d88bf311124bd43ef4bf3a5ea2e725a1cb3f1ede36ea59fc60b167e2d0c0f78027043e0fd45f98ef51d2a292c41c8e9f09ce11d44b84ef583de3b2601390c297e7407c5f98f6f0c2e415c5ea4bf383de407c01383f50c2e20e427a8bc520f23a625a1c21f0c1635c259fcb3f043e182c08b8c790c2e415c63e4b3f922e087c08b8c25022e0fd427a841f0f761efc75d8f3d1d92185c59f8ec117e62d0c59d4bf3a3922fca004c5d300112fce594907917d92d0e0468bea951b47245ef400987ea13d420f87bb0702002479a4a13a6ba2a321d4c62317e5087e50983a9043e10640328a971686009c77a8f191ede2b4c7b18e370b4e0a6c8298e3108f211dc52590b303d607e49478db09ec7009c0fe8a4b13d2480c7184f1980ca2a5c08b8f19194e279414d8b9b25ea38c2653c117194e2e7278cc02703fa195452586131732480c6e04ef5968602346dd802707ea3bd45cb84f5107207ac0fe87a117393bd632a81eb03fa45da5a1ca97022e35b45408b431af63e8c7888b6f077a3bd2788c117194f241c32a4b4387ea13d420f87bd0eae4784512d2f5153648d46be421f8752284c10f83f5072a326c6658027144a19545258839168e332427d84f5077a37048008cc6944b07ac0fe87a119990ea65098a251686329c046907b0eae1ef40f7901f004e019408b83f51496471c30b83a91e3227947884f19a4762f2a77ac3e9083201941c6838f087614a49be4ca7968641ec3ab87bd03de407c013808d07ea292c8e3861710720ea427a8bc3178228545df8bc70b4e0fac25f92f7247e0bfc23e8f189687045c6b68b431f463dbc30b8ca716f52d0e046841907ea2d0c77a85a707d61e8497b81eb0d4a19545bb8b7909ea422420f8f6316b13bd61fa8ca716ee2de45bd8d1b8b66))) (q (q (ReplayFast.packedGroup 6 0x1214813454d88e247ea047c117185a15340474751883a1ade1ca92ce811f17f404742df821e0b7c07d45ef886a0d1a2b7c3eb219e0d1a2a6c54d0ade17ba333c09b0d6d15be00485370b6201541f583470ade074c32dc8e91de6442a2f7c1170aeb180c614456f822e182c60e43678b564992145c5a922a905de0cd883b06cd04861f58cbe822310ac22740098222002448b41118012048408b83f50222183c95f90810e963aec3d49141088605dc862812f051615d42b78c7d18e23e5c634456f8516048408890810e963aec0bb8ebf043a0fd43d491c30a92002408b856f0b4e17c420a8c268aeb048408885ef210115be004812102224afc2a6c11718590a2e090811121021d2c0bb83f51e7a1efc509841e82ef044409083f521021d2c3d491410886470c2a48f3d0f7e183c0168009022e05dc2f2914f0c320a2c2a687771c1631a45898c7e8a9b2fa45f38b1317e10a2e090811121023cf43df8619008a0e5420e856d07ea453c3a587a90bca05dc8a084432386152430781c1005a002408b81e301420a2c70580c918d10a2e20e856d077e215c14585a7083a028420c85ed0c3a2672145cc75053631b20bbc121022242041fa874b0f5245042218f3d0f7e4afc004811717de17948a78c73019231aa088c3f502ee044427a841f0f7615342d3828b1ece481420a856e85170a2c2ba45f7811a2f7a2a6c12102220fd427a841f0f761ea400481170a9a048400481170bee180c5f745f7811a15d2088c1110aeb002435b411182ee0a2c0048117022230922b7c009250914061f786c7202a143c280411181360fbc2d880550012048408b86030c3a18645168c3f1b823d0c80a8c390a7e14b497f8f8502222fda2a6d1f11859140629f852d070e46f2145c08d00124a7a0bbc28b02ed0ca620a84e507b617da15fc509108906863ce8b13025e110c85890c482ef0024047c11718550026090808f0012008c1fa8ed7229d00260bb808f02420e5420e856d008a0efc00483f5057e4bd40d085a71ad610547a192050f76471c3c68da2857f0e5420e81210ada023c02283bf0012068497a82bf0652183c6cf432982ee023c004812107ea140430786191b590afe3c68d9c83430e5420e81210ada023c02283bf0c0600243c68da082ef002404781211d9e05dc08280230c3a43ec15f8135144905de090861d0c0600240bb82bf0652068464d910f1af50ca60478f110012068215fc08f0242002430e92f5034235f20bbcd81012232a207fc0a51d761ea49028ebf218a238c1ea821d025e152408a8f8f01fd04d6048865a811f04d404782bf02ee169c00483f51ad610547a19205250e35ca0bbc00902ee048215fc0091ade0a2e307812082ef180c6b841359ece023a076c3f50ec61eac3de92bc81970fac765408f801232640468b6c801304841fa800921023cf43df914f024200240e083f521021d2c3d491c30aea15343338f3d0f7e107c8a08619005a0174013838100263aec3a88ecf20d607e430e92f50892117c047898d1d7e0d2475887810f0a1dfc3c7876f0f3e04d414580ed02ee0afa047c3950012048430783f520d60704840874b0c323cf43df841f083a01142b683bf0f5245048e18549011e4bd422180cb06521ddc3f08cb48653183c1fa86032102186479e87bf083e4bd402a8a651be5032e0908c13197603246fc408f8ada078c4ef856f0ca225ac22f88c48013048430e8027011e032c19483f50242009c047860f00aa13d4861841f03d61ef43ab8a290f2a024400483eb1da214b45ab8a4d190a2d1486e91091091002601383f509ea107c3de8757145232f464280092515151e6e4862319110ca60908027011e187419480cb8c061cbc7b387bd0f761d5c75d87a914523afc86288e3232e032c1a4854d06d7089c2a381348653048430e8b7f011a32b2047c08f0652026c5c34329811e22a4090408f94820484524808f0652169c44a8f67122a07e41b58dc8922b3d9c01383f5107242e430c85db1bf90ca604785a7112a009c19481f9012232ba194c3f51072186419485db87d6278480a408f8c1e01542b686030c32023c7b385db03d607e448a8a6d1dde3a9248ac3eb0d8e143c7e3897921fa172a2edcf670c1e015401383f5107238246fd8abd1229023e30c86030c1e01540138a4b03d607e40478a6b024a176a525c3f51072292c532c09114ca341c48a8cf8811f2e940478cd494d729ac047860317b129ae3018d06949329040908a4907d6183c02a861d0ada18646e086c7202a143c29f852d12f23e142578a69886a42cc37487390e7e0dec3424a4982421874523c6031b7d290652081210c1e026c5c647958f2a2e32520c1210c3a183c6de4931812232d23f0c1eb03f21f823f5c53f0a5a3f823f0c5a7145622546e84795811e32ea3c5c30d1b91136e2758838838b1e6425b41218242071494640f381e643120e2c1c50242245a0efc09117bd071649887eb0242077c53587e1038a083c29a83eb14823d0c20a85a70f42410c97b82050de63fbc1c941c58fc229ac02f89310fd6048408b83f5041e071426d91c70c261e2a26dc11707ea291c524879518d9071609083950fd629ac3f081df047a24c41078025005a27fc1be850924a229043768719108a1d041ed874b0cfa1f9426d8049009605040688f2d01b206dc11481c504c1) (ReplayFast.packedGroup 6 0x215fc0a5047a27fc10082830e6648bc2989136800300240c283f500021d5c3de841f057e183c2fe861717362e7c5038b4713fe14f4295841900ca13d45cb8fad26fd0afe004818500aa12941f482bf094a406c00444a58012061402a85771786166c2528a1522320d1c1f5852b0cc644222bbc3f50696000215fcb5314362e74032860b0c3a2f5415f8bd0851f2e040848b86822f04145ad40018002061430b8b7e80030614047828f0e2e00046e6810902062f0c0aa8b5a800300240478185051e1c5c08b857700da000480d876116c6188c79a8bbe8ec30614047810502122d6c3118f351b911c5e03785778efe2dfa15dd0270e660f6c2989154851f01540c28009171a280c2e64243849a090c7c687611d7d01f60478023005a0174004817507ea0e043aa87590eae3aec3d480131e7a3afc33491c3108e091c2bb807c847f023c43b8023005a0174004817507ea0e043dd87bf1d761ea40098f3d1d7e43143348847009208fc0cf80c70692451415d828f0c061c5a3ecc077022e0614050479f830a2e323bfc1f31701199e2f588e68c874bf4047459b972e187c5e344a5972e18745e04185813612941de80090a7a07640c285b1022e134607284d0894b12946dd860f0309134602c87d921ce1342254c283023a02f2252c6170309087e1ed84a4830b026c004816d0952061410f86430c0638da0b6c185043e174402a8009011e0e5433383bd03b214f42cd91c507220f4c1e78ad502da1f6484881eb05060a0405c80bb22c242dc699806f0eae2c7c3058ccc8ccf061410f86031bfd061604d80092036023c00481850c8636dc333877c830b00241a38441087210cc1f590790a86087c02a83f50c06182c7158ad320d213d40c285c48efb04246d846438c16087e04d8055043e36f402a821f0efa002408b92390a7a07647ac86428efb00243be853d077a076414180e509a11df602a821f24711cce12591091e3d087e004901b043e1df4004834708660fac2a1808f0efe1ccc7178db115b61cbc27a81090f7a1d5c3e38439088201bc24d906903d6434a399d079043e1df43bf808f0e661e166e781091be51cce04785a500de18743ab87331d291dfe0048abd0b991df6004901b0efe0fac047877d1b621e1408481031a523d9c8448e288f0b1df46db85a70012023c9d381eb25e201ba3bec77f00120fac83c83470a8610e422087850efa1eec30e861f0e5e3a5c7a18f671d151df604780091d761ea486288e3025e1524145879f1b8e040c7b3877c8f3f04040848105153a345482c863e8f0b41e4004877f0b4e0fac2a185c50f0a1ad430e861f1c051e162d3800907d60d1c2a1808f0b8a196436c8f43274e07ac037861d0eae03b46fb421f8012406c10f87851b7d17361a38441087241a41f585430b991e16004834708660fac2a1808f07ea1dfc6d8808d198e1e1408484f5030b1a940c2421fa0f21e7c30e821e918b092c884479fa0f21dfc046879f118a187467648c5811e042430e8cd28f3f0024047808d0b4e0d1c2199079274e07ac037861d0ebe4c1467647858b4e17120c3c347088200c420c80650b4e0fac2a1913b0db244243fe816f245e4e9c0c380b303311dfe00486678a86413402b888a8bef039458545ef911636c22d2c1f31b9d09e630e8278893b039484342bf8832169213dc43d1f0a43ac89941df887a4e649cd41b589024c420d0c47117ed023e2f7827b034217dc2f781b5011e045c1fa81df083e127430984e7057e1cbc63642bf882a3caa0efc1a10bee06d404781170f76309c15f8613185d068608b81df034117de97a85ef8cce068224ec1170e5e319216ac41d259d06d608b8c2b0342023c8108008834306840da827b872a107402292cf0011068616a81b5011e002408b827b1ece12745988c39095206844f4449d8c2e09ee0da808f072a002408b841d00aa1274254879f036a023c0048117209a09ec5168c3b0a0209e213dc009209a023c08b861d1476140413d449d9f5a27ec59e87850b4e17bc295863f0d764bda16ac1b5001210741ca82d5022e2f7c08b849d20b627e224ec08f036a0e540048117083a17dc03283e913f6127216ac045259d06d608b877f036a23146128f67022e023c1fa872f0f763aec3d490c5238604bc2a4861705aa30e2462c1b5022e30943978f670f76023c08b8c27082a30ac2d3920486531bcc82141b58efe0ca40da81170c2e30720dac08f001214ac08b8055036a28e45f388c518d106d602a802d001214f4047852b022e0fd41c084f5229e3cd43de87bb0f8e1ea48e191410a92110c4748bed147e31c420c923f028a188c63f8c0308e201842d08915036a0e3c1c883cf22121bcc27241b5836a14ac88d82311ea229f41c182ff22112456080811d092e1aa46e648e98a560d1c9118a2317d2105488486f3273d23162d3834700ca10647a4477f80120ca429e808f022e1dfc4628c3716621cbc8e287bb079a0f4490248c58c2e0ca408b90d9165d0ca61948117183a0e54004841d008a0efc8268617022e1e7e63b861d18790ca608b877f184a045c04783290c2e1e563078c3a8653045c00480550f2a28b461e872f1ece150c1a387bb18723aec3d48ebf218a465c471821d025e110c2a4832905161bcc88447958c3a4a323c2c3bf209a2cf23bfc11715191dde27592628edf)) (q (ReplayFast.packedGroup 6 0x43a385a70002025c59a8c11210203fc3a541a5872a1f6496583eb0fee00c44ff83090802000456581a5172a08fc6bc8063004a26349bd812f1c4204cc69390b51f991f6604d809503491e7e0e092488f0b35144ea8e788ccf026c3334747812e3172339c3eb1da10c2600083090ccf00c4247c0011b690c260488cb2806300046f080011bca00c433383eb047a00041ca80751b8a025408d83bf03c608fc3fb84e311e617044b28309091e059c4ae40318062199c04785a70002359c83d87550f52384493e8de28ccf0e5454180310002023c3338dc503e6042403787550f5238446f18f430cdf186c6f5466780024bcc3374577882a378a0dec0011bc100c611e8001072a15dc03481bd19ce061c6b6907b0eb21d6c79e87cb00622edc11f8f8c80630fac25f846b1ce2169c01883930b92171421982110d4a1b2424984f71d0906f600081bd196519061f585a70a860d1c0f493a70b8a10cc6e281eb0d4a0424037875b0f963f943208498837b15dc1ca8187011a199a018d05b00620fac25f80650a5a19cc3a381bc830f169c20c917307d641342a181e9077e171482d81868eff3de48e046678002199c8118b848ce70fac2d38419097e416c8b982530d36432485a84868c83339423886408cdf2aa42e6466783de359a2c1c4870a4206f62178020834b169c2bb808f081a0f9c33781a5166230dc61d9043240a1d2c8408c0b03d2150c1a385c50cb23b7434886d91e8630e4236906109d22a2c5fb812f04d106963378577011e069459d83e7081a169c0179043240a1b843a591c11ada07a42a183470b8a196434886d91e8631bc3338e10834b023c2d3840d07ce410c902874b037a171434885831e861c9c82186e100ee199c47185490be206941d1466788021ebc3e98c25184e11b44d645838b06186c5a090811835160e0f48fef068d06f6047840d0b4e48143f1904300ee0e542a181e3037a199c7a185830a221f722c1c53f0a4a169c20683e7070e108c3b086730d0a160c14a85490b651d86472885b089e10ac1f04667881a169c004866726de1d82333c3e7081a169c3ee88570ccd1d862d3840d22e60f9c1c3842310b626042d3937b13d60f820d2c1a50b6506f60f281bd16591d4605380a5090d1c5e85183e08cdf0274047466789962602331c0670561195637090428b674a0c2f845778b6615dc04c8643800232ca320d089191916ce2bb8bde8b37019c85a83e0861325644b2830911e515de0458093011d02c60b780650cbe48bc0cc80ad016202cc53e45638332147c1d1453391ea15ec47c451787e622b492b865922761b6211fc23f1709052684486b3029226d400b80f6857706b42f8423fa462388c0e08d7883cb48c4415418585220a740f39280811f0004611400985423bf44214001830a002420e8395259e000203ec60f12bd000611f808f000201f40f280090576491432a84a583fe371a15dc07d03ca090e3078dee847f0614004841d072a4b3c047800100fa079411f8ef110ed01f60f2808f00020614004841d072a015415d807d10ee07ac12192cf1be2150c1a383eb08721104866866f0b362b3215dc2bb03ca0614004841d072a4b3c6f842bb80aa0794000808f0012150c1a383eb203610e422092f50caa07ac88b90cd14b23f2c584428f8a2e38da11fc08f25ce00020f4c5a704164e9a0f2c00107ea08fc1478001011e122400481e50c8607a415d92450bfa1e1215dc617242507a6047800103ca185c3218109020a27fc1ca8185001210742bb828f03ca000404786170c8638ec08289ff072a0024100860f0bfa07a467f8b210576355a0f2c185011e002420e839503ca042425285630a6649143208dcc8a67158c25280090a7a023c0f28109020a040402a8001004606146d885b30a6634b45f9813909f116ce10585cd222e293c8138a6e8ac7023c00083f5005a16ca252c08f03ca0424082810100aa0a3c1ca800107ea008c0c28009083a4b2c6e68ea70a6612941008666851f00041fa823f051e00040478643020a042401186630122158a2bbccaf153a15dc68a46638c2e27fc0048db10c1e36ec2958d1315321cca147c00107ea0a3c11fc07d047e453a147c001011e008c004828f20420244299428f80aa00041fa808f005a0024331852b03ca0414084828f1b9a16cc56b87331a590a3e000828f011d198e02a839500020fd40478023005a0614004841d259607940828533094a16ce7dd914e894b4b2c56b85771a590a3e3d081eb0ca907963218001830a002420e8395259e0002076d109208d0006047818503ca00043de875701da198c0048b8f0c060a3a000c1e501da00040c285fd0949079600081e5030a1cbc5c341e5800201dc047866303ca0614004841d072a1eec3d488e30a922e342cdd04d0a860d1c1f58203077e10e422081d3220512963978bc481db00242cd87170012198c0c2808f0c1e03b4147c28f248a2e2a076c3f5094a107c2738001030a1d543ab884501da1cbc5df44a58e2e0024331800100ee023c0f2818507ea10741ca87bd0f761d5c75d8ebf218a08740978b87051e491425285b316b51c5e004866320421e7a331c41d0fb20002252c11504963c7c1e78429188e12922cdc1850ea10afe03382be851f49ec147806e8aef409c3b783cf213210a4252cfc30fed00060c28b450122) (q (ReplayFast.packedGroup 6 0xcd248bc917264d078604681e0942b002c8454521803a1482509c1f910711d3e5f08e6a836b019c0da8e568b070fac84444879aca1d3c61041e1812a0782215c583090e10ac4fa49b9937237024efc6510d0926d60e58c9d03e6326a429c1cb1aee07cc6c146338c3a35da104c1051a2d07861f59079041226d41d9803708220d143198f4f0f0e4e2421a92e50136267477790a50422277c1198a7f05222a5c0f0885293bf1aec1089124936b0824018809b1ba641e44da8ac50c3a2ba24dac5b100aa03f24d6cdc10c3a39aa280cbe10a02143c363853f14d24e823a7c1f91b85082683c809b0e9e0ecc3c3820901ca0a440f092e2933b3bb44afd2e303c20a5c228420987d61ecc1a283b3006e3d3c296841127121974213878720f2039497181e1052e0b0c228820921921bcc90583228e9f1d3c4acc0311ba51d3e0188dd50062026c3a78d6518420fac8449079004e25644af83fb0c3a336a4afc34b20f525666618d2510232044397474f813624540188d650062238c013874f0062245a48fc1051a49245e0f78db2922b00c461048f99842348c6e188f91ac922c608288b091f3009c47ac1f90e9d23ce08388b091d31a9499b48e387ee0fec66c47d9842219ca3c2c283023a037c8b347738f7a1f1c3bb46d78b4e105436b83e08dcf3c147e946458212041464446438d924e521b0c1070dcd03f61078640811f11c40829156806300c404b808f204200c2047c08f0062169c44a80fd040a1e82047c08f0c8a190c07e836100023714018809119c63284084918f0eaa1ea41f59079211249545a546458c860d8407e80011b8a00c411e89ff0b4e41e429a92f7204a1dcc080810915f22ecc05285f5210a0f54242904322121994322855325911dce03785a70fb1190e0aa83618002190c5fd8d0d06c203f46a088e30eaa1ea401880010b4e0244646927d20f22d842f28d4286c3083c1b0464380621dcc07e85a70122190c0188091000232cc20a80fd0062169c7f5853525ee17d42208f431dee410a321c001184600046e290250c86040c00080691cde365479288e30eb61f2c29a92f71c1e17d23b9c00106c2308c2d383ef223e019420a80011b8a040c8128cb3240a1d5403880271acd0d860008031072a415c04887731a1a350c6a28c8d249e1d2c840836116b51dce11e89ff00020e543b98a550c823e6a3b9c0010ee600046e28103204a01a46f14773834a316a034c7731d5a000c805403180d200c48e692e901f906f60838bfa80d300041ca806901fa1e1401888e9037a23cc71041bd80021e144748b95005a00c403481bd0b4e0ff423685e509d2111c4c387af0f6204bc04587d30ece3314261901d0dc2349c82183d5220d23a603480310f0a03f41ca88e911e70fcc2d38063082a0f8423e917305de01d404589eb1e3a495c939915e91d300c43c2808b11d200bc0008d670002378c5c287eb0e8d23a600088e91941068e7f781a2806300c4047478580d21e12044c71f123d01a60008db50002359c044803100d2023c2d383ef00c6447c04588e980022d2c67288e7805a3d5a3f5c7b10ea64702044c069006200040478089196501a60008db507de00c4000806921121fac6f180010d12304459a8025037617947f6916c8fd7000404a8c2280d3169c1f78031011e018c88f80011bc6069403447478bca2e12034c0011a3100c603487eb00621e1400083950e8e295452986408e8f00c43c2815500d200c43c2874700020e541b081a5805e06921b0c11f04e229dc3204069891e00c43c2806900020e547778dc503e60d8480d821090af14945f04361a14a169c1f78eef1b8a447c2818a2b1bd60d84434815702ba0dfc7cb8d4f052e3cb23f5c08d00611f261088a2a8c83039408f8d51087a3ec422787ea81ff3af444b40318c8203f41f7800100622e541ca85a71f3a35e40f1823f01fe1d2c3d483bf0bca215c3e44641a0ae19023e4d11f1c4119062d392f70d4a1e840f5800100622e54011802d037a01b43aa87590eb61ea479e87cb0bca012471086231a4e15de0828d4c806300c40de839523dd00c62bb806902ea41ec3aa87590eb63cf43e592f90f52122401880010b4e19045a592051c2210545da46418a6a0fac1c984330b4e4bdc35287a1097e11ac24984f704221b245de45778002239c5c28001091200c432085350b4e0fac97b83930866196421c8d67091200c42d392f7000214ac0f48aa9154a371431f81090d221f242bb90428c83190465048e7891200c400088e71acd131e263839291cf169c20c917300ca14ac55291fe908b082c254801f04c51e7e09c82688f0b41e407e46678f2e0c22263d13b22110c2620c812f010a2a3c26341a5a49a407207ec0011bc200c60188001072a0c2401789ff034a199c96580fd0fc621140138785004e00bc000879f13aa34623cfcbb50f3e350a422cb751a1a365401189d481ff00047119081172903f61ca92cb07d61fdc4ff80011bca042c2d3800101fe1d543a58845014a0fac5ba8a87004621dc7db90b500d607ac06c80fd0212449405e831d1b89238e0138a291a311f6607f87548e8f00046f141a5806227fc1848001072a1f6496581a50e8e1f8c6f284010002025c5fd8b3518224c7c62d4845a1022e123f1c3eb0fee14b42d3841522e6094c3799109077e4e823a3c3952596) (ReplayFast.packedGroup 6 0x9841ba8e428613031c4988309018e22a21b8c61d1c510d2e0ca8cec8613032c06389311bda10446db8def0aae187c9cf86ed1be90b6e11684bf1e72135c86d42cf859e0dc2063c0c70992032c20881e106120b6c27583fb0b4e45cc01385b100aa1a3441c87bd03d61d5c5148b5b07d60d2a16dcb8909ea009c8ca87bd0eae28a416d4309818e0c240f08b448697166c2e442db8c462d6a063c30903c2028416d84c90612009c06584110b6201542d39173018e0fdc27589f70d1a20e401587bd03d61d5c51483eb1da2166c64240c785b607042b684c9004e032c20881e10b4e17441a583fb0056427c4c6916d207618640808109025e1d2c06381eb1d76139c504821d0be215847c8836b82d24524130434b85b6132418480cb09ea10442d39173004e16c402a83eb06964e94514806d0a8e07ac86e8ed1216614b42cd8c8f221242721a5c3eb0b4e45cc0e085b100aa1d643ad87571e7a1f2c3de8edb0c32107c00683c1069607ac0fc91251da21a942cd9009191e325c3218c888697009c2d386b10a4a3b442e282050d4a40248da81090a8d0b6e065819505b613ac1fb84c906120d2c1b5802b207e36ea1b5c0270f16332a1a5c4eb07ee009c4c488390f761efc0f58ebb1e7a32e4504916d043a06dc130837525590b6e18481e105b60282063c3fb004e1e2c06342db89ea032c18484c9032a10442d39173047a009c2d880550ba2031c67a83eb2112324454d810508e21d7c3f391b508661a942fa93370a5a4dec680931706960b6a063c02707f600ac87991950f7a1eec3df87571d763cf4514807b1d8645b4063834903720daa1a5c5b100aa1e8467a43098992032c0f083c906961a2c184876c8d1711b427587d903c2009c04884eb07ee1e2c5cd434b879211b427583f701963dc42648027082216c402a85a70fb21a2c30e834b1072107c0f581cb0f7a1efc3ab8f3d145201ac96e810101b2344c813879f014a0fac2cd80bd063a3c4a3ecc3f7007a10442ab939f075a1b8422187c39e52107a345c0cb09920f2418484eb07ee009c41c81ef1b750f2606581e10d161f0c04887d908222e2c2ab939f0dda0f245bf47d9911a2f223e1c4f501961324345809103c21f0c44681e31b7606ec0f7861f1c061424321821112991f0e065868b111a37da3bbc3eb0b891a2e0f0868b01221db2345c4f50d151da608284710ed11a2e26480cb1ee201942d8805501220fac30e8db919d64dec54d81050ebe28b43f3430fa30e3aec18744c9984a132423684eb07ee1f0c065868b007a104434687bb0f2e30a42ab87768993032c34587c310223dc401e8065082216c402a85a7032a414c637847f2192053442e8145045e3d442fa87d9221204742ae88b70c9213248ef90a69023019420885a7045a23fc2f98f3918de135c82947c38d16024430e8c1c8f8310443bbd39f20e20eb2184c46d09d60fdc1168f3906121f4c3e089888d170484065868b0eee065420885a722e616c402a8beb18de00ac39787bb1d76461c10e85f10be615743d0c6f32212427485985f48eef2f7c2f5c1c1004a0fec2f5916c8d1711b427583f7019606541f58121004a10442d391730b62015434687bd0f761f1c75d87970d162fac01590f323223b0c600821d0b3617cc2e286e10d4a130c22d87768d171a343df8f3d004a07048b68bde8ccf15742f8412183c22cba065c0cb00623752065c0cb122a02443d0812109ea078434580270832019401887c30cce41ec3ad87cb03de06ec01385a7107240ec1e0800d0d62149479792f68ccf169c70b83eb0cce422448f47c38b62015401885a715d2386472f83eb20f64dec844875b1a761f2c806900882431e840f080cb0122019430e856d0b6201540188ac50242385a3d0c9150196024401884eb07ee245a3c5c1ef10711a2e018878b17250dc610283708ccf414c97b846b26650d2e23684eb07ee08b44fb80290d1a3ad433387ba8197078401880cb069641ec3ac8f3d0d162ea48b78cd68d1700c483d875b0f96169c3d0868b19b20fac7658c8b0c3a336c97b86a525a11e869c8907a8f1741ec3ab87bd004e169c1f5868d17563b2c30e878a86972f8c6268b3304130fec8a787c322dd032e0188dd503c200c4610820901960d2a3c5c5a716be1e845d6434b8f160d2c66184911a490d2e01385a70696336c64587a1a5ee041423886a524650d2e24885a7069634ea3c5c5a717262eb41a5cfeb040a23e2104c0cb0696009c3c5856d006216c402a82090fc63362104c1c10412427a3c5c03116be20445a4434b87ee00c401385a706962ea466b8e151a7200ac09983eb2116294c0818e591c7e08147f5434b8062009c1a584eb07ee1a3441c87bd03d61d5c51487a11a750d2e013868d0f7a1efc3ab8f3d14522d6c64581b5838245b2065c0310b4e29240da80cb1c2d06d601881b50f16009c1f58a4f211201b4471834a8f170fac2d39089175633640e0909f0c3204243c58e64949300c401383f714922e4c6618e15005613ac4fb8e1921d21e82524c0311492009c2d38ba919ae0fac5298a4f2725294e01581c1207618640fc8e5d061a38fa524c031149213ac1fb80271072293e0f587a11bb1292e01589f6949300c434687bf1e7a2e0c6588a4180563b6a51cc13309d643e2516c4330be927de4fb8eda944b041468c46cf8d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e47b880c715fa08a2065c0cb04590d2e4ba870912ed0b6e7568de282430fac26385c4819704840f080a10242031c1a582db01950d2e0f78db485b70b6c0638de085b70b6c0f08121018e08fc1a58db507d619bc013806d0eb23cf42d386c90b8a1494358800d23810d2e013806d0696031c6e281090eb61f2c1f584bf08d6019420885a7042244942e490650d4a149424b8465008d0d2e0638db4861f00f481b42db818e3792090c121045b031c611419f87d6067a090c0c703c22e1406380270822169c8b9823d13fe0b6c0f581f91b8a048411683eb1da243749bd90c92166006c00a844b1e9e0e1c218422d8b4e45cc11e89ff07d63b442cd8d191bc232cc6f1802b13a90486208822d1e72436c090835d1df60c361f5912485b7031c6f2809105b50bd63ac8f3d22d90b6e013806d0eb23cf40e0916d1965067e2cd8b391e2d04861f582da819707845c280c7818e415c01880cb024207845b980c71ada18cc6b68c0f2696121c43b87570f7a024464f91950c32176c6c84121819630240ca80cb03c22db406580c703c204840cf80a0845342cc1f785a70fbd048620883ef0b6201542d39173024207ac51591251da21b3435d81b50a5a42cc1148f85086a006c1328431073e210c90041218822169c8b985b100aa02446b688770eae1ef40da8121232a18642ed89891b5104866b685b100aa18642808caa81970784065803102422e0a115c06525a508a620883ef0b4e41f4815853f1f0906d69a585a7045104860658121032a078417a80a105ea009c06380cb0b6201540f0934b04564a9c9c981b4845710442d3917304530a6c23a830d0696006c41b853f0a5a08ac35d86a2836b4d2c5a78bc9254e0fec41c86190bb62f3a065c0cb122a032c06385b100aa07840da89e50142155c20885b100aa4e7c2d38843099200541d68443003a1b84825821d059208a461383f706e200ac187437187ee2f6c23984ef0f8506d617a81b5018e032c20885a722e60fdc16480250b62015461481c10a0218645f89093180d0bd60638f710b6201541f784bf08f211dc99041b5836a032c06385b100aa30a40e08bdf07f600ac012916d0e963aec761821d0696309a0dac0cb018e019414d8c268197031c82b80cb018e0fbc01881b50a4e0dc425f84a305ea07ac515827886e316c402a83c905ea18740f58853158a0dc21e4c47708f216c402a8ae91c3242cc1e4452787ee00949a5848721790f2630f874e836b032c06381e1036a0f2405044a39c32149c66d43c987de16c402a803100ca12fc14d847908ee2b8c25141b58196031c2d8805503c200c49a5848710ee1d6479e80910fc6009466c81b51cbd032e06381e101960f2405046499a5646446654527805640fa264c5a722e60fbc1f091cf0a4e2f821e4c0c70196067a1b8c6d30f310bd60e0836b10ae09e20cfc3ef097e11dc23c8f710b4e1f7c2d880552165032e048819f032a4d2c17a81c106e200ac065903a86e30fdc0128b5721790bd61fb8025255a42f20cfc5b100aa02440cf830d0a4a16c402a819f0536005400e822926960bd40e080cb06d740e481d434b861a0a6c00d84110b4e45cc86d85f10de6157429f822a861b0a6c00e801b0822169c8b983ef0b8a1b3435d92e1045711d431f844b086a10c2114c4110b4e45cc825855704564e7c32483ad0de60734114844b1e3a165c89c867a85eb11d4208829b07de169c95688770eaa1d5c75d87bd19720fec0159195141201ec273821d025e46ac2f884dd262e0e7c44b82b18e3e380a0cfd34b047a37249d287591e7a1d743ba81f9004a067c0e08edb001a0bd20cfd3a50eae1ef43ac8f3d0eaa3aec01285b10ba20ac41fd802b141245b47db807b043a067c0df904b162a2c443a488628563065467a40cb8c321f82063c1e1018e2db40638d69018e302406580c700623592065c1e10196028406580c7061a13ac236868d0fb21ef43dd87570f2e2a6c6b683f7007a01943e090af0c3a0ac4684430d832a35b46b5827908221bb49cf855d1ee216c402a806507d64dec17f8309a2120e4a065c4110046031c2d880550b4e024406584bb07ee13ac34688390f7a1eec3df81eb0eae3aec79e8fb3153604241848a0922da08740db90db04c20df41ba933d1a16414a184c5a722e6320c1f5859b1da1032e0638091004606546b68309019613d418683fb0e5e20e43de87bb0f7e07ac3ab8ebb1e7a3ecc504916d021208740db826106ea4aca186c6191955032e04891ab043a032c64c4309818e35aa065cf891411031e0f080c701962e1a16dc41105b5032e06384c9004e032c20885a706120fdc186856d03820d2c015916d213e263481d86190e963cf4080812f03d63aec3df8a09232a087427385f10ac2417c0f0836b06fa37d21a5c4c906120fdc0638027069613bc82f88388697031c498430d8612132406380cb061a00ac81f876d09de0f22186c3090992031c065834b061a22341fb80271c5607bc85e430d81220d2a184c4c9018e009c065841103c2169c18483fb00561a2c2b681c11db6427c4c6903b0c321d2c79e8101025e07ac0fc8ebb0f7e28248ca821d09ce17c42b0830d235609e46e8837506d50c361b88e911b920fac186476d832a38aa345c1951bdd0f261fd8027232a20e43dd87bf03d607e475d8f3d141245b410e81b72096) (ReplayFast.packedGroup 6 0x2c42b34703821246d237ac15d20fd1b9e31a8f028daf18ac31a86d88d6303bc82680572595090612089af12b508b672c8e4f045a397a351c3f325211a7602a8ade8d17310c69881051c7d19ee05991988cdf080c0504659897e169c3bb45db8b4e4e9a2bdc1e1006203bc2bd85330c36187c72745c38bb6170c1a5465198661df470a4633a33202f22edc9ab13221c244d445c3848226ba2bec3cd0b6515ee70982791c3114ce4d68e548a4f3bfc99f804081df065407744ad895a0c1a28bc9a111a1038e2088037067a1e1c07180588a033bfc4b6819c89f709444c8408989f61c9404444fb92561c8448e435786ea0ccc1ab869d09930dd437340ef81de4b1c00844c785f2371225fc543002103be008854301dd00fe3c3803e849312fc124824711e112fe47782511215128e382871b138d0b36166890d12220bc4487449792ae256c4b986af12e910ae44f88ab08ce206a1e4c97f126a25ca182c0b306090dc638187070e1a24da1b0c47f0d450d7e00f91d4867b19c47af42f389f613d474b40ef81de404c00842c98afa15ec4b940ef8822169c0f080ef05923f0405040ef80220784077829d05e50c1e0d882330be50ade15b8dc485e70a440f3910c85db07840504121837a3712077c4110b4e45cc87283eb068e04842e28439045603bc2f942c986ba0d642f941499ba20b240a48c6c859304240818d52856f1d0c6d8861f1ba108ae32c8ef8837b49d40de8c58840f3c5c07c41e1a04200420b8c6ed0a121d020a4c107180d031e0638532822724ac385892e818f16042be893280eb22fc475846711d901060208993060e26dc17989ba80e727244e687fb0e2a272a020c35f05da264a01fcf01007e3d3a008c0410062374c00885a70822031c0398075067a032e97585c280eb031c0088f7104de170a039c23d13fe01ca008c0c700ea031c008809700c60fcc83e80cb079200f40b840cb8822169c2ab884300c60fcc83e84810906052414f829d130900460f08041170a031c03a80411ace0b240658011018e018c2d38411067a0104552842b26f6145a008c11303c20b240658041047e031c03183f320fa428c15b85a708220cf40f58025008237145528cb322da1d343b580110ee2149409040118022378468c83611bc5044e0658041154a044c06340418082415c0638041269e08ac30e8207006236ca115c0311bb2081e16480c700c60fcc83e85a7008216c402a807308220cf423b84792166466c250925680e7018c1f9907d08220a6c2d38207224a45cc51590290aba490a020c0c700ea00c402080731ac906be35082e280e716c402a80c707e606bc8448371045601cc0b8422b808235a402082c9018e06bc2d8805506e235b403183f320fa422423585b100aa10ac30e8db1193608ac68441af818e16c402a81af012e0526039814902e101ce03183f320fa00f403983c8835f031c15b80411ad2031c10382c9008235b42d88055022618746d88d7d193623cc6844041818e01d402081af006207845c141af808200c46ea80c70b6201540d7837107e6169c031841507c211f423582ef21120b240208031092e45cc78e925722be1b046e184a3097e187c6ef44bf84563492251ccc30c3e338224bc0c7006201040d785b100aa0dc46d9861d1bb10dc61f985a700c610541f082ef040e45cc1b841af8592010401881af1baa031c01885a70a6a4bdc45686a50866375c116c7730d1906be6ea8cb11bb2292c6eb40418592031c0d78041019607841f9908902e2018c83e846b082216c402a85a7067a4dec5c388ad08662e045bf861d16a2298c5b3422b9b82041c7a041af83c2032c06382c9045a05c40208b811b0a2e5c5ae8b4711e62e620b8c06307e641f420885a7035d052603183f320fa120c24284110b4e155c8b992431e3a495c36081711e2d01ce03183f320fa120c2428f710822169c82585571e3a08c488b9257273e0b8c039814900c60fcc83e80730b4e1704360822a8863051c37a84de8083031c03183f320fa032c164804108fa0bbc20885b100aa169c19e90b302e23f1215bc11b056d0dc636b8370885710442d3917300c60fcc83e847d05de46ac37685ed03621574119863f069e1b0439d865124ad0d2e1a5895a808310442d3917303c2032c063819503c6018c1f9907d045a428c16485b100aa048429f841122e6428c031842b008216cc1d091a922121a6c89d85f304660a4c1a786850e76144c4e189b888571044215869b227617b40d885f3215e08cc0938293069e3d3c34283870e76144c4e18dc1037623920d7d04b0aae0f240d785b28857104421543c98822155c9cf83ad0d364d5a1b8c5c91e123f1a16dc10d09c50b2604580c6845b031c2d880550196044a0cfc2a708a227d2089c4110b4e45cc03183f320fa166c2fa851724ae19640cf8171022608aa0b8c4110aba148c0b885b2845710448b984850db23c5c3fe855d0a461edc2f8801f010a03da065c097018f032c0638d66845306dc98040cb818e032c4ac41b58e02144a065c195045a032c0f081b52696028406380cb036a2a947b8822a836b078411480a1018e032c1648229082234642d39173047a27fc0da8dc503f2009c08180710eaa0b6c6594229819602441f784bf08ee11e47b8822906e202443e480c70cdd0dc654b9320845302441f784bf08ee)) (q (ReplayFast.packedGroup 6 0xc1430e8e9c87df3d749c043b79bc6185c6fc43179b72378c18b8f5b05a10da61f4917f10020de492881bc862f378c18b83051d1a0fb40458cf7000239843f98da5012a08245e543218762155c208911102f90c5e6f18321060a000473080a1111a0c5a1b0c63d0a7a0e442138451052e0a8c09f90bb21350c866f183050002398489a83178c163a8a182c6171bc50b960008e1685a300046eb42cfa5b24b3a160c54d08ae126213ec6cb1f5a0fa41bc8801116a143c23c84771f0a1d0c7e1816f24123b8c0cc425d8a1e3c1a11dc7670315082e36e885f1f5506d681a838711ed015e02b87010022187c0c386070002065470e40578c0e015a0d1c5431e1902de289823880af1864105861900ae02dc3808011034608ec28981b484771a643f692f6836b18640d1820303d613cc0da86a50002025c27982c120f208ec5d28bc516fa11b4084827c84770fdc99641b584ba0d8449f89c480af015c0da820ba0ae0044700405787d61c040089339016e0fdc279805720ae0fac38080112672025c2d880551c9231e404d8bd30046082c11c809103f201446b6420b8416284c6b640578002025c38081a31fd614d42d585c71fde1b6402b92c50c9e121c11c41a3812e13cc7248c791d2a1aa404d846d021246d40118bd2816f02dc00881a307d61c0410293390a26081429a823b0b8d02de00881a307d61c041029339016e144c11dc3750e0208ec4e142c1832a315213ec027236908ee04888bb04760b3a120c6990dee1a6c1f0420d80022e4a0e8c0111bd1071e04a8b7e83471c043698895024a08141ba8fd30d324124039419b8d521c0a0b6d3a51dbe486a089c4071d7621b493740f9a3221f5c8a540ef80ba3aec3c885d71e8d02de1f5820506ea171c99c85cb0a7e01cc2d586811dfe0a4c2644051a58e0142058c0b70a2d015e1a393a70d263fba028c0f900a2044c072805703b24d8c0b640578022404c1f94051822601440ec80f90335014607780b1023e044c0728d5100ae1b3436986bb07de03e400887ed0346059c1b48803115e41a48ed863f219a18cc8aa82c1054607444b08051038d074645780e50ad200dc0e3c305245d068e07780b1023e044c0728d5100ae1b341f780f900221fb44e184a7093e02fc00d819b0a6e3bcc9b1906922f502c608f811301ca354402b86cd0d7619ac83491db0c7e45544d890490161066e0088187856e0b946f240b18cd6044c02b8011033614dc05881990b7e00740b781872055066e366867e81df044c07c80570022071c0ae81610336074410681d903460c5c3f680ee841b0da4008819b041a14dc9b185970c661b9c2b5420d862e00443f685430c663c0c077c695056e03ba0e8c1610a8621120e3c1130022015c3f680eb0337193c83c867e830f106c1689362822703e405040fb821e03ea07cc0f90a6e074c7798057040614ec2b740f9a036080c00880570fda0d1c10593a70d263fbc1ba80eb1bd6004402b87ed068e082c2a18203274e1a4c2d48fef06ea03ac7ff91170002222c75780f91c8a3fba07cc27d06420c7489b819b003e044c07c82e7054a4422089c1c706aa3c0417383ad23ce2bc40e840ef82ce055c0ae80fb0242044c38f8711127103ae28989c280af015c077816c80af004402b85372372133c1068187014203ac12083a3891e36ca120c61f0c1237a2077c0572372133c1068537030e0284075c3b7006e0bac0ec805912c203ac43881da80af015c1f780ef0022150c1a3820b086a3eb42e385c520d2080c34c880300e62afa11bc73510ed05b66ef80011bd5015e12086f5048208dc077805702ce02840ab815d0d0e004437e83a302d9015e101805684830904106805687e7370429980011d123a1439b8ce885cb180430d8e26856f187c13c86071c71090600882410d32150c3bb424180ae080c0508237041601cc0b6c5b11bbe05b46f5423781de00442d884bf07e641fc8e8820d012e4ce42e5815d021a171c1728541046e140403982b71b8201040c887db092e090427d4501914e149c6e88db1125a170a1d1c3a306e2048430c8928897f404c337805684171a0c1a34187879a48a2077c20b00af150c2e34031883208c47a640118022061c02b85a70a56106407785b100621a74032917323fd061e02b8011239a061a25ec3d52485128e71d828e87eb07e425e411988ee04621d1c10b13790e2e770850086c31c74251422b8cda08aa176d2f30b990aa6338865c85174dbc02b42458b5e0d82119c3f511c508b6297828a83c3019c7d441d780be4e320dec3b1071500d601a933a8317017c3dc40c78552031a0c3d07920420282063c2a504663cfa058d0491176075c0ce405781de004432c857b0d8e061c008904d0b4e15ec2a18347086600c407786590d8e4e9c058872b03c21a9425683d9082a0bb402b80c70459015e008805705d9031e1228563016601440c540b180221ac4058405780ae4132058c0ef0cb215ec00880b10d8e061a058c0b10b4e00442bd84bf0d46078401880ef0cb21b2436386a505da1c141a3904d086608b41d185630a3e014433180bb018e1944345861d03791c162bd80b102e10bb62d38011097e1a8c17640b1897e03bc32c857b0022169c33587270162004425f80ef0cb215ec39381e10d8248243428199052a0a4c28f91a4816310643fe81b10bda) (ReplayFast.packedGroup 6 0xda413e81ce806b0b1c01a8359060a011c00283f705ba2e5c01184ef1de220e216ec9ff1b8202847b8806509d60de41fb8b7f0046262441c87bd03d607f43ab8a9b1ac2391468982dd014a2032163c359000a03860008db2806b0c141ac8047000a370401a8c1c80eb183c1634035806a10f445a403593fe02341bc80e5023a00d497180e11fb644d417582f702b203a403a85fd1c5d01d60e4807506bb17f46674075820a4a9409987c5206201d20e4c5fd1a5d03a6072811d06f20bdc0ac80370cc6045485783d51081038601b83b302760a0c0e481d9074e3d3c1d583cd161d00d60008e15158a330c275860f1c320ef401a8d25020a4a943aa87c500de16dc8044035823a0394033849d014a03843bd80e9006a3e647d3886686b300146da413b82760f4c1ac434d825e48da023c0051b82011c182433b8c1e226c4468c3a808f0d3419d8db5183a143c37c804706ba4b641d8821b09de265a1aec6f907ee13bc307932d1735011e37c8001008e2e4a1a6cdb50676307404690ad06990d663d983b3027627741ec851910810d360008db102aa0d6219dcc1d06ba0d3437c8db10676011c5cb434d87360d742b68db100020cec70a85fd06990e6e1ae87951b620cec1b0c60f1c550d7661a86f91b62387c23684e903790d66661829f1a490cee37c833a869b38ac89a8e2e867711b427581bc858f30ec89a889a817322d432983f1100211e41bc86cb0a1e048c37782e7066a02e416381690d0a053c8bc82a71e410a7e8d387551ae90a760008be284cf0d34133423b87fa4aea0c1c29f053a27b2096c23b1d81011e9c88876800b011c0c18005009b00046ed4047809a02540268183160200141ac833b07623acc1f691a9086a0c84091860b1d562c94023411990fa16b41f6841108f6018c0968fad217e4df408c4359809a060c002833b076246a4190887b01160d643058bd51b5608246814359978633bc6cf93751d310d3e1048d6c809b01347ad833b800a060c91c404f90662102026c04d009e00140c18305185644d47ed83f70c1636ac74c802703de136a17bc741200e0d740b4404f809a00140c18305185637c404683b3006e0fdc275861d1d4e33f43c38f4f088621846aa8133020a131475687d10eaa1dac8a6404d800a182c026818305ee0c141fb80a10762478c63e8bd5009e008c3c58daa809b060c002804d05ee0c146e683f70c3a31dc5e881f32659013617b800503060c141fb861d18ee2f44011841f10721ef43df81ef0eae3cf46b68dff18562e346f881c31536013493b8d1e85ef0014277830482770ecc01b813a83e34a6c36f4193800230820c1c617000903d617b80f4800b379c00281828253048c2718fb1087a04a48c281930186058c78380171f420cf20edd17f06f2143c928827c83b31c3c8d180c2839f0de40d486cb024a482419d41bd821206f209dcaaf079a0e9c420870f035a073c213813b0721073e0ed895e837b47744f841a98a1e1b2c48c413b8c5a4a5207dc13b05ba03ea0c1c6111bc900ce19884c6800b001401983b123520c848c140478a1e06f425a8f9e806700140198305008e4b3c6e983ed0a7a0e4c2198b85019e37142f287ab0f8e37840b5c46d09d21ab4249404780660c145c28d6711ce374a002c033000a011c050804f87621fcc1e693890a7a0e4419083612341011e0028305008e013c7ad8c58809f28d451983b108da13a42ff8c611fce10448f187a70aae4a6c2218be50052212c2f68405043a1b847914047800a00cc18280471eb602847a9875b0f961d743ba802303e20ec403291a1144e223438785ff1cea366423684e9037627c46e28127023a05ac0c1817f0a4a09cc8d18390808f00cc5c2400598460c140198005008e3d4c3aa8dd30f52179418240478a7a2cd45d380471f622eca023c1f7141e284423684e903521d543e2806f13e204146e28b610506019c0528733210e1dec0b7922f1ea2069c0cc400580660c140e7800518c6054472a4005800a0fa43c68fb1087a047c28785930b1e14a429c818112e2353c7d084770ec206ec5428a8720ed00160f881d91896362c72585711ea611b43ae87590eb61dd479e87cb13e2371408e8005008e10cc2da8492808f06ec011804f00960364820400583760014023827301b24a5c06290331a6d076601681511eae30420e7cb35174e2dd483d875503531ea43a341518a2a3d4a019c095077a00cc29e81d909a100ce2ff8033226a37a2019cc2301ca3dbc1de830503e2460c0468aa502a200cc0708dd3088e06a48b082151296091c1288983069e263a0d4c0590052437c0d4875520f601bc6c98101021203a46e241a987fa3aec3d4839b0a92167433e82c719d24a5c80e8d4a82a33cfc5438a5515c2087480c403381c200cc1f98dea80670c140f880e123060ef401981dd02a20d641ae82d70b1a06a42a988d7238a0e448848513079a1fe20a8c1dd077a073c8e283cd07a247f40a841cf8b22054646b85130dde0854260899508c2232a019c1cf011a0ef401980a302a2056405f907308723d7446b87e90b1a15f48e243f3877a2014287859111ad0bae1de83f325c6115477682eb24d60f342c291c488ab0d141c883cd1f7e21021f9c037077a1fa42c689db23890c5e41980e525c5038622a829701c107c60f881f718210c166dc83171bc6))) (q (q (ReplayFast.packedGroup 6 0xde408e8169028e05049288a9703aa038203ac003152e3704074862301ca00fc6228075187a2b5c696800108e2386c01b840f076621049718191074e20cc27a844d0f660e441e784331d6e46b487789d280eb000c074803f1b82188c62280e5000201d40008db1152e1be4037875b0f9617f40ee8037081e0cf40c888b91a5d077645c8d2480eb01d461941c98bfa3872001c03f01d2072400180010c2e0772106c37306da0ab2001c00300020394284811d06f205a40a3814124a2083c13881d51ba9000e0728509023a0de40b48147028204bc92882710c46023430b81d50002314c69e8cdd020a0fec27a8003049e24720eac037081e0ecc97187a5074e13648964003820a3bac0018a148393072401f81d500020776736861d1d5244d48ce41c9807e03a4107800103ba07545808e5b161a07243058e9883bb00fc00080e903aa2c040ee820d18a507766e680e5011a47dc3ab87bd043e00dc20783b310824b8c1d3833d089a072441987b3079e3adc0ee8ea6843f00043978cdc841b182c30e8c7d226a31da0eac617007d071e3af818a807f02546da803f184504ee2078841062e1eca071c5550cf100fe01f80e9041a04040718eef08ea37147a5813a81c7083401f80e9038e39dc08280e2838f071c08085090d920de439f87430dd61bc483c81d5043d08366f580e9041a00fc364850906f21cfc37886eb0e86188c08e9079043f48249b8420d81d200fc008808d01ca0fac106840f10824b8c41987b2841b37140e881f3196601bc3aa8ebb1d82374a01fc03f1b690756284813d01ca48da030c6ad070211c403087910f561f1416041cf8d4a4e520e4c0e5032100fe01f8c22838f188c0904191a26a1bb401b850907664b8c7a78787225a113441e413b8206038e3118d4a807f37ac6f3918301d2142420a9175032204ec5808e730f3a42942fb9135076621041f4803f01c615740ea89dc82770644074813b006e1bb420a808d076621047a7855d1bc242941f48805060e0e341ef85af100e0aa20d4c39f0bd904ee09d837915b21b2c6f0413b811a06a409d85f719c506a645985f7024104ee0fb813b1ba5064607486ed0a12064489a81a906f205c456c912d0d8a25ac97141a99bce371435681f3091203a44598121032201bc3ad87cb042e34642bb83b31196056c48041919bce22cc0fb819106f22b6435281c7035234dc238810500de1d6c3e58577093210cc072811d22ca23020e3c08d196506a60fb88b3144a04ea0c8cdd3091222cc09081f7011a32cc09dc6ed0a12100409d806f025e1d5410f87e482f711c409640e9812a046400880fd01d2064c0748c2281fb03940c840e9823203a407e85b100aa00047d880e5203610f4856811f0c82031414c866b15e206a478640fd823203a407e801101ca06441728119002203940c887b501d203f402e907902f6071c3018e1c838f0004074417b9c7238ac70c84ef038d03f683c801101ca064430e80f380023762074c11901d23ec4072901b087a42b487f811f0a7e03f406282990cd62c1c0d4828881d3017408c80e91c42387c23684e91c420044713840320f2388c07281911c260e04223906d0f561ebc2ea879281d3046483c801101ca06440748e7d1c9a39e439b808d19c903a6046811903a20044072819120f205ec0748e7119c61cdc72540e9802203940c880e901e506461f5907907660d143d992e3202600dc21c852d1d5e0eac47e82a7133903ce23690790c0a339c7278d45005e04cc08289d5000603ca074c0e507d641e40089297241207243d992e3202603a40c841c9909210e42208a1d09d211b41f590790022106c3028aff20d2166c2e481eb07d621242198441087246b483481091b8a1b241259386838f111c2e9838108da454c3d587d1072e1764261418f87f64a620bdce8500220c0a0b5ccc50266349a09dd0e100dd046600280351b7902e624283db014a018c56b8ec52212084c298922f02de3acc1d0852280b300d40028dc1060a016405c8e2509de143c61e83f715ae27fc8568b9d004620e40e78f0710c9016601a80051c4a27fc6e083051c5a02e42758c3d07ee2b5c02c8b9d0046107c3de88390eae3ecc51481091a5a373403380a50ef620344834059811a333402c88b11a59016601b83b301ca016408580a5252e41cc83a82c3051204ec89a82eb01d102e671280011c3500d601a800513fe37041828db502d6022c0e380b91b6e1a241ae83f709de107c3dd8ebb2322072205cc20d038e0fb4031841102f6143c063811906f21b2c45a81a910ea1cfc21d80b926f9046609184e3018e0fb41fb82130fe60464277841f0f763aec307864882f710441fb8acd198e13bc015841f0f763aec8c8832d1d8634a4097821d021a0294883906307b6120c2f885f3109615742b0818f02f63d44839420d812a022c10683f70002385466184ef083e1eec75d91910d1234920b5c305000a00d46e08db50746071c0b583b123520c84909416b9b6a38ec6da83a30116183c208868d0f763aec3de87c707ee27fc3248ccb15a60b6c086802b065a3b0c097821d220e418c1ed816b0be217cc06f80e70aba15840c782ac82d7029405f929708660c640b58db0858f10cc0b5427d9f9e16e201ac005006a3072023c6a1066900d61638047000a27fc6e08035039f1b2c1bc850f107e) (ReplayFast.packedGroup 6 0x6e45228c55039a306427a872f0f7a1eec3e38ebb00f604bc1038c730c463014238854d18920dd410082831fb20a1435286b9092610cc84e90831f86098a103ca452322301415f8fcd18920b1c84c41cd8372290c01583fb004a16220dcc16f0372073430782070e5e1ef431187571536355a103c02300563a7c27a846d13aa42340de8d5701b2421c72441cda48a09c40ff8dce837305bc30781b881c7142420783b10902451c75b84e1089a112c0e686eb1f3e167c071859882df27fc0b78a4518fa0fac103822784064342103c00118aa00ac60c872f0f7e065479e8edb18f105be01583fb13fe089c13483470a86080c39787bd0f761efc3ab8ebb1e7a2a6c7d9807b108e0404084812f036e425451b90450cc205bc1418add040e34d2157d25f107109a6592872f0f7a1d5c54d8fb31ab604241574227804600ac1fd89ff1c0a06e42f58a9309ea1cbc41c908d0f7a1eec0f580d90eae3aec54d8fb300f63444084812f252e36241348fcd063a42d478941b9804600ac1fd84f50e5e20e484687bb0f7e036c06e8ebb1e7a3d1c03d8847069206e45489144837306e4113878115761e3a0f8c41d1ba2015c6e440a980560fec20e89ff00220b0405481f105ba0754179827103d60bdc39787bd0f761efc3ab8ebb1e7a3ecc7a38847021208740db83771b990bde01583fb0912107427a872f211a1ef43dd87bf01b21d5c75d8f3d15363ecc03d8edb0202042409786211b9a144c1ba816885e710740088dfe85bb008c00083fb09ea462c41c41f181520b0420e8011000227fc30781f1231609c20f8c1d51f6a35b20eac30503e102a6160841d002200044ff81d5015237fc16e8dda815310740088001091215b417980a909ea0f342088415244e0efc73685131f250bce20e801100560fec39787bd0f761efc3ab8ebb1e7a3ecc7a38847021208740db91011b990abe15f8dcc815300ac1fd8489083a13d4397908d0f7a1eec06c87571d763ecc03d8101021204bc6e6837502d20abc054851283ab0b040118001005627fc30782f305ba14f40e98ef305ee07546eb84eb08da27540de8d17057e370a0eac001266e22cc35281d51a2d0bde00086131bbd0bce011841d002200ac17982f71bee13ac23689d5037a2acc68e82bf1b950bde99b88b30d4a075468e42f389120bcc4c58ab306ea0a12179c48905e6008c7ef42c1883a0044000802b012e27fc17b82c118a631c41838c1713ee07c463b4307883a00440008c53082228fc01583fb0d1a1eec75d918700f6464410e812f18060afc1348fcd1dba0f6c2f942c1800200ac1fd89ff0582183c1838a3118a2303c627802509ea1cbc87987bb01b23aec8c3807b232208740978bf91f9a3ccc242917922110c1e01583fb082207c451d8c6f1ada13d439780250f7643cc75d80d9230e01ec8c8821d025e30047e68f3307b61214333910883e310441d8938903e10c0e7e6846b188e4bbc84c42f7883a0044000802b07f6025c4ff82f718a60c1463b872f0f763aec8c3807b043a04bc7ee861918fd0bde000802b07f6025c4ff860f06060c1439786130f76315c75d82f6860b10541d8817d0aae4e24226844b253617b442186f3039a3e7c2cc430380560fec39787bb0c263aec63d82f7a30e0bae03d821d025e3f72160c60f000230a416e8c20815304f42408779109e0b7c0558fc301510abe1ba82011fb23914142869701f70a9417340a98402120407d80a90ef104d604b8134850b04747ec82010506391434b86d50c5a18ac2209259050904d609a82af197904d665e89ff17be183c09a82eb05820fdc11982dd19e90bae00084f500460bac64f823311110bae011924710720fdc67a8a5d0c2622f467d41f1876222f40f841358046000420a82eb09ea04d423881051536184c8da875f0d4a1f9c99b843314ce33846808fd1213a4a6c2ab91511f3d04d627a84bb0046000409a911d03fa1d6c41c87cb078227c4309854705ee0c0c3118c8a860710541d887a72712005c45e8779192d0bde3118c9085d70b0400084f50976008c1e08613037a0bac08291b50d4a4cdc67082dd1a010bae1758546837b07fc0de42eba48a298415f8c90858313d4011914f10721ef40ff875715360b0464242e58402496a16ec3b10aae14f40e98598858706f41e08838858332bc52682be855f10740088cba85330ec4759852923520fb4031817d06420bbc15442898eae1ef454a4271a5e221da10fc10925e23eca0eec1090739075623881052465074635083e0831f1c0408c412d870211b409641478d8e143c09dc43d096503f63b3927e81d30fe466740e587ee063a027c9f50e1e0aba001c00301d20fac3d9801101ca03f4971840f009d000e0018db3000236d4001c0030c3e000c074860903a103a600180e9028e389409d81d5226a0b620eac70104f238da09dc13b01d201320c8c0011ba903a60c880e91b6906463098002828f04ec30f8002827736d46f380e98c2a000e04a800280eb187430b8cfc807f187430b8e92806f0de46d84003807e03a4001801100ea03840748003002200dc03ac3eb027500de01f80030022000483c860b0c3a39a2001c03f01d203940018dc1152e083c03a8e2d159a000470a8037081e0ecc42092e303220e9c419844d0f660f3c75b87a506c101d601f80e90006370403a80e50a12)) (q (ReplayFast.packedGroup 6 0x180c67641b980460fac072841f10721ef43df81eb0eae3cf47d980470a8640bc7ff833d21a106d6635860318cd03ee1f5878d087a3ec48b588f7036a4e6407d41af89ce1b1c4f0901712f23dfc79b41ab89ce068e21e811f1f6225c40548fa10a7e14b47c28017067905be1c39388829b00ac9c1908c808f0fd4023414b89de3a72026c4ef1d19011e72386031c8500d60268b7f009a03840268047006902e67e191ca810b425c7e1844107de4422023c08b0172011c01e921f045e05140a6888d083a00442098f7100ca27fc7a88085023a052c226820d26ee142413c89e91c6d052e45b83ad0bc617a426f84e50a12059c1e7847f1b82489c769910900e6038e32b8392810b36c404280231b7a13d40b74085867630f2023c0b9083a00447b8806513fe011c51391a10f0e049c387813f04623d448578085101a052c3de81ab01c504fe209803d1e72401409f81530371011e05c841d0022104c01e8f7100ca12244ff81a3046208bc7a880850356052c3de80e3023a06bc051870f214e083445b8046835f008408e84a9017e0e0c29041ab891210747e6810b0f3e4a5c0d7831302d2144c3808058834702e420e8011082600f47b8806513fe0c3c79c9005095604fc0a981b913ea22dc3c4804701c61ef40a5c68d058238ca023c27f018a0e0c21c8441221242fc89d8046817302e40ca808b07624684513855b0aaa104c7b8806513fe087c0a2844d089603ac16c8dc081d7142441e81cd0e4644241158bff2275038e6228db10eae1f1c7d98c3917ee30f4275854c8173022c71d80b9051e03ac0d1841300ca0fac7b889ff01b6038c0a583db0b8a1b2415b8dc0834700f4075841300ca0fac1b3921f1ee227fc06d934501c6052c88483db03463ef433d922e834746ec7b040eb8346122420e8413007a3dc403289ff035627fc08e8413007a3dc40328f390956476409f8153028607743c481b9075a06b4053826320a61d4431486bd0d361a1439e80eb1b81098e2d5906905ce0a1c36741b98e1e4ad422841a3988a12244ff8db107d6104c01e8f7100ca06e479c9005095647640a982e103ba1e240d1905309aa0eb40d687510c5244ec34d86850e7a0dc46e041a387d616ac2d482632212068c1c941b9882600f47b88065035742ec0d5905321461cc46d783ac835716ac2d48ff322120eb41a3870f218e008205cc413007a40dc3cf866303560d4a01ac04d006a32b493c89ff01720a640dc82c300560fec4f4872f0f763aec1758ec2858706e420e801101d106e60158411083a00441f6806313fe2b5c71b8d2d147238cc17780db09ea1cbc3de87bf0f8e3cf476d8d7f019e3f0c6d881070e5102e693c89ff05b60a6420e8011017206e445989e88373107400880b901d310743098118817338dc05c86231c6502e601583fb13ee1a346bf87bb019e3aec03d812f13fe02e47e64035809a32b402680e924f20fb403189ff05860b3425183b11d6646a42948433006a103c9c482c71a5e11c40dc810705b244246d88dc122761bac1bc88dc806b107416e8d2f1c7a38d48c887630f8e13b401a42dd9b7213ac16e85fd1a590b7620e80f902310b3602682c324f20fb416d84a307621fcc8d484a31d6627fc1638adb233e084a163c5fd1b790b0e0ca8a471b750b0620e861300b109c675d87971d86130c10e9128843f107416c805881d30fec074404d809a087c134c0011705087e026826883bb065414a829707d6087c0ee426993fe09a41388b8f03aa0a265c682858c1e2e2a138c41d00222e3a134c269032a17f45c642698c062e2a103d389040d02a62fa82c50346030a026c04d0151074634f81d0809b0244026426385f216fc166421f8e1e1144010863b087205cc1408f82840f0fac29f826283bb0eb42b2851d0e2d06e627a92ec81c70fac1b39345139e4422026c0970bfa013206dc4392139013602680db01c615d2077cf171f99038e0ca8c2a81b7036c02683f913fe038c07781dd195d03be10f86031b95038e07181951975038e0dc83b107f2081c13483b1081e4e2430380e301dd09a66b5904d1bf1081e1d88207209a202c6e68433021213320e6c3b107220e3484e8ab717fd06e61d883f902ea081c134840f2712181c0e680e3832a06e409e80e284d3008c47a8dc8840f13ac0ca8023186220e20e6c02311ea3742077cd73209a381a06dc5fd01b615d41fc86031972008c1ba8dff040a1cbc3dd87bf1d763cf494440db809a06546158195197627fc0ca83b10c0e036c07781b98922347a077c195076237e4207813d2712038c70340db88da13ac303802306ea0fe401589d5037229ec53c872f21e61eec06d80dd1d7603bc7a38ee7110906e623684bb07f2174439787bb014a092c75d80ef0ef61bfc7a385dd1139013604885fd009a000404b8c20809b27fc02681cd152a1ef43ab8fb30212000420e83bf153606e41f587f7274214b42198439040e188c6e48ae31189081e29f83eb0002174420e84bb0836081c5289069099a166c08281b8840f10742e884bb083614fc1f58001004600ac4ea81b9040e098e834859a840f180c574404d809a0a2443b81eb0a6a0fac00089ff0bea10e42208aa12199073600086031ccd06e63018d3a82df07fc16141358bea4e8429a83be8153024424489ff012e04d41fd802b000202a455c816f0b62) (ReplayFast.packedGroup 6 0x203ac09b000303a4000403f8246018c02391311c1a2204148887f02ae1a140b8400582fa18f407240018002001401f8dda80b31aac3124055882e15241b3822d221100fe00280e1019500d62ab929b01e60162002c005171a065420e8011006a182c30e8bd2800b049401a92391eb604a41f6803f00c6049407580350fe6015411e80051d4e031c028403f824a03ac03a803f006901d6094812501d600d402a82990c1601d2094c41d006a08f405080eb824a00d4002812501d600d401e87a7247103ae01a81251d4e049401a823d028a217485d84131ee201941d88a272342112c2aa855b00aa03ac30f919c824b038401a841d002218740ca8e0080eb340c6d582091d3100fe03a861d069e00fa07dc1bb03de0daa079c415218103a630b8034800b08f420e861f0009038630580348197000420e80111bb901f602f85a320aa452a01bc03715b1011e1f881231c1a44c4281847500c61054426887f00fa15fa01ac047006a2dfa03ec3f100c6447c2d68411024644c42818e0d0c8e21fc2258b12806b00d4045807c806b032c023807d006a038420e8f710832004403289ff01d230f401180fb1f5a03cc719898909de0fdc3de88390eae358c7d9810107d2077a07dc41d002203a461e890710ee083c3ab938f1c6503a620e8011041e03a2079cf71007a10641f48065223e217478d85e326a9032e01a807d008e032c07980011c3a386c82b86031c3103ce7ad8f71082601944ff878d1f62128c08f9034819700040e480f3215621741d88a270ab608d41ad888e80fb011c03e8035195a10740658011000227fc07d8e1b01ca38dc09281291afd04961fd841d002200940e0898d025e18646e0879d023103ee07d82d5025203ee20e80cb0022000403189ff01f62b142a880e881f71074065801107da27fc07280fb07b6048c2718213100227a207dc41d0022018c51e80e88197000407d8e1d0bfa032c70d40fb9eb6128c065ca99019503ce2d880e881cb0fa43d3817d07620054338838d159e0c8203ec04724f1015e092881c806b00d46db8047808e09a404b804713fe015c0ea841d00220a2202bc9ff008e00d45c3807d00ae3ec43c6811f01ca2d1403284131ee240d2072c09116a501f602b8f5b012216c49668b5480af01f40aa811f00ae2e340728375040a1b4c07d918c81cb406c107815507f6068c95384e71072107c01387bb16e22d648d38b7880af083c08f8fb1087a27ec59e80570a7e14b40548f850e1e10fa03ecf5b0509014617780db0109011e04b8091006a011c028807d03223c2c01a804700a201f40008cb1008e00d4028807d0322000420e801113fe03941078e6113121eec75d919102aa34f2072c41d01ca4b3c000841d0022462a072c3fb0002008c43b88390c261d5427384ef1d76282410e8f3f041e1b0c732407d883a27fc0ea801100fa039465d820f083a00440aa8df92616347a072c9ff03aa01f4107860f13fe07540798cb907f6008c5568ab11bee039427782ae81e744743ab87bd13fe0754072c9891bed01f620e8011048637c2028c035008e02440288c25041e08cc14e8001189e13bc8ca87bb1d763d548c8812f23262fe2028c9ff184a083c0ea841d0022014463b8bed18e200ac51f8155180646443b28f3d1db6186460b825d18fd014610781d502aa183c5f5805118024cac63740478122011a02bc3e9040a1b4c09281c480a313bc6374047806a011c028820f0321014601a8047041e37cc02880570c0637ba02bc1951be1014610785fd1be50136375873e808f00d402381910326013400080510bfa398a028c0e5083a4b3c00080230bfa015c6c7404d800232c416880011bba064c0c880e50c0e01f43038051009901f6000812b1cd901460008a171bbd013630180f2808f00d44ff8047248201f4028804d0bfa37ea026c0e5009a0dd409284ef0299013601185b101ca1074095804d12f904ae011898909de06aa03ec0510bfa183c7ad8c7880a301440728c25004601f42fe92451d1e368402bc4ef262901460728c250bfa008c7238e8f009b07fc85e4047808e0134028812b00ae05bc7ad814a829b008c41c841f03d61eec3df8ebb1e7a2824951814c8297008c072814b1072107c0f587bb0f7e3aec79e8a0922da0874114416f93fa31f2095c05103723d6c01180e503e2052c41c81eb035d014610288951eea0f5c0b7812b0919013607280511d32181c0268e9a835f06bc20f404d98d2008c7468cef009a26240d5c83903d606ba028c195036a073410280e5083a077420f81af00a206aa0eec205083a139c3ed83750d921d0c39f920906ad06ae0e6802b036a1efc0d78f3d1f72077476d8e9480af340c3038d04808f011c02b81ab1eb6008c072814b1072262c3018e048297052c30184ef1d4507c6681860319f906be3df8f3d0f763aec0118a0922da08740db837d04c106ae0ca901b01ca06bc0f8802303ba07e40d58838835f008c0d790e90d8e06bc1f485c71142172c7e3816f096e040441141dd8da235b202bc057037331f43018f5b18ed015e0ca814700ad05be0b78f7e80af015c3018c8080af1074637805718f5011e6f88195039a0fac612841d0372139c3ed837d24a207747d9887703d6434402341dd8056008c3aa87591d763cf4504916d043a06dc13082031bde180c5b241cd99e2)))) (q (q (q (ReplayFast.packedGroup 6 0x27fc203805906ea0474130802b04860bcc1bb828f083a09e49a483b10eaa1d7c75d85fb1e8e01ec097813105d64d6408a413188e20414098818b104e20a412d82b51049016604d8027080e0fbc08481f921961d743aa875b0e5a3aec3e580591e8e08741bb909f036e086202cc109056e0e741d885a30d5a16e42928391086613f424c831d078a188c02c41bf8136009c20381bf093e081413081c11482263484f874d025e04143e382f305d6188c08a828508d642d478984e91e5d06fe1f790cb0eb23cf452080f2802708f44ff84a900260a1c04d81bf05e64b5413c41bf804e017c079807105d60ddc31185a312f60a12038c381080e017c238810514523fc43aa8ebb0f22177c7a34059858e045c23881c700e1004e14383ef013603cc013805f21961d54017838100261d6c3e587591e7a1ea475d81f90212101c7a38f312386012c7ca80490446089433484450892117c2a781bf235a126c3a2846f00b112a613092bf050d100e00080e08797101c02f8381079647c21b1c6ad01d715dc024400180020c940754241813a2dfa094c5ff175d03ae000848901d6027c09441cb804612cc6b041298a1a047c21e878d1f623cec8fa8155041e25c44528fa113d604a401184b3039208e495f81cb158a40d211cce311c32069469541cba57e17e470d41c99aee34240d28d7c82533cec8fa850d12e227ac08f843d03023e84452813b041e3ec43c683e50ba20724094814710e6170481a93170482072c11c8a1e82533cec8fa81c9041e055425485ff02521cdc5d741c99ada2dbc39b8b7281f3008c7f4407d800603ca000c48901d63ec40008f6f20ae3d6c29485390392100c03e400181f20fa421e848901d6101c1b18045004608fc259898d101e0554000830486c703e400181c50c0a0ada07ccfb1091203ac11e89ff01f23dbc82b8f5b0a5214e403e81c987d210f44078155024a07241b882dd034a0e5a0e4d3490eaa0d8c75d823323220b0a092c1b905b2069410f407d87d210f41fb839d0452047c40781551f0a0e04258831d058e01f428781c881f31224075826100460fa421e8407101e055407c84b5097e051c2608269024a0baa260c43d07d2203c14244bf873e0dc498e82dc896b00ac2fc9349055e0bdc7b2875481f3055421e83e9101e047c0dc82d902664ac406c80bf018a1c3c90488e109ce143c07c81ae84c3026c0794219843217ec130837d04d112ce91892d689532e4c5cc81a516b9128e5b785ff16f5127e2fc8376893b0274001449783fe01c2248c3e70021123e2068010891b035422842f191aa232417888c6890f10248c491b688f33f5460e447388120ebc8938927236e14c42138451054f0a9c2b2916888af35b46078737181511561dc853526e510fe075843f0132038221fcc2501d7048c0758099012e10fc96380f304c6112e1449375034510fe0b584358bfe0dda0b5c097051103ae5ef80eb0196048c597820f013e14340b584350896107c21f444b8a1a0f9420483b5084910fe9ba843e886b0f942e8844b186610241da850b086a3702225c5e5034a1ec44aa8767263510fe3268c0e82d719340b544358dc613c4449824113b1107e9268ec082d730e49ba8c14800300040b54033800200ca090c001024108fe000823e883b0004910441b800229d2207c00114e1100e0008a0e87f7000474143f980022bf21fbc00114210fd60008a7687e7000458143f180022be21f7c0011b890f7e0008a3287b3000463043d78002317a1eac00115ed0f4e0008af2879b000456f43bd80022c121d9c00115490eae0008c628747000458343a180022bea1cfc0011d010e760008bb8873700046cb4397800239421bbc0011bcd0dc60008e7a86db0004743436b800238921b4c0011c4d0d9e0008e1e86c30004564435d80022b1a1adc00115950d660008c5886af0004739435380022bd21a7c0011ce10d260008e76868b000462d433b800239fa18ec00117690c5e0008bba860f000473a43058002388217bc0011a890bce0008aa885d7000468c42dd8002351a16dc0011a910b660008d0c85ab000453942d180023502166c0011a950b1e0008b608587000469b42c18002388a15bc001176d0abe0008e78853b0004742429180022bfa147c00115450a260008db4850f00046e942858002378a13cc0011bc909a60008dea84c70004659425d800237a2121c001154d08d60008e5284670004726422980022e9a10fc0011b15084e0008e4e8413000472541f18002384a0efc00115c107760008e54839b00045d941c980022ef20e2c001172906e60008d94836b00046bc41af8002366a0d5c00116e9068e0008d66832700046c94191800230420b7c0011b31055e0008a84829b0004543414b800230d2095c0011469048e04e807481d703ac04c8c2501d60264091412997a24dd467e412381d630a4286809f013a47d4091412589e203e2091cc1d024a28845118b2917c64afc09141258e6e2ccc5188a2f26ea3c1c60741239e0e2f72075c0011bc2174408f80cb012e048c83f88d90c0a03aa091c0011966000404a80970246388c5db93751ad9048e00080970c0a36d2079c001170901f620384f100f903ae0008e230bf23892074c5ff182d03860008de081970004611407d88e601f203ac09b0005014603183ed00a1000603a841d0006) (ReplayFast.packedGroup 6 0x1cdc5e4419d96fe36ec80d8db71b66152c7f88a9902120bb46d8412d8ba2193423981a1013a04b4286897108ee27ac227819c83431744326847313fe02745bf81291b66017c6db81cb1b7104a62868f070ce204a2096c12d00463f5418087630eca1d5c3d68f531d3a1794733412d8c0a2f245d68bd1025a2f020cec09d0442101c286843d1e0e19ac2ff8677067e286a0bdc6f910ed04a62868f3b087a3c1c3358a0715a22b1433b8023031901c6326809d041e188c0948543209a0ebc038819d00463f5496b83010ec606dc3ab888b125201aa038d04d075e188c107809d16fe36dc6d9802300e2344a094c50707c603a409441759a5a28a471641298c46083c04e864d02ea0684094817a83432dfc0118db3034238ac0388d2a834317e46de417b82f62eb45728ae71cce1cd47a9417b9d821d8c3ab817b00463d4c74980711aa905ee1c08bd1178205ec5b341298e6e04a40118300833b2dfc5c587371705062e04f800e826344ec36a41158c4e18b43149322801f003c078c003014100be0fb8376801f0164000823d13fe003c01780f104060fac0ca81df21a103c620380f104c200ac011924507de0424035908b0eb21d6c0978f3d0f960a1c1bb87f306c60f3c7e682ea81e30a1c96c80e0805f0164000802f0a86080c1a3809b01e2071c827868501e60454084810500c20fba08ac5d1213e06dc0cb819d1dca02ec2b9827881e3406c070407b94520b72030c2f3057e0baa017c3770bf209e2007c23d13fe0164000800f0a7a074c017834707d6196a017c07b06ee168c017840700be269c14285a30912026c2b6802f02ea101c02f92450c460fbc09081ff00c2106c163840f046d01ee29e807b1f620d5a03dc09b072a15b40ba9245259e12941ea83d3046e0732007c3950002003c02c8001013609e4203805f23e21ebc3d887d30ece01ec07885f9073a0dc4828844712f611b427485e1098503c61ca83bf0bf21e341ab407b80f617e41ce802300e201fe31182dc80f747c43d887670a960e540178407259e188c1ab81cd05a20c7c7f880f100f5016600080cb0c9a027c02c904d075e01fc619860518a101fe02c864d013e1e6c61491f10f621d9c23c8b2e80b3027c326843f0ba2016403f8473184101fe3268c290a0e10fc04f805907c601fc074c3af13e501fe3028c3280b3193402c864d00fe0e5402f85f9013a045203fc62300b20e0403f8c3b02f6300203fc31f0bfe068202ccc3d0e6e31da009c48505bd003e826809b077d001e9a3919f236d00060df80130002101c02f800700b203a40988221013a062c0f78225040a11b4274907b10121d543ad8ebb254a075c3e58ecd00fe003c09783150b42086422a843320ba4bda10ccb691436286410c8fcc840b02742ca9375040908960f78221080e20245c4418b8b2a0884203818b094508664d993468263004c0748001037e001c02c89ff013a044c6dc8db70262102411181951b8217ec6de41318b2a11b402f81311b66017c0e5c97b0b4636f2098cb93173a46044a0411387720f8c6bd8d7d16de2a0423684e90056008c4ea8d09268e0e342ca919f1afe06f46d840e9802606fc0038059080e03a4110809d022607bc30288091715044e10c8b6c81d3000400981bf000e01641f185d11b6e02740f180e908120ebc8f589271b7211b40988b7f1b7600ac0e08a4110b2044c3a5413196de00ac01189d51a120e340338427091903a607481cb08da13a40988db309d2101c223822523e217945cd422588da1eac3d787570fa6432c2618db10dc21b8c6e085110d9248f2098c4071ada2dbc6bb83cb026247c42f0834083972e6470b8d7d257e38c2074d17101d211b40e582251c3617e470c4225880e017c70889a70f62168c3a98e3714822e720e5cd6d1afe0c7c6bb40e9973235f415b8e3080b303a402c809d039616549ba85ff1679072e02c8595087e30e402c809d1662017c61e85a312f630cc20481cb044714447b5405981d210fc04e805926ea078c02c85d1105630e423684e9044614446e083ff0dc630cc1d789270dca259a111cc3b12ba0ebc95f8c3281d3302c111859501d2302a111c6051ad9001e00983e30a0e102c7b48006839717ec6e0418ba1da2022003c013013a06fc0f18223000e062c0e5822526ea141c15a8dbb03820a3c6d94225813a09043028b8a839702740e58b6c8317062c11293750316089425d8dbb056f009c20381c10bf24c4c4c68101020a04bc27c42b5a57e36ea112c09d044a18142ff8bd0844b02745cd85f91739062e04e8d6d0946008c25985f91afd001e04e8507000e062c1129375013a078c0038507031608944158c3b257e30cc147c3af11b6096e4ae84f71b810896205809d0a0e0f8c59882251666090e1d78424844b1cdc59d418b83c6302c596923108ae0ebc46d895d09ee306a003c09d000e062c9ba8c3b0bf230f20c5c09d00b32cc43028b3a800f302c5968c171faa1d9c259800700b2062a111c001087e088c11293751b6d08965cb86051781088e6bd8b770433008c2594205972e17fc5e141f981b22b020e3c53f088217d20dfc09f002504c620391f1088e4b0208acb3b18ee31bc99a8c5080b311c423683a91829004e0d180cb0026000c144907b0eaa3aec7ea80f28027032c201823d13fe068c00981bf00b2065413c4059847a)) (q (ReplayFast.packedGroup 6 0xcea002c32102fa18f420883b127124a6c40587a70052110c2ab800501fe1274202818103ee05e4404821d040505e60e681ab08da13a40bc907a830307141b381b508da13a49a4817984421d52098c00f093a0184098817903020f8c1d7922b030a0bd430a8ea0830b18545e74181855e0bd418e41799c620c141f183af2456053e3068dc08263003c24e8061029e04c40bc82f50c2a380a0bcc615172104c60bc84e908da053c0988411075e4e241f18061001e27fc6e081810056008c4ea819b1b6218346958067049646dc21c8441087e0e3c20f818a8303053c0078dc113fe05e4098849d00c246dc21984ed0f8a1f34952875f16ba447402c8b6e82f304c40a7800f00c205e40c08f530eaa3aec8c882f51bde10441d793890a1a061468e4181875e12742088225170d05e61d784111b8208943068e2a829f04c41f183af245504c600780e5893a3dca030c00f01961034072822300c230e430a8c7480c3032c072809d01fe103403082230f061934007846d026245f430a8c571682306c3f58e1081ff155c0f740e5984e30a4030846d0196039407f800f081a13a43088131880a017c5988c331f0208642248e1081ff027406540e580c2032c1f1840d001e0ebc915809d165e039430a83e3245630ba072c48918763704620867501fe078c0728965243a258a07fc3e3244e449c07f89e30a8a04c2030c0cb081a01841dc82251849018661380cb013a01840a78c2501960f8c206850d02f23ec421e811f12e2353c0c0939906d90616409812c82f3032c286840d001e06140f18fb1087a047c09d88b503020cfc129817903ca23920c2c077018e076c10b81851e0d053e1f183af23ea48ac0a7419f8d063b848ad414f98da183463340e5838620aa030c40d166e27ec4fc850d025a2cac03081a51665018620683af0449003e04f800f01ca0184142823d13fe075423684e904c206f41f79245056e03e63aa87a90bca0a1a030c285001e039423684e904c200ac01189d5037a0fbc07c8061056e1d543ac87a91e7a179442382130382087a07cc0e509d211b40078261037a0fbc015802313aa03e4092c2f70566018416c40f988220394274846d001e09840de83ef080a08f44ff80a504961dec092841d056e20243aa821d1d763cfc196812f1f9a0f6c24185f1033e157407c4125857e3c7c141820127120cf41c3913681f344247a88f3281cb027c070800f047a27fc1f480f901ca026c0a7878d1f6210f408f8155059e14942c78587067e04940fe934915821d7406c86770e5a354428781e1096e1a942dc83c31012087479f8fa505ad08a62f287ab0f621d5c3a987670895053e11483f7063a3ec40aa85390a520b1c7c28c0d09ce25c207cc23d13fe0984022829f02aa03e41d082af0f1a047c15983bf057a06e207cc29f008a03e41948f9a81f3101403b867105560a9433583f505220e8c0a7843d026619d44a1894508b603e2194c23d13fe0ca417b9191023e1d8c15e840f8eae4d246b64329847a27fc159811f057a0b6434782b6857b10f47d883e91f5a14c47c284b706520fbc15e81ff217e2b0406c8f14853f08f44ff837d0a1e49440aa840f053e0abc78382b30371103e17b82b3081d0a7e8c8829f0ec60fbc3ab81db056d103e78382d8825b0fa40339115081e16b4096444f8b424d92225d34d10ed11263d785a10fa6195426140378d4a1ab401b4445823a450a172c11d05c910fe88491b688771dfc9a442f580463d4c0e182f4886f16bc18a40fd881a03f2042c7a9240a465c1ed8084884f2654465846113310ed6206932f22390e962068557076a0e942f69169201d09f601186ad04f9107e28d848c8837036421984650855103e033847b07c1101e0008b8e8353134c0d4425784ae2e8a201c01103420ebc2ca81c70b4e10348b983e71f6210f42968f85095e1b1c1d4424d90aa093443443e5884600421eac015003615e2197c01107ce169c339832f0b890f4e1f38aaa852b0a548b185b28797004420685a70bda0f9c2e2873f0e72161c16589de878b40441f043a984a60024891436d86da094a135c26b04da059c19a436d8d6607841508efc8683184430d8bd6867f113c95b8d50858b07dc06540c381860b149164329886e1afa105d13b041503f6376850501f90c7e354836c86130f442d785ad061103f638c931907b61ec407e84e0862b0f8c1dc9347260e0e3208ac5af065103b60008c2c810b16b47ae844301d901661f18115081a0ebc8db8059271210e4042430187c610341d791b727120e3c2208439211e33040f742df93fe0752003c409076a4e2400342d183620ab215bc41d10ed0ad61ab8193069e0ace9a48f7914810a3e000825c84e302745c4423b9fee3f9211bcc27184241845fa42258a1a0f94212400180020264112823d046e000409192c70895048e09180f2846f000404c843500020264112c16b000301dc0004221880a09c210cc381047508163c291d6831f00440c742039e7e4d6a02cc63700b107be1d7848683c30f6c25e41158c5e04520ebc48f273d074e248907c83970acc00841a18fba00420ceced90021062e9c481e0825b10ec9be407187d6166a02cc6311381003e04f80ca800300042e88059001e19340c5807108e604b43cd819d0342008c7ea83010eca1eb46fb81bf8bca37620d0cb83083e) (ReplayFast.packedGroup 6 0x18674d8a291ab901661f19210804f00140098623013e003c02f806100d2008c03d807d004e37bc7a9875b0f961d6479e87550f5207dc5608059004639ac6ac840122820e64082847108be46b2013c0271b8101f600280130c46003c02f806100d201ec04f82f5029d01ee011802b013e03f403d81f71ea60bd456087590eb6396469d8f3d0f960d8c2bb81cf1c8101ee0118d251c2a00dc51487590eb601e679e87cb01d501a60098005013a017c04f806900f2185404e8069172101e66e0860d173501a604e80fd170501860308013013e185460e4061985e0014009805f01fa308202fc00500260f8c2838415048501668018d1c804f34ac0348e2a802701dc0788013001e0d5c0138b0107e60f5c0028415013607541ce83970046045401a86230eaa01ea013c01307ae00141cf802700060dac1ce81c30056008c423874d0eae003c1ab8a2900fd009e009839f07ae00140078357004e026c1ce40278056008c31182dd020a28a4989909f0eb21d6c1cd81b71e7a1f2c02480d90aee0b9435283ef266e0c7a009c07701e2004c00282610196083c311805900c21d5402c802b047a0b7c4ff841500be0454013803508e20fd2030c023269201ac5148121248a0b6202fc023058628a43ac875b1e7a1f2c02490030aee23a40ee4059841e038201ac085240a14e4184402788020e0402f87910b424812009c077024601140508123001e032c0118027002601e400281230056003c02c80cb0026009c0118415056600d41f7812103fe125c070875d0eaa1d643ad872d1e7a1f2c13e83630b42481416140358056008c092806107e20ad47ec80350c5a49a202cc00f0246032c01180270026016403cc34f053a0bdc034c1050d4e13dc12c4059824600ac00780cb0026009c011805907de04840ff849701c22b043ae87590eb61ab43968f3d0f9609f42bb83c7059a13dc4f84059824600ac002800f0196004c15980270046049402c8061945204143ac875b213e3cf43e581b70092400c06c82e5035d01661f882b501b600d2013c123001e0014013933706fa05c432788b300460fbc09086dd092e16bc23f87550fe21f9475d8078804f048c00288b3001e4cdc352850906fa49440928027056a107415b8ac10eb61f2c2bb4035847a27fc1ba82011fb204741418e450d2e1b547e184412255009e99b837d02e2193c342829324121bb4284912d116608f44ff82010d720b9c05c833108fa20b2009c6230009003e1078005800a37e400983e3081a003c0158005004e03fc1dc864d22ba089404f84e7006a1014015805f00b2111c2f287af0f621f4c3a9876720a20874030846d0986113c4bd40619c5a47046cf40599c363634882903c806b314c60b8f571879009e2028013001e00140138035013e01640aa80611cce2c7458c8e3709721792030c0231bb617940c687ab0f6203643ab87c70ea61d9c3f78a4120a20cb44ff8e2d1afe087409784e9210e0c0c43b831100d5016602c8d55034a399a02cc023080a016470d8d3d0386424a02cc5e5034a1ec469687530fdd00d60028c2a804f004c1f1800f005600141d7922b013e009c01191f5006a2c6c74989d51aaa01641804035a3ea008c04f83e3075e48ac015803500c22754696861b1ab901860308ab50601018655a8058806b38b430d8e9a804f31dc63f861b1879004e0028376801f0014007809d1719003e0028075073900160078061000a00d400980c70056009c32680691ea61d6479e91c11ad501a6013864d13fe2b4470b8d7d086e0ed2013c233060a10040fb8f5310121d6479e82471f19004e01a800500c2003c202802700d207dc7a988090eaa087475d87a923220cb42f2812f00fa10341f183b9084a08942738dd508da06f468b8f3f153e004c6e1407d804e01840078005006a01a407c8f5280d301142b689ff00d210341f183b90c9a088c8ae82251b82058c08993490eaa1d6c75d87a90f9646442f28e151a4a494c2764069880a07c41ae83610451009e01a800500c2003c08781f700fa10341f183b904464574112809d09ce009c5c3846d037a04a408b806f00d21d6c5b587cb1e8904a61dc83e322ba056404e8a0114062e04009c0130629009e3268b731752282c5068bb1004e11b40de86a702522e8203ec00f00f9043e4ff810f081a0f8c1dc864d044645741128dc1013a139c5cb8a07022611b40b686a7004e36c4094c315236a092c08b410f8006071201ac061001e00d46dc810f05ea37da087c00f006a031e1388003063900d60028061006a031c7a982f50eaa1ea40df40c7801e01840028035018e043c04e8b8a821f184401a40e5970606945ad40c7800603cc7a982f50eaa46cc1094035800a018400780e5026200ac011803508da13a44ea81bd1b62043c70c8ad31a561794063840f0f55043e274846d037a36c4011802b13aa0acc0a784e908da14441bc9251021e031c6bb818d130e03641a6410f9a4a06344c3811d23d9031e4ff8067021e02943c290870e663c7c3bd8faf06be0c2c29881a7040900d64ff80c715a638ac01a8238818f0acc09480c7029d04a615980231c2a35ec0d285e5031a34a43d580d90eae421c0bd40c78a2210344ff8077018e04b409481c8826309040724035881a1434096400580c2003c208813101fe0ec40be93890c7a00141828615006a))) (q (q (ReplayFast.packedGroup 6 0x103403b801d0b9e027c00785a7002210342e781a1075e0f9c2e2853f052a1a1200ec01107ce169c2888595262d006e0028011081a169c03b8027007e027c0d085cf013a0ebc00e80510086011c02986730bea034c008840d013e06842e7809d00a617d433983dd0036169c1d78051041e3fbc1958439122602f2029c5430b820e1c0f1807d10b6058403088871b81011e2d38011081a173c0d083af00a20274023867300a6034c2fa40538342004404e80470ce6169c51e840d20a6173c1d78051013e014c7f7818303d20c9c19581e300b60a8c796843080b745cc02d816905a6135c0a082d080b745cc05780df01ce3d4489e82ba80a70684008809d0bea011e00883af0b4e10348b9818326f5010e00285a700221034013803f0b9e06841d78051003a0ea402180470ce6056c069807c80a318d4348930e808f001401f804302b600440d083af004e10341f385a720a644ec02380508087001400e8011081a00fc0d083af004e173c2d383a90ce607ac04e809f00ee010c033807b0bea221c18d80691f6205240f4832b185e0c8c04a81f9022d010e0028027003a0044206803f03420ebc2e785a7075219cc04e83e700ee414c89d81e10a3e011c02185f4808f0014008840d007e173c0d083af003a169c8298027075219cc04f86d309420d1c108401d800a0044206809f0b4e01dc0238027000a1ad436386c9002200fc0d083af013a103404f85a7003a04040ad8051033a414c033807d070e02ec3398211033206dc0298237213e03945c44053800a00440d083af013a10342d3806300e62e1a028c11111c2042c7c3401d804e001435a86c70d92004401f81a1075e027420685cf013e169c8b9807700a2006c00e806700f61d04377805f070e0c6c339805b042209d4034893b1252442429180530abe3ebc41d82c901ca13a40e1806300e719946ea406980d220c202fc01b0151014601380050d6a1b1c3648011007e06841d7809d081a169c8b9807720a6014402f8f870ea2060c03f910906f60dbc0b0807320cd01fe35a86c70b4e004420690530ea23e1c21486730d92027c3a086ef04560844039c5a7002210348b9922f045a099c0d9813701ed017e0028077004e00fc008809d0bea014600881a1075e169c20690530d6a1b248b98387030642cc21780a8807f009c0028011081a0f9c2d380770a0e144401f801b002a165404b904d071e4e8404f809d02ce057c0b1852d0b820ea40f1807f074e27fc7fe82a9052e1af4833403f80221444283850d081a0f9c2d39053227600fc0b3815f00a20e3c008840d07ce169c29a808880a307842d38011081a45cc1f3855d071e14fc2e08f0923ca3c5c7c391b6807f004428885070b4e103482981e10a1a0ebc1dc83a9007e0cbc36b930f0ace0a84891403f8b4e0044206850d0a0e144482983af07720ea433981e10a3e0eec1f3913b007e010e7f78f870ea20cac33181ad017a0334021403f80221444283840d075e169c1dc83a90be9009e00285a7002210348b983e700ee0c342e292f70a86014404f81a1013a0ebc1c38f7704a6002401383dd00fa216c257815b02c248943a1803e804f414c0c1869b0b7a1acc08880270e850146002801107ce169c2e2852d0a7e150c97b830d081a16c4283851100e60144108809704ca059c0af81630136017c129409b802a10341d381d90632225c44c88790d5e220a04bc3e500090146028800480e7001400883e70b4e17142a1830d013e084400285a7002210348b9850d0a0e144482983e70b8a4bdc044816702be46dc21c8433013e12741d7846b09ce150c18681eb04d64e8c103869b00e630bc04a91ad020a348204ace911aa62f1c91284050266008c4c6408984a600244c0408581320042007c00f051501fe1268061049e214203ec42b00fa228c234881880fb106c231881e80f70d442564069906a11744174063989a2ff40d28c6480bf1bec18d8891103e205c40a86af1041014e6d88053188a017a030c2510499017e0818d2880a7311461b403f891600fa028c09f0021011e37684ad02e100fe0448dc104a2246a01ac0530e261c2c4df402782c22382009cf1704da03da007c6c1002210342d387270d0a072c0d890f0800b001404c8377001e0264002400f804e0014031801307da0bbc007802b082a05ac01f81a305e60ecc14c8287238200d43a5403f8c2209e2013c00500c6004c1f682ef001e011420a8077019e0fbc013820b01c21ab401f811b05d6041c17983b300a2249493883be807f025c06783ed00c60bbc20a810d027a281424082b9109e4da476e82e3015613947e1909701a219ec14c91ba804f033c1f6841500c6011c7d6818321ae00fa009c005012e063c144861504d1003e002809501e5001600280130a0e188c02c802700be01a403d8023001e01847338d551d26100407e810508e228a475487550eb201f43ad406180fe003c034807b004600ac00980050a0e0164013805f0c46070c423874d0eae021407e861b00c1021669e8a291cb501fe007806900f6008c00980050a0e0164013805f0c46027c70d8d2d1c5a05d420080fd020a11c43aa87590eb6370403ec7a91e7a1f2c27b8399092901ee00980050a0e0164013805f013e31dc61e8c5301fa186c63f4069802600142838059013a009c02f809f173a2ebc5e880fd0681) (ReplayFast.packedGroup 6 0x1b5403083cf07a20e0c1c48fcb2212474c0518215016a265c4cd871b02d9028e9179155014617a490a40b582be059c030838300d200d4049801108821b5420b8623010e022c048802f042a0cdc090890080c300d40498011088210e42198065100e105c311808d01e6022c048802f00c2139c0b180d722123d7405a84cb071e01b42f640d782560fd41f88023011d02d61c38439088201a4049808b0122004401780650a6214a40bb82150cfe109a030c439088201a40328807006a487c11781451f16483c7a8910900c20e1c7cf81770cfe235a030c41700ca201c21c8441028a483c7ae83e1006a4424049801101160244046838f00da45540bc821500ca201c01a8145241e442421c84411eba0234049806d0a46007c8aa8f8b243e08bc7a8806900221b5420b8623010e02440bd80d7214e11141f780b50b2e481c03040b5816a41bc020417b811a024c0328807006a0514907910900da10e42208f5d082e134c2f64179871e1fdc0d488b680db15742a983be80d301944038035028a022c0488093002200bc90f822f1f16023420b87e50a121bb41e7847d241e137c7a89159042e01b4071910902ee0e3c91f80690e7105de1c3851b0a32035447e40e38726425c7cf80bd83c608fc4a4894d08ca230a036c85f01c61b72034c3db0b1606a41df406180c20574165833906fd0186020833307dd00d601a847f0de63fe40af81630faa18e4318863700ca18a478d80930022487c1178f8b0ede00fc36d8ee9048900d623f86f31ff2057c0b3816309ce024c0a2808d0c7218c431b80650c523c6c079841709ca0bbc3ea85af0c6a022c0488011005e487c1178f8b08660e241c1876f00d219fc2f6930f089a429c05980bd05a6007c0f1817500c200d41d54061804601b43ad87cb00c20d2466882cc81670a04059912e80d308bc032888d1e5a034414b80d5017a0bf40b981890b3d00be017806882eb05dc0cb41718e0201820b6c1dd075606bc80f8dc082d70d641b3903f032505a604980ae809b0ff40264087a42e0b9c1aa808682c30f2499f834a82b7026402d415581ca193402d414f83ee039a017c02f051105267b881de8003000495541418002191209ec001136904de0008a5a8267000464b413180022d4a096c00119b904a60008ccc824b0004663412380022d1a08dc00119bd045e0008cd4822b000464a41138002321a088c0011915043e0008c90821b0004647410b8002332a083c00114c1040e0008cd68203000464d40ff8002324a07ec00119d903e60008cf281ef00045ef40f58002333a078c0011a0d03b60008cbc81d7000466940e7800232b2072c001197103860008cb081bf000466c40db80023322069c001196d033e0008cf4819b000467b40c78002330a05dc00119b502e60008ce0815f00045a240ab800233fa054c00116a102860008d008137000464f40978002328a04ac0011a0902260008cba810b0004652407f8002296203ec00114b901de0008a6680e7000452b40718002297a001c001000501a60a582c507ad018e03188cf134a119c4cf406380c6233423089a280c7116c22c88d280c3061c008805f073e1854160405f8c3618341b5405b8002098a02ac0010022000a026c447258209da025c0011969010e1f383b9009900fe05f80c50146498200ec01d274500ae008850d080500960008cfc801b04249a1400384c60244001400b892e3b7c2a64003801600fc12e800300560bcc17640038006002e12e84350511000e005803f01c2097400180f307de003414483470866008c1f7810903e621dc11d87550f520d1c1f58065050e0bcc1d9828500aa47a2006c06508263dc413783eb0a860d1c0e38433087241a4829846b051204240f988770eb61f2c806849880170fbc0018043062e0da4183816f0016022c1ec400b8376432c3ac8f3d1f1a08d43ad87cb0eaa3ae43ae8775021207b4012819507f63dec76d80d9001a002c0bf8273252e0b6c23880f50aed010e015803f8116032a015c0030056068c14480f3203e0a1a015c1950512181413c402780ca047c7d8878d20ae0efc2099034803b10e47be401b8b4e45cc038401380263f32002c3ef03f607d40da40018002001400d8027007e165400e802b0046016c021923100961d343ab907b1ae1016e01f801d0036009c2ca80050002010c02f800500b600046ee405f957a380417685a52045016e00d80270b2a0f9c00283af081246dc493838f087214b4153804d08a1010e0008005008636fa01fc027000a000404c8c2c803700fc00d8001000a381200dc02707c6016c1dc801b009b141c4f9401b804e016c32683b900360014000801d0056027c0308325268e3df429c852908660c6c02f8f530eaa3aec3d4804d025e018c00280012322179469f8aed15de03ba02fc005000238d4717805f1c3a111c274851113a1018e81f8da680c319341dc800500021024111938923ea46dc9a38433088214a402f8f530eaa3aec03086151d490186002800123220cb40978615164e03bc6af405f800a000471a8d811b8238bc9a48edf09d9016e00e801b008600140008e01000a000417a8dbe8087027c013401d80860072026c00500020cb48628e62808f1ae40264043813a009a01fc0050002026412e4027800a0a3a00ec005080d006e0768005800a0214002801b0022)) (q (ReplayFast.packedGroup 6 0x1140038053008e21da029c00b019a016c1f187550f52179409683af236e0c8491580250c360252014c0350042001c073800b00b610341f18f530eaa1d643d48f3d0c2200a4029922b04460ebc05d405380b6014c8db83210c2a0282014c05b1f1a17940dd80290c9a033a029c61501710126235846d08e20f84033810c808f053c0444043826e01f431f404191ca070c06d80c713de370201bc25703c500d604e805a801b012c003c037007203b42ff80ed08da00e42d1815b01ee0084011805d0912000c01a8a9709d2086400680c71b620104326810103fa46dc0038433011e044a020c5f9021500e60768039006a039c30280e48073122401c800280771a940f589e7092500e62ca8088806f002c06940358912027c001402980160212013c1d105cd00860b480f28033009c02d400b804200640188021013a00640b48029006a00dc0058ed501d9002e01b80190042002c021809d02d200b401a903f02aa35b201bc01901c20084205850700160ebc8904035804202740058169007600640218507006a042c01b80c726a60ebc08081e311b6070412d4037803200ec010800b0086042c01480f5013a05a401a8f270f561d5c01192bf1d8e01ac08081b70212150c2f74029804202740058169004600ec00c804307c6141c01a81a10b06169c1d780290216031c089802d14521d643ad8f3d0f96420402481010aee150c80640298042002c28381a1075e169c2c1809d02d2008c00c8043006a00a437686430bce0f2c0eb81410bea1a942a4806b08661d543ad87a90f9612641e0847123860442014c019006a00840058043013a05a42c1850703420ebc01480372046186c05c4037804200ec005804307c6169c98b809d0a0e0684205917303d62bac47d867300a64dea014c02301760284087802d09ee11c481f819b1ada07a4075400b8042141c0148059007600d400c8623001604140898057021d002e01080290c460104283805907c6027401d80350032011c09181130046002c8ae8037075e28a406387590eb600b403c400b8046042c6e084f70cea002c6d892270071011e02080210052141c02c809d0032011c0118060808f010401080290a0e016404e8019008e018630880a8808f01040fb803500de1d6c3e587591e7a008401486230a0e01641f1801900ae043c80180a122ba0ebc05d802d1f1a0d8c02481b7246203ac2bb8283023a0de402386a52432092202bc61100830084283802900b200d41f1809d00760064094813100820094011806b0eb23cf43f7812d075e2b0c04a819f13ad010601a8019020a188c07f40298052010401d80210a0e00d400c805701ea3d4c3ac875b1e7a1f2c311811500c2045c80180f10fea02ac0e18f7b0ed20364097915880c300d401d801901ea3d4c3ad87cb0eb23cf40108471020a1ab424c843300460d8c01691b70235015e020862300420f8c28380e90bfe00d402e803b0042006408980c708e243dc8c0810b0f8a1fd44b740418042027400c80ae8077027c0104039823a24aa01ac019041e012a018c09901ed00a600c80888043016c00cc093041e000c045804107c60f3c7e580210072006401880290a7a197c1d985588053010401883e3076600a2018c3cf004200e401e8017028a1f3c8f9816302be3cb405f402980820f8c048808d006a03cc1e787d5004200f40b683eb042a00bc7e58623007200ec0148017055a3d4422283ef02421b6c0b586a909ee24240af89a8803301041f5809107c600bc04680f3079e3f2c3ea83d1004200e401d803d0032005c018805700d20fac1568f51050211140608217071205d2020c09301960234010803d05fe024c00880411f96024420b802f00ca0f842d680610faa03cc01483b3061214f40b68289207e18541cd406181e60efc1c6910900af27fc1ef83cd20460fe2020c3db05fe008401d803d00320244046804113fe0d6c030805680d305c40b640418082032a030c47d07b601b2020c08d006a03cc008847d07b60bfc010803d0032018402083f106a60d5c104864b00da0d3a030c01108fa0f6c31182d505860b741fa864b00da0bda020c08d01e6008c010802914521d6479e91b1002211f41ed82ff00420064046804107e62c04036839e80830234079802314521d6c3e5847d07b60bfc0108019028a01040308069010201b480183bc8103400c1d1406d9f3e0e4c1c7910900da148a034c50921e90186010803b007a023402bc7f71dfa02045914041804200e401e8452806b03242818065053611d40108039007a05141f484531e5a18b402b87ff095d00860a28065243e008423a88df07d2097a010c035011602440498011005e487c1178f8b082e01943118087100e01a4030802102c6059c0af80c52092010410a80a3007e0fbc09086db05e20bec2338902814719c40314041818a00bc53e82830ce2085c031402180c201a40328807028a00d420b8623010e022c0488093002200bc90f822f1f1602349078f51004229f40ae811d07de085c36d80b120920102010d20f002200bc117841700ca0854051802107260f3c26e80a701a21e9c05e40a7802200bc060904901610086403838521aa038c053802081470e341c883cf17fe435426e85e90042035421688fc80c301a403288070126051404680f3006a022c0488011005e487c20b84410872) (q (ReplayFast.packedGroup 6 0xbc03a8021000a000400b8061004a001c174811d001a010401e8f51007e11041c183870016009c01580a5010a421c94b844500d61574038801b24120c4c461894712a2253c4a9800f127a037414687a30685002e0028001002e018400a80110006003401e80411ea2001c08e803f087200941c1844100a23d7402480750016006403980811f0e1a6c009837906e608343ed8513006a1e1403d807102c1004e19b83350506006a006c007023a009400b806100460044001804900160014000807d00f2016c03b89f50052054c025803f04fe007a003c01700c2008c00a80110006012400c802f00ea002c002800107de00ec006807d00f2016c02b8077009a0eb4090815305c20be44608905002627d402580070039004e030800b009e0a04025400d87de005400c802f00160044009807f0242003402f807a801b01d4010800b069e0e7c15786ad0019009600b8061002a00440018019005e002c002800100ca0174029878700ce01f43878173008217a402c807b00761c041c580b6803f110421c83831eba009c040833480330154008c011002f0014143401180ea01840028001001e002c00c807a800b001400180150026005c03a8021001600dc00888770eaa1ea42f283b6802f00440174013802a032a002c00500ea1ada002c025002a01d4010802d072a010c018801301061e3408f807500160efc19f800480270084095843b008900163c68fb10b1e14e429485b1087a0fa400a811f1f0a12dc4b8904700261afc01c80050186005c00f806300d205940194031808600947d88015023e01d4010800b072a00c40a681570322192c2ff8d6d02de14a429c8049067e01ba021c02500ea010c0a6815700320e6a021c43d00ea0e5409a8075004200b400580471eae0dc2012c01500860644012800b068a01d44738020808701d4010802d00860154023903f0735021601580ee808701d4010800b008600c40a881b8808701d4010911d0eaa1d643d48f3d25f201d4010800b0bca010a035c06b0069001e00380b2804f001c013400182920002007c00f02e1017e007805e805f003c0174005801e0012040c007078901fe854800080fb04fc000404f800e013a03dc00f023101e6187800080ef12ac00040738f3e0002038c00f047d01be003827a80db2234000406b800e444a034c0070159019e003812680cb289c000406184de000202ed1a10001016e79c800080b3001c4064057a3b20002029d1d30001014600390be809b4014000404b8f120002024c4190001011e007836a808b003c1ad4043801e0c12020c231000100f611780008077003c10b4039801e086a01bc00f051100d600781e68063003c0da402b82720002014c14300010096007814a804700f4000401d801e078c00e846508be25a200ec00f0042248427492248037003c10a401581160002009c4a70d2e3e7c1c9400f81220002006c4e908da008c1b2400981260002003c0650003016c0128595000e000402d878d084604ec0128fb10a5a016c79d80ed0016008404181c7001a1aec36385bb0012003c23584771f0a010c1ff8076801f1e34012805b07ce10841f0400987ba25c2000c007001a0e54012815b01ee016c1f3840d0b4e45cc0e38f3b1f6210f480d852d01063e141f0800f07a613fc8508001006e1704004886a801f0094041802a801300942d3805b001a0e540ad80f707a60a6c85085e700021704145886f10a2160415840078012001c0258045006a004c012815b01ee0034010802d038e016c20685a722e60e541f384230016012400a82ed0a86176c2e281eb00f6003c02886d920461d0406d86e109d2013200ac0250b4e016c206800d072a056c07b801503d604f418686730d920ea200ac00d02b603dc811902d0201001e004805b013a0034012815b01ee016c1f38021000e03b476a807f00e6049495f8227012d002601280fd0b6200e401280fd001a0e5402d83e7081a169c00483bb004200b40058049019e13a42f2804d0f561b843e382532571002601285a700b6103407e8071020e00341ca815b01ee0f9c0d0838f003a006c12a8009021e1ba4379869b130204140ce815f07a9003600a800d01c9005607080250052169c02d83a5241a00540e9402981c200a4006805b004a027400380ed01fa4e14288809f01f218240924029801a0384012805b0a1a4e14072400d80b6014c02d800d0052040c1d78045024a009402d83e72456186c07c4029804a00342d3805b081a0f9c01a80210016012400983af01be13a4014809f018d00a6012815b01ee00a4292854301f6026a014c02502b603dc2d3805b07ce17d433985c5086600ea009c05b081a00942d39173038e15b40ad80f707ce41341c7809f034248ac29681e302be05649138923020a00a401880a5002500c630d81328053009402d840d152e006c089400d81da011401485d1093a0032014c05b013e047c02d850d001615b401281c72036051c8fa8f3b087a0cfc33f81e300820082012c05b005247d4023812d064a009479d80210062002c04f80cd025217947f687ee808f016c023809f01cd014e8fa80e0808f00a402d91f5064a011c30880ba808f00c402d80291e7600847a987550f520c942f2864b0016033a018c03100b500a6025805b006200a4022c09f00b500a602d8029013a0082014c0290252) (ReplayFast.packedGroup 0 0x9000a0a1c000806d00063d6c000c0150022000c02485d10032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31755 : (runProg 6 (evenMask 217) (s31755,get4 s31755 0) p31755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h74 h80 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1132,(R (R Z5978 u21 21) u85 85),Z1132,Z1132⟩,⟨(R u37 Z1971 37),Z6928,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2864 56),(R (R Z7628 u21 21) u85 85),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u72 Z332 72),Z4506,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u74 Z1347 74),Z6356,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2317 101),Z7036,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3100,Z7812,Z3100,Z3100⟩⟩,⟨⟨Z671,(R Z5092 u36 36),Z671,Z671⟩,⟨Z1512,Z6618,Z1512,Z1512⟩,⟨Z2464,Z7169,Z2464,Z2464⟩,Z3264⟩,⟨⟨Z905,Z5417,Z905,Z905⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6807 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2665 56),Z7510,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3539⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4114,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1158,Z6030,Z1158,Z1158⟩,⟨(R u72 Z2044 72),(R (R Z6962 u21 21) u85 85),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u56 Z2881 56),Z7662,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u72 Z402 72),Z4598,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u91 Z1387 91),(R (R Z6416 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2361,Z7087,Z2361,Z2361⟩,⟨(R u121 Z3150 121),Z7845,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z711 80),Z5146,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1536,Z6696,Z1536,Z1536⟩,⟨(R u121 Z2532 121),(R (R Z7331 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u27 Z954 27),Z5474,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1801,Z6830,Z1801,Z1801⟩,⟨Z2700,Z7555,Z2700,Z2700⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4202,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,Z6093,Z1203,Z1203⟩,⟨(R u98 (R u74 Z2163 74) 98),Z6981,(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,⟨Z2946,Z7701,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4906,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1421 91),Z6452,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z7107,Z2401,Z2401⟩,Z3195⟩,⟨⟨(R u80 Z757 80),(R Z5276 u36 36),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1558 27),Z6730,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2585,Z7371,Z2585,Z2585⟩,(R Z3315 u120 120)⟩,⟨⟨Z1005,(R Z5716 u36 36),Z1005,Z1005⟩,⟨(R u37 Z1879 37),Z6870,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2797,(R (R Z7577 u21 21) u85 85),Z2797,Z2797⟩,Z3692⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4290,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1249 u120 120),Z6156,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2233 44),Z7014,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2982 121),Z7788,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z593 74),Z5022,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1494 u85 85),Z6572,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2432,Z7144,Z2432,Z2432⟩,Z3211⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5377 u36 36),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1621,Z6771,Z1621,Z1621⟩,⟨Z2639,(R (R Z7489 u21 21) u85 85),Z2639,Z2639⟩,Z3382⟩,⟨⟨Z1037,(R Z5782 u36 36),Z1037,Z1037⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6889,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2821,(R (R Z7606 u21 21) u85 85),Z2821,Z2821⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1138,Z5986,Z1138,Z1138⟩,⟨(R u101 Z1985 101),(R (R Z6946 u21 21) u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u56 Z2868 56),(R (R Z7632 u21 21) u85 85),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u72 Z380 72),Z4530,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1355,Z6380,Z1355,Z1355⟩,⟨Z2329,Z7057,Z2329,Z2329⟩,⟨(R u57 Z3106 57),Z7817,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z691,Z5100,Z691,Z691⟩,⟨Z1516,Z6656,Z1516,Z1516⟩,⟨(R u80 Z2471 80),Z7308,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3268⟩,⟨⟨Z911,Z5441,Z911,Z911⟩,⟨(R u98 Z1755 98),(R (R Z6813 u21 21) u85 85),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2677,Z7520,Z2677,Z2677⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,⟨Z1181,(R (R Z6052 u21 21) u85 85),Z1181,Z1181⟩,⟨(R u121 Z2096 121),(R (R Z6967 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2931 121),Z7673,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4650,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1391 91),(R (R Z6420 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2368,Z7093,Z2368,Z2368⟩,⟨Z3174,Z7850,Z3174,Z3174⟩⟩,⟨⟨(R u74 Z715 74),Z5163,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1543,Z6713,Z1543,Z1543⟩,⟨(R u98 Z2570 98),Z7337,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3293⟩,⟨⟨(R u91 Z971 91),Z5492,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1814 u97 97),Z6850,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u101 Z2732 101),Z7560,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4230,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u56 Z1210 56),Z6099,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2179 44),Z6990,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2950 57),Z7728,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4955,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),Z6463,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2409,Z7113,Z2409,Z2409⟩,Z3199⟩,⟨⟨Z764,Z5318,Z764,Z764⟩,⟨(R u27 Z1570 27),Z6739,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,Z7375,Z2594,Z2594⟩,Z3341⟩,⟨⟨Z1018,Z5750,Z1018,Z1018⟩,⟨(R u37 Z1886 37),Z6874,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R Z2802 u120 120),(R (R Z7583 u21 21) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3745⟩⟩,⟨⟨⟨Z247,Z4326,Z247,Z247⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6237,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2242 44),Z7024,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7792,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z605 74),Z5039,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1500,Z6588,Z1500,Z1500⟩,⟨(R u44 Z2436 44),Z7151,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3239⟩,⟨⟨(R u80 Z826 80),Z5382,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1631 u16 16),Z6776,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2645,(R (R Z7495 u21 21) u85 85),Z2645,Z2645⟩,Z3441⟩,⟨⟨Z1041,Z5789,Z1041,Z1041⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6896,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2850,(R (R Z7610 u21 21) u85 85),Z2850,Z2850⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4050,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1142 u85 85),Z6000,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1996 101),Z6951,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2872 56),Z7640,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4558 u36 36),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u91 Z1378 91),Z6395,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,Z7064,Z2348,Z2348⟩,⟨(R u121 Z3132 121),Z7836,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z701 80),Z5125,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1520,Z6673,Z1520,Z1520⟩,⟨(R u80 Z2481 80),Z7318,(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R u56 Z3272 56)⟩,⟨⟨Z924,Z5457,Z924,Z924⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R (R Z6817 u21 21) u85 85),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2688,Z7538,Z2688,Z2688⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4162,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1194,Z6068,Z1194,Z1194⟩,⟨(R Z2112 u97 97),Z6971,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2935 121),Z7678,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4674,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1396 27),(R (R Z6435 u21 21) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2377,(R (R Z7098 u21 21) u85 85),Z2377,Z2377⟩,Z3181⟩,⟨⟨Z735,Z5178,Z735,Z735⟩,⟨Z1547,Z6719,Z1547,Z1547⟩,⟨(R u98 Z2577 98),Z7344,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3300⟩,⟨⟨(R u91 Z980 91),(R Z5550 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1847 98),Z6855,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2753,(R (R Z7567 u21 21) u85 85),Z2753,Z2753⟩,Z3651⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4254,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u56 Z1219 56),Z6136,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2219 u108 108),Z7005,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2974 121),Z7773,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4959,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),Z6476,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2416,Z7119,Z2416,Z2416⟩,Z3203⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5322,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u91 Z1586 91),Z6744,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2616,Z7385,Z2616,Z2616⟩,Z3357⟩,⟨⟨Z1026,(R Z5761 u36 36),Z1026,Z1026⟩,⟨(R u101 Z1892 101),Z6878,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,(R (R Z7587 u21 21) u85 85),Z2806,Z2806⟩,Z3752⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4398,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6261,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),Z7028,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7804,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z622,Z5077,Z622,Z622⟩,⟨Z1504,Z6600,Z1504,Z1504⟩,⟨(R u44 Z2441 44),Z7161,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3247⟩,⟨⟨(R u65 Z872 65),Z5394,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1643,Z6795,Z1643,Z1643⟩,⟨Z2649,(R (R Z7499 u21 21) u85 85),Z2649,Z2649⟩,Z3489⟩,⟨⟨Z1108,Z5851,Z1108,Z1108⟩,⟨(R u101 Z1940 101),Z6900,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2855 u120 120),(R (R Z7620 u21 21) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1146 u85 85),Z6018,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z2000 101),Z6957,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2876 56),Z7656,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4582 u36 36),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1382 91),(R (R Z6404 u21 21) u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2354 u38 38),(R (R Z7082 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3142 121),Z7840,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z706,Z5136,Z706,Z706⟩,⟨Z1531,Z6689,Z1531,Z1531⟩,⟨(R u121 Z2516 121),(R (R Z7324 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3277⟩,⟨⟨(R Z933 u66 66),(R Z5470 u36 36),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1787 u36 36),Z6824,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2696 u120 120),Z7544,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4186,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u85 85),Z6080,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u98 (R u74 Z2152 74) 98),Z6977,(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,⟨(R u121 Z2941 121),Z7683,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4722,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1401 27),(R (R Z6441 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2381,(R (R Z7103 u21 21) u85 85),Z2381,Z2381⟩,Z3188⟩,⟨⟨(R u80 Z752 80),Z5191,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1551,Z6726,Z1551,Z1551⟩,⟨(R u98 Z2581 98),Z7364,(R u98 Z2581 98),(R u98 Z2581 98)⟩,(R Z3311 u120 120)⟩,⟨⟨Z992,(R Z5616 u36 36),Z992,Z992⟩,⟨(R u98 Z1856 98),Z6860,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2778 u38 38),(R (R Z7573 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4275 u36 36),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u72 Z1235 72),Z6148,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2226 44),Z7010,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2978 121),Z7783,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z565,(R Z5014 u36 36),Z565,Z565⟩,⟨(R Z1469 u21 21),Z6486,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2427,Z7140,Z2427,Z2427⟩,Z3207⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5363 u36 36),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u91 Z1596 91),Z6765,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2627,Z7394,Z2627,Z2627⟩,Z3375⟩,⟨⟨Z1031,(R Z5773 u36 36),Z1031,Z1031⟩,⟨(R u101 Z1897 101),Z6883,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2811 56),(R (R Z7601 u21 21) u85 85),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3763⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4474 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1330 u10 10),Z6281,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2310 101),Z7032,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3089,Z7808,Z3089,Z3089⟩⟩,⟨⟨Z666,Z5085,Z666,Z666⟩,⟨Z1508,Z6608,Z1508,Z1508⟩,⟨Z2449,Z7165,Z2449,Z2449⟩,Z3259⟩,⟨⟨Z894,Z5403,Z894,Z894⟩,⟨(R u80 Z1648 80),Z6801,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2656,Z7504,Z2656,Z2656⟩,Z3510⟩,⟨⟨Z1112,Z5954,Z1112,Z1112⟩,⟨(R u37 Z1961 37),Z6923,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2860 56),(R (R Z7624 u21 21) u85 85),(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1134,(R (R Z5980 u21 21) u85 85),Z1134,Z1134⟩,⟨(R u37 Z1972 37),Z6929,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2865 56),(R (R Z7629 u21 21) u85 85),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u72 Z333 72),(R Z4514 u36 36),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u74 Z1350 74),Z6366,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u101 Z2320 101),Z7054,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3101 u108 108),Z7813,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z679,Z5093,Z679,Z679⟩,⟨Z1513,Z6620,Z1513,Z1513⟩,⟨(R u80 Z2465 80),Z7170,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3265⟩,⟨⟨Z906,Z5423,Z906,Z906⟩,⟨(R u98 Z1749 98),(R (R Z6809 u21 21) u85 85),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2671 u36 36),Z7513,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4122,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z6032,Z1167,Z1167⟩,⟨(R u72 Z2055 72),(R (R Z6963 u21 21) u85 85),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2915 57),Z7663,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4610,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1388 91),(R (R Z6417 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2362,Z7089,Z2362,Z2362⟩,⟨Z3155,Z7846,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z712 80),(R Z5154 u36 36),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1537,Z6698,Z1537,Z1537⟩,⟨(R Z2537 u97 97),Z7332,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3283⟩,⟨⟨(R u91 Z964 91),Z5478,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1811,Z6833,Z1811,Z1811⟩,⟨(R u37 Z2703 37),Z7556,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3616⟩⟩,⟨⟨⟨Z139,Z4206,Z139,Z139⟩,⟨(R u56 Z1205 56),Z6095,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2170,Z6983,Z2170,Z2170⟩,⟨(R u57 Z2947 57),Z7719,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4937,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1422 91),Z6458,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,Z7109,Z2403,Z2403⟩,Z3196⟩,⟨⟨(R u80 Z758 80),Z5282,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1559 27),Z6734,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2586 98),Z7372,(R u98 Z2586 98),(R u98 Z2586 98)⟩,(R Z3316 u120 120)⟩,⟨⟨Z1008,Z5735,Z1008,Z1008⟩,⟨(R u37 Z1880 37),Z6871,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2799,(R (R Z7579 u21 21) u85 85),Z2799,Z2799⟩,Z3696⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4302,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6160,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2235 44),Z7015,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7789,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z596 80),Z5026,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1495 u85 85),Z6584,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2433,Z7146,Z2433,Z2433⟩,Z3219⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z5379 u36 36),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1628,Z6773,Z1628,Z1628⟩,⟨Z2641,(R (R Z7490 u21 21) u85 85),Z2641,Z2641⟩,Z3384⟩,⟨⟨Z1038,(R Z5786 u36 36),Z1038,Z1038⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6892,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨Z2845,(R (R Z7607 u21 21) u85 85),Z2845,Z2845⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1139,Z5994,Z1139,Z1139⟩,⟨(R u101 Z1986 101),Z6947,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u56 Z2869 56),Z7634,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4542,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1363 27),Z6386,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2341,Z7059,Z2341,Z2341⟩,⟨(R u57 Z3110 57),Z7833,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z5104,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1517,Z6658,Z1517,Z1517⟩,⟨Z2475,Z7309,Z2475,Z2475⟩,(R u56 Z3269 56)⟩,⟨⟨Z914,Z5443,Z914,Z914⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z6814 u21 21) u85 85),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2681,Z7531,Z2681,Z2681⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4150 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1183,Z6054,Z1183,Z1183⟩,⟨(R u121 Z2102 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),Z7674,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4662,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1392 91),(R (R Z6430 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,Z7094,Z2371,Z2371⟩,⟨Z3177,Z7852,Z3177,Z3177⟩⟩,⟨⟨(R u74 Z716 74),Z5175,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1544,Z6715,Z1544,Z1544⟩,⟨Z2571,Z7339,Z2571,Z2571⟩,Z3294⟩,⟨⟨(R u91 Z973 91),Z5493,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1815 u97 97),Z6851,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u101 Z2734 101),Z7564,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4242,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1212,(R (R Z6118 u21 21) u85 85),Z1212,Z1212⟩,⟨Z2207,Z7001,Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z7770,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4956 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),Z6464,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2411,Z7114,Z2411,Z2411⟩,Z3200⟩,⟨⟨Z766,Z5319,Z766,Z766⟩,⟨(R u27 Z1571 27),Z6740,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2600,Z7376,Z2600,Z2600⟩,Z3351⟩,⟨⟨Z1019,Z5751,Z1019,Z1019⟩,⟨(R (R u37 Z1888 37) u38 38),Z6875,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2803 u120 120),(R (R Z7584 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4342,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6239,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z7025,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7793,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z608 80),Z5064,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1501,Z6590,Z1501,Z1501⟩,⟨Z2437,Z7158,Z2437,Z2437⟩,Z3240⟩,⟨⟨Z830,Z5383,Z830,Z830⟩,⟨(R Z1632 u16 16),Z6778,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2646,(R (R Z7496 u21 21) u85 85),Z2646,Z2646⟩,Z3443⟩,⟨⟨Z1095,Z5793,Z1095,Z1095⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6897,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2852,(R (R Z7611 u21 21) u85 85),Z2852,Z2852⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4058,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1143 u85 85),Z6006,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1997 101),Z6953,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 Z2873 56),Z7652,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4562 u36 36),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1379 91),Z6396,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2350 u38 38),Z7065,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3136 121),Z7837,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z702 74),Z5127,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1527,Z6674,Z1527,Z1527⟩,⟨(R Z2482 u108 108),(R (R Z7320 u21 21) u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R u56 Z3273 56)⟩,⟨⟨Z927,Z5462,Z927,Z927⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6820,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2689,Z7540,Z2689,Z2689⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4166,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u85 85),Z6070,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,Z6973,Z2117,Z2117⟩,⟨(R u121 Z2936 121),Z7679,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4682,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1398 27),(R (R Z6436 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2378,(R (R Z7099 u21 21) u85 85),Z2378,Z2378⟩,Z3184⟩,⟨⟨Z739,Z5180,Z739,Z739⟩,⟨Z1548,Z6722,Z1548,Z1548⟩,⟨Z2578,Z7350,Z2578,Z2578⟩,Z3302⟩,⟨⟨(R u91 Z982 91),Z5587,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1848 98),Z6857,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2762,(R (R Z7569 u21 21) u85 85),Z2762,Z2762⟩,Z3661⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4258,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u72 Z1230 72),Z6138,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2220 u108 108),Z7006,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2975 121),Z7774,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4963,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1446,Z6480,Z1446,Z1446⟩,⟨Z2420,Z7124,Z2420,Z2420⟩,Z3204⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5324,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u91 Z1590 91),Z6745,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2621,Z7387,Z2621,Z2621⟩,Z3359⟩,⟨⟨Z1028,(R Z5765 u36 36),Z1028,Z1028⟩,⟨(R u101 Z1893 101),Z6879,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2807 56),(R (R Z7597 u21 21) u85 85),(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3754⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4438,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1307,Z6262,Z1307,Z1307⟩,⟨(R u37 Z2291 37),Z7029,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,Z7805,Z3052,Z3052⟩⟩,⟨⟨Z640,(R Z5078 u36 36),Z640,Z640⟩,⟨Z1505,Z6605,Z1505,Z1505⟩,⟨Z2443,Z7162,Z2443,Z2443⟩,Z3251⟩,⟨⟨(R Z878 u85 85),Z5400,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u80 Z1644 80),Z6797,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2651,(R (R Z7500 u21 21) u85 85),Z2651,Z2651⟩,Z3491⟩,⟨⟨Z1109,Z5852,Z1109,Z1109⟩,⟨(R u101 Z1941 101),Z6918,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2856 u120 120),(R (R Z7621 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4094,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1147,Z6020,Z1147,Z1147⟩,⟨Z2009,Z6958,Z2009,Z2009⟩,⟨(R u56 Z2877 56),Z7657,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4586 u36 36),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u91 Z1383 91),(R (R Z6406 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2355 u38 38),Z7083,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3143 121),Z7841,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z5139,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1532,Z6690,Z1532,Z1532⟩,⟨(R u121 Z2523 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u56 Z3278 56)⟩,⟨⟨(R Z934 u66 66),(R Z5471 u36 36),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1788 u36 36),Z6825,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2697,Z7545,Z2697,Z2697⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4190,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1200 u85 85),Z6088,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u98 Z2160 98),Z6978,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2942 121),Z7684,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4726,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1402 27),(R (R Z6443 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,(R (R Z7104 u21 21) u85 85),Z2382,Z2382⟩,Z3192⟩,⟨⟨(R u80 Z753 80),Z5192,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1552,Z6727,Z1552,Z1552⟩,⟨Z2582,Z7366,Z2582,Z2582⟩,(R Z3312 u120 120)⟩,⟨⟨Z1001,Z5661,Z1001,Z1001⟩,⟨(R u98 Z1857 98),Z6861,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2784,(R (R Z7574 u21 21) u85 85),Z2784,Z2784⟩,Z3689⟩⟩,⟨⟨⟨Z194,Z4278,Z194,Z194⟩,⟨(R u72 Z1239 72),Z6150,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 Z2227 44),Z7011,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2979 121),Z7784,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u44 Z574 44),(R Z5018 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1470,Z6488,Z1470,Z1470⟩,⟨Z2429,Z7141,Z2429,Z2429⟩,Z3208⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5366,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u91 Z1597 91),(R (R Z6766 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2630,Z7395,Z2630,Z2630⟩,Z3376⟩,⟨⟨Z1033,(R Z5774 u36 36),Z1033,Z1033⟩,⟨(R u101 Z1901 101),Z6885,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2813 56),(R (R Z7602 u21 21) u85 85),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3764⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4486,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1331 u10 10),Z6283,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2311 101),Z7033,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3093,Z7809,Z3093,Z3093⟩⟩,⟨⟨Z668,Z5089,Z668,Z668⟩,⟨Z1509,Z6612,Z1509,Z1509⟩,⟨(R u44 Z2452 44),Z7166,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3260⟩,⟨⟨Z896,Z5405,Z896,Z896⟩,⟨(R u80 Z1651 80),Z6803,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u56 Z2658 56),Z7506,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3512⟩,⟨⟨Z1113,Z5956,Z1113,Z1113⟩,⟨(R u37 Z1962 37),Z6924,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2861 56),(R (R Z7625 u21 21) u85 85),(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1136,Z5982,Z1136,Z1136⟩,⟨(R u37 Z1973 37),Z6930,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2866 56),(R (R Z7630 u21 21) u85 85),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4515 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1351,Z6370,Z1351,Z1351⟩,⟨(R u101 Z2322 101),(R (R Z7055 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3102 u108 108),Z7814,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z680,Z5095,Z680,Z680⟩,⟨Z1514,Z6626,Z1514,Z1514⟩,⟨Z2469,Z7171,Z2469,Z2469⟩,(R u56 Z3266 56)⟩,⟨⟨Z909,Z5431,Z909,Z909⟩,⟨(R u98 Z1750 98),(R (R Z6810 u21 21) u85 85),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2675,Z7516,Z2675,Z2675⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4127,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1168,Z6046,Z1168,Z1168⟩,⟨(R Z2058 u120 120),(R (R Z6965 u21 21) u85 85),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u57 Z2929 57),Z7664,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4614,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1389 91),(R (R Z6418 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2366,Z7090,Z2366,Z2366⟩,⟨Z3158,Z7848,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z713 80),(R Z5155 u36 36),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1540,Z6704,Z1540,Z1540⟩,⟨Z2541,Z7334,Z2541,Z2541⟩,(R u56 Z3284 56)⟩,⟨⟨(R u91 Z967 91),Z5485,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1812 u97 97),Z6837,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2722 u21 21),Z7558,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3619⟩⟩,⟨⟨⟨Z141,Z4210,Z141,Z141⟩,⟨Z1206,Z6096,Z1206,Z1206⟩,⟨(R u44 Z2172 44),Z6988,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2948 57),Z7720,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4942 u36 36),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1423 91),Z6460,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z7110,Z2404,Z2404⟩,Z3197⟩,⟨⟨(R u80 Z759 80),Z5289,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1560 27),(R (R Z6735 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2587 98),Z7373,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3317⟩,⟨⟨Z1011,Z5736,Z1011,Z1011⟩,⟨(R u37 Z1882 37),Z6872,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2800 u120 120),(R (R Z7580 u21 21) u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4314,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6164,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2236 44),Z7022,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7790,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z5029,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨(R Z1498 u85 85),Z6585,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2434,Z7147,Z2434,Z2434⟩,Z3233⟩,⟨⟨(R u80 Z822 80),(R Z5380 u36 36),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1629 u16 16),Z6774,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2642,(R (R Z7492 u21 21) u85 85),Z2642,Z2642⟩,Z3385⟩,⟨⟨Z1039,(R Z5787 u36 36),Z1039,Z1039⟩,⟨(R u101 Z1933 101),Z6893,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2847,(R (R Z7608 u21 21) u85 85),Z2847,Z2847⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1140,Z5996,Z1140,Z1140⟩,⟨(R u101 Z1987 101),Z6948,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u56 Z2870 56),Z7637,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4546,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1364 27),Z6390,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2342,Z7060,Z2342,Z2342⟩,⟨(R u57 Z3112 57),Z7834,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z699 80),Z5115,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1518,Z6664,Z1518,Z1518⟩,⟨(R u80 Z2476 80),Z7312,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3270⟩,⟨⟨Z920,Z5452,Z920,Z920⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z6815 u21 21) u85 85),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2682,Z7536,Z2682,Z2682⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4154,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,Z6056,Z1184,Z1184⟩,⟨(R u121 Z2106 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),Z7675,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4666,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1393 91),(R (R Z6433 u21 21) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,(R (R Z7095 u21 21) u85 85),Z2374,Z2374⟩,Z3178⟩,⟨⟨Z717,Z5176,Z717,Z717⟩,⟨Z1545,Z6717,Z1545,Z1545⟩,⟨(R u98 Z2573 98),Z7340,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3296⟩,⟨⟨(R u91 Z977 91),Z5507,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1817 u97 97),Z6852,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u101 Z2738 101),Z7565,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4246,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u56 Z1214 56),(R (R Z6120 u21 21) u85 85),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2214,Z7003,Z2214,Z2214⟩,⟨(R u57 Z2953 57),Z7771,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4957,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),Z6472,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,Z7115,Z2414,Z2414⟩,Z3201⟩,⟨⟨Z770,Z5320,Z770,Z770⟩,⟨(R u91 Z1580 91),Z6742,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2604,Z7383,Z2604,Z2604⟩,Z3352⟩,⟨⟨Z1022,Z5752,Z1022,Z1022⟩,⟨(R u101 Z1889 101),Z6876,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2804,(R (R Z7585 u21 21) u85 85),Z2804,Z2804⟩,Z3749⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4346,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6242 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),Z7026,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7795,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z619,Z5070,Z619,Z619⟩,⟨Z1502,Z6594,Z1502,Z1502⟩,⟨Z2438,Z7159,Z2438,Z2438⟩,Z3245⟩,⟨⟨(R u65 Z859 65),Z5387,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1635 80),(R (R Z6793 u21 21) u85 85),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2647,(R (R Z7497 u21 21) u85 85),Z2647,Z2647⟩,Z3463⟩,⟨⟨Z1106,Z5799,Z1106,Z1106⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6898,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R Z2853 u120 120),(R (R Z7618 u21 21) u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4074,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1144 u85 85),Z6008,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1998 101),Z6954,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2874 56),Z7654,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4566 u36 36),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1380 91),Z6398,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u38 38),Z7066,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3137 121),Z7838,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z703 74),Z5129,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1528,Z6675,Z1528,Z1528⟩,⟨(R u57 Z2490 57),(R (R Z7321 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u56 Z3275 56)⟩,⟨⟨(R Z930 u66 66),(R Z5465 u36 36),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1765,Z6821,Z1765,Z1765⟩,⟨Z2693,Z7541,Z2693,Z2693⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4178,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u85 85),Z6072,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u98 Z2148 98),Z6974,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2939 121),Z7680,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4686,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1399 27),(R (R Z6438 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2379,(R (R Z7101 u21 21) u85 85),Z2379,Z2379⟩,Z3186⟩,⟨⟨(R Z747 u16 16),Z5184,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1549,Z6723,Z1549,Z1549⟩,⟨(R u98 Z2579 98),Z7351,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3303⟩,⟨⟨Z985,Z5596,Z985,Z985⟩,⟨Z1850,Z6858,Z1850,Z1850⟩,⟨(R u56 Z2764 56),(R (R Z7570 u21 21) u85 85),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4270,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1232,Z6140,Z1232,Z1232⟩,⟨(R Z2221 u108 108),Z7007,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2976 121),Z7775,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4964,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,Z6482,Z1447,Z1447⟩,⟨Z2421,Z7126,Z2421,Z2421⟩,Z3205⟩,⟨⟨(R u80 Z810 80),Z5333,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1591 91),Z6746,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2623,Z7392,Z2623,Z2623⟩,Z3372⟩,⟨⟨Z1029,(R Z5767 u36 36),Z1029,Z1029⟩,⟨(R u101 Z1895 101),Z6881,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2808 56),(R (R Z7599 u21 21) u85 85),(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3756⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4446,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1328 u10 10),Z6263,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u101 Z2304 101),Z7030,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u44 Z3069 44),Z7806,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z643,Z5082,Z643,Z643⟩,⟨Z1506,Z6606,Z1506,Z1506⟩,⟨(R u44 Z2446 44),Z7163,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3257⟩,⟨⟨Z883,Z5401,Z883,Z883⟩,⟨(R u80 Z1646 80),Z6798,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u56 Z2652 56),Z7501,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3495⟩,⟨⟨Z1110,Z5854,Z1110,Z1110⟩,⟨(R u37 Z1959 37),(R (R Z6919 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2857 u120 120),(R (R Z7622 u21 21) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4098,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z6022,Z1148,Z1148⟩,⟨Z2011,(R (R Z6959 u21 21) u85 85),Z2011,Z2011⟩,⟨(R u56 Z2878 56),Z7658,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4587 u36 36),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1384 91),(R (R Z6408 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2356,Z7084,Z2356,Z2356⟩,⟨(R u121 Z3144 121),Z7843,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z5141,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1533,Z6691,Z1533,Z1533⟩,⟨(R u121 Z2525 121),(R (R Z7328 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u56 Z3279 56)⟩,⟨⟨(R Z935 u66 66),(R Z5472 u36 36),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1791,Z6826,Z1791,Z1791⟩,⟨(R Z2698 u120 120),Z7552,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4194,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z6090,Z1201,Z1201⟩,⟨(R u98 (R u74 Z2161 74) 98),Z6979,(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,⟨(R u121 Z2944 121),Z7685,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4730,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1403 27),(R (R Z6444 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,(R (R Z7105 u21 21) u85 85),Z2389,Z2389⟩,Z3193⟩,⟨⟨(R u80 Z754 80),Z5193,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1553,Z6728,Z1553,Z1553⟩,⟨(R u98 Z2583 98),Z7367,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3313⟩,⟨⟨Z1002,(R Z5671 u36 36),Z1002,Z1002⟩,⟨(R u98 Z1860 98),Z6862,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2786,(R (R Z7575 u21 21) u85 85),Z2786,Z2786⟩,Z3690⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4282,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u72 Z1241 72),Z6152,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2229 44),Z7012,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2980 121),Z7786,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z5020 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1476,Z6528,Z1476,Z1476⟩,⟨Z2430,Z7142,Z2430,Z2430⟩,Z3209⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5375 u36 36),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u91 Z1598 91),Z6767,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2632,Z7396,Z2632,Z2632⟩,Z3378⟩,⟨⟨Z1035,(R Z5778 u36 36),Z1035,Z1035⟩,⟨(R u101 Z1902 101),Z6887,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2815 56),(R (R Z7603 u21 21) u85 85),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3784⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4490,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1344,Z6284,Z1344,Z1344⟩,⟨(R u101 Z2313 101),Z7034,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3096,Z7810,Z3096,Z3096⟩⟩,⟨⟨Z669,Z5090,Z669,Z669⟩,⟨Z1510,Z6614,Z1510,Z1510⟩,⟨(R Z2459 u16 16),Z7167,(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3262⟩,⟨⟨Z898,Z5409,Z898,Z898⟩,⟨(R u80 Z1652 80),Z6804,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u56 Z2660 56),Z7507,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3515⟩,⟨⟨Z1114,Z5960,Z1114,Z1114⟩,⟨(R u37 Z1969 37),Z6926,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2862 56),(R (R Z7626 u21 21) u85 85),(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1137,Z5984,Z1137,Z1137⟩,⟨(R u37 Z1974 37),Z6931,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2867 56),(R (R Z7631 u21 21) u85 85),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z352,Z4526,Z352,Z352⟩,⟨(R u74 Z1352 74),Z6372,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2325,Z7056,Z2325,Z2325⟩,⟨(R Z3103 u108 108),Z7816,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z681,Z5099,Z681,Z681⟩,⟨Z1515,Z6628,Z1515,Z1515⟩,⟨(R u80 Z2470 80),Z7172,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3267⟩,⟨⟨Z910,Z5432,Z910,Z910⟩,⟨(R u98 Z1752 98),(R (R Z6812 u21 21) u85 85),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2676,Z7519,Z2676,Z2676⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4131,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1170 u21 21),(R (R Z6050 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2093 121),(R (R Z6966 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),Z7665,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4626,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1390 91),(R (R Z6419 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,Z7092,Z2367,Z2367⟩,⟨Z3172,Z7849,Z3172,Z3172⟩⟩,⟨⟨(R u74 Z714 74),(R Z5156 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1541,Z6710,Z1541,Z1541⟩,⟨Z2568,Z7335,Z2568,Z2568⟩,Z3291⟩,⟨⟨(R u91 Z970 91),Z5491,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1813 u97 97),Z6848,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u101 Z2729 101),Z7559,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3620⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4226,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u56 Z1208 56),Z6097,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2175 44),Z6989,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2949 57),Z7721,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4954,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z6461,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,Z7112,Z2406,Z2406⟩,Z3198⟩,⟨⟨(R u80 Z760 80),Z5316,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1564 27),Z6736,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2589,Z7374,Z2589,Z2589⟩,Z3339⟩,⟨⟨Z1016,Z5737,Z1016,Z1016⟩,⟨(R u37 Z1885 37),Z6873,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2801 u120 120),(R (R Z7582 u21 21) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4318,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6168,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2239 44),Z7023,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7791,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z5033,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨(R Z1499 u85 85),Z6587,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2435,Z7148,Z2435,Z2435⟩,Z3234⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5381 u36 36),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1630 u16 16),Z6775,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2644,(R (R Z7493 u21 21) u85 85),Z2644,Z2644⟩,Z3390⟩,⟨⟨Z1040,(R Z5788 u36 36),Z1040,Z1040⟩,⟨(R u101 Z1934 101),Z6895,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2849,(R (R Z7609 u21 21) u85 85),Z2849,Z2849⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1141,Z5998,Z1141,Z1141⟩,⟨(R u101 Z1995 101),Z6950,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2871 56),Z7638,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u72 Z385 72),Z4550,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u27 Z1377 27),Z6394,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2345,Z7063,Z2345,Z2345⟩,⟨(R u57 Z3118 57),Z7835,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z700 80),Z5116,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1519,Z6666,Z1519,Z1519⟩,⟨(R u80 Z2477 80),Z7317,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3271⟩,⟨⟨Z922,Z5456,Z922,Z922⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z6816 u21 21) u85 85),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2687,Z7537,Z2687,Z2687⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4158,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z6066,Z1193,Z1193⟩,⟨(R u121 Z2109 121),(R (R Z6970 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2934 121),Z7676,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4670,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1395 27),(R (R Z6434 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2376,(R (R Z7096 u21 21) u85 85),Z2376,Z2376⟩,Z3180⟩,⟨⟨Z724,Z5177,Z724,Z724⟩,⟨Z1546,(R (R Z6718 u21 21) u85 85),Z1546,Z1546⟩,⟨Z2574,Z7341,Z2574,Z2574⟩,Z3297⟩,⟨⟨(R u91 Z979 91),Z5535,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1845 98),Z6853,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u101 Z2740 101),Z7566,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4250,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u56 Z1216 56),Z6124,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2217 u108 108),Z7004,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2973 121),Z7772,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4958,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),Z6474,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2415,Z7116,Z2415,Z2415⟩,Z3202⟩,⟨⟨Z776,Z5321,Z776,Z776⟩,⟨(R u91 Z1584 91),Z6743,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2606,Z7384,Z2606,Z2606⟩,Z3353⟩,⟨⟨Z1025,(R Z5760 u36 36),Z1025,Z1025⟩,⟨(R u101 Z1891 101),Z6877,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2805 u120 120),(R (R Z7586 u21 21) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4358,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6248,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2284 37),Z7027,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7803,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z621,Z5074,Z621,Z621⟩,⟨Z1503,Z6596,Z1503,Z1503⟩,⟨(R u44 Z2440 44),Z7160,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3246⟩,⟨⟨(R u65 Z866 65),Z5390,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1642 80),Z6794,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u56 Z2648 56),(R (R Z7498 u21 21) u85 85),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3465⟩,⟨⟨Z1107,Z5820,Z1107,Z1107⟩,⟨(R u101 Z1939 101),Z6899,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2854 u120 120),(R (R Z7619 u21 21) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1145 u85 85),Z6012,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1999 101),Z6956,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2875 56),Z7655,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z4578 u36 36),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u91 Z1381 91),(R (R Z6402 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u38 38),Z7067,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3138 121),Z7839,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z705,Z5135,Z705,Z705⟩,⟨Z1530,Z6680,Z1530,Z1530⟩,⟨(R u57 Z2499 57),(R (R Z7323 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3276⟩,⟨⟨(R Z932 u66 66),(R Z5466 u36 36),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1786 u36 36),Z6823,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2695 u120 120),Z7543,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4182,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u85 85),Z6078,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u74 Z2150 74),Z6976,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2940 121),Z7682,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4690,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1400 27),(R (R Z6440 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2380,(R (R Z7102 u21 21) u85 85),Z2380,Z2380⟩,Z3187⟩,⟨⟨(R u80 Z751 80),Z5190,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1550,Z6725,Z1550,Z1550⟩,⟨Z2580,Z7362,Z2580,Z2580⟩,Z3306⟩,⟨⟨Z989,Z5606,Z989,Z989⟩,⟨Z1854,Z6859,Z1854,Z1854⟩,⟨(R u56 Z2768 56),(R (R Z7572 u21 21) u85 85),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3665⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4274 u36 36),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u72 Z1233 72),Z6146,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2224 44),Z7008,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2977 121),Z7782,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z560,(R Z5013 u36 36),Z560,Z560⟩,⟨(R Z1468 u21 21),Z6484,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2424,Z7139,Z2424,Z2424⟩,Z3206⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5356,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u91 Z1592 91),Z6747,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2626,Z7393,Z2626,Z2626⟩,Z3373⟩,⟨⟨Z1030,(R Z5771 u36 36),Z1030,Z1030⟩,⟨(R u101 Z1896 101),Z6882,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2810 56),(R (R Z7600 u21 21) u85 85),(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3757⟩⟩,⟨⟨⟨Z300,Z4470,Z300,Z300⟩,⟨Z1329,Z6264,Z1329,Z1329⟩,⟨(R u101 Z2307 101),Z7031,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3074,Z7807,Z3074,Z3074⟩⟩,⟨⟨Z665,Z5083,Z665,Z665⟩,⟨Z1507,Z6607,Z1507,Z1507⟩,⟨(R u44 Z2447 44),Z7164,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3258⟩,⟨⟨Z888,Z5402,Z888,Z888⟩,⟨Z1647,Z6800,Z1647,Z1647⟩,⟨(R u56 Z2654 56),Z7503,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3508⟩,⟨⟨Z1111,Z5872,Z1111,Z1111⟩,⟨(R u37 Z1960 37),Z6920,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2858,(R (R Z7623 u21 21) u85 85),Z2858,Z2858⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,Z6028,Z1154,Z1154⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6960 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2879 56),Z7661,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z4594,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u91 Z1385 91),(R (R Z6414 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2358,Z7086,Z2358,Z2358⟩,⟨(R u121 Z3149 121),Z7844,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z5145,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1535,Z6694,Z1535,Z1535⟩,⟨(R u121 Z2529 121),(R (R Z7329 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u27 Z941 27),Z5473,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1799,Z6827,Z1799,Z1799⟩,⟨(R Z2699 u120 120),Z7554,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4198,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1202,Z6092,Z1202,Z1202⟩,⟨(R u74 Z2162 74),Z6980,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2945 121),Z7699,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4904,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1420,(R (R Z6448 u21 21) u85 85),Z1420,Z1420⟩,⟨Z2392,(R (R Z7106 u21 21) u85 85),Z2392,Z2392⟩,Z3194⟩,⟨⟨(R u80 Z755 80),Z5219,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1554 27),Z6729,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u98 Z2584 98),Z7368,(R u98 Z2584 98),(R u98 Z2584 98)⟩,(R Z3314 u120 120)⟩,⟨⟨Z1003,(R Z5714 u36 36),Z1003,Z1003⟩,⟨(R Z1869 u108 108),Z6869,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2788,(R (R Z7576 u21 21) u85 85),Z2788,Z2788⟩,Z3691⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4286,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u72 Z1244 72),Z6154,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u44 Z2230 44),Z7013,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2981 121),Z7787,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z5021,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1483,Z6570,Z1483,Z1483⟩,⟨Z2431,Z7143,Z2431,Z2431⟩,Z3210⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5376 u36 36),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1606,Z6770,Z1606,Z1606⟩,⟨Z2633,Z7397,Z2633,Z2633⟩,Z3380⟩,⟨⟨Z1036,(R Z5780 u36 36),Z1036,Z1036⟩,⟨(R u101 Z1903 101),(R (R Z6888 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2819,(R (R Z7604 u21 21) u85 85),Z2819,Z2819⟩,Z3787⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4502,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u74 Z1345 74),(R (R Z6350 u21 21) u85 85),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2316 101),Z7035,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3099 u108 108),Z7811,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z670,Z5091,Z670,Z670⟩,⟨Z1511,Z6616,Z1511,Z1511⟩,⟨Z2463,Z7168,Z2463,Z2463⟩,Z3263⟩,⟨⟨Z904,Z5415,Z904,Z904⟩,⟨Z1654,(R (R Z6806 u21 21) u85 85),Z1654,Z1654⟩,⟨Z2662,Z7509,Z2662,Z2662⟩,Z3536⟩,⟨⟨Z1115,Z5974,Z1115,Z1115⟩,⟨(R u37 Z1970 37),Z6927,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2863 56),(R (R Z7627 u21 21) u85 85),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31755 ok31755)
