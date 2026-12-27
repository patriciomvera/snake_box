import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s28452 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 7010510435711887654948) (lf 90117)) (node (lf 88859811120682653817520134) (lf 918829986730311726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082829) (lf 9371972927815693402198) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 7010591487311040937996) (lf 1957999) (lf 1957999))) (node (node (lf 1646745) (lf 131950455947316) (lf 140749837238328) (lf 1646745)) (node (lf 105015240155303) (lf 1144031961552699444) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762089264516544363790356) (lf 1022431474152505358) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 7674593210272011567118) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013723795) (lf 1026932874152804428) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 117653516173370) (lf 1515577) (lf 1515577)) (node (lf 8523620443) (lf 1022408385884373028) (lf 8523620443) (lf 8523620443)) (node (lf 3547567) (lf 882786897804951572) (lf 3547567) (lf 3547567))) (node (node (lf 1319053) (lf 1035947767908483077) (lf 1319053) (lf 1319053)) (node (lf 55531042054213) (lf 8855464088253328293964) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260004) (lf 1022438076188426328) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260741) (lf 1153012774407028762) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204359) (lf 139647037456389) (lf 990882084955062308) (lf 1204359)) (node (lf 3288670247) (lf 1080959575597416494) (lf 3288670247) (lf 3288670247)) (node (lf 5302181903) (lf 1144034160576266330) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 5534689832924518449166) (lf 1974385) (lf 1974385))) (node (node (lf 1207006482449645572) (lf 1026920779524898870) (lf 972885278631592004) (lf 1207006482449645572)) (node (lf 11216124826914795094032) (lf 918834384642457654) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 936830092997951508) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 7674728318260832927758) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782161559) (lf 119855693643854) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178124557991190806554) (lf 1035947767908483130) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040471) (lf 1022424878693253158) (lf 1040471) (lf 1040471)) (node (lf 3244303) (lf 8117261029244364079126) (lf 3244303) (lf 3244303))) (node (node (lf 270351) (lf 123154363023456) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 117656066375758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 7231763265011608305676) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178841) (lf 7010501426313609642016) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1220741) (lf 1026916381478387758) (lf 8117396151526836600880) (lf 1220741)) (node (lf 3959808043) (lf 9371972905825460846638) (lf 3959808043) (lf 3959808043)) (node (lf 123709085556937) (lf 1144040757646032998) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153054011597390000) (lf 7305586271203111387150) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 95667176464518) (lf 8926117946) (lf 140751984722008) (lf 95667176464518)) (node (lf 12282388627) (lf 981884780365381686) (lf 12282388627) (lf 12282388627)) (node (lf 14564384921) (lf 1022435872735952918) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 5903651739295679725588) (lf 2056315) (lf 2056315))) (node (node (lf 5972959257) (lf 117656670355540) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 112155823816780) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 1022421581366280248) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227943) (lf 1153012774138593302) (lf 3227943) (lf 3227943))) (node (node (lf 6509830169) (lf 126452763689062) (lf 6509830169) (lf 6509830169)) (node (lf 7047028805) (lf 131949717749838) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 8117243009348296425484) (lf 909387) (lf 909387)) (node (lf 3457381) (lf 792721502327144480) (lf 3457381) (lf 3457381)))) (node (node (node (lf 598041) (lf 8926117940) (lf 8117540266714912718896) (lf 598041)) (node (lf 1941669) (lf 117653516173364) (lf 1941669) (lf 1941669)) (node (lf 6107619411) (lf 1022425976460066828) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 6051252710184853962766) (lf 2007219) (lf 2007219))) (node (node (lf 14026940559) (lf 131948912001029) (lf 14026940559) (lf 14026940559)) (node (lf 101717107957911) (lf 8855464076158700388406) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817045) (lf 140752723329050) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304358887615) (lf 8117306064141126238228) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 50031738707987) (lf 139646433132549) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926021652528) (lf 1144026463994544204) (lf 175926021652528) (lf 175926021652528)) (node (lf 811075) (lf 1022435875822960708) (lf 811075) (lf 811075)) (node (lf 3424567) (lf 7674728322658879438870) (lf 3424567) (lf 3424567))) (node (node (lf 10773132748219717271556) (lf 95662746533934) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758980235) (lf 1144039658134208596) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 1153009474932572172) (lf 1859755) (lf 1859755)) (node (lf 3441009) (lf 8117450185926272122912) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 1153018272636338212) (lf 155659)) (node (lf 127005875314855) (lf 8265060175009817395246) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510062301325) (lf 9372026971011221946454) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210991) (lf 7231979437793722482700) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739467) (lf 139646432870405) (lf 1153035866567475262) (lf 1006739467)) (node (lf 105015105872015) (lf 1144034160575987764) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 140752723230734) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 7010555459613533536270) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 1080976069681348684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 131948912164922) (lf 3825639465) (lf 3825639465)) (node (lf 794711) (lf 1022424878559035428) (lf 794711) (lf 794711)) (node (lf 3227913) (lf 1153040261795479572) (lf 3227913) (lf 3227913))) (node (node (lf 14832279693) (lf 119855693922394) (lf 14832279693) (lf 14832279693)) (node (lf 97926681115941660810297348) (lf 9372026965513663807564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65427989127207) (lf 124809334554716) (lf 65427989127207) (lf 65427989127207)) (node (lf 3227975) (lf 1153018271965249562) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 95666571739182) (lf 792724800862027814) (lf 1335435)) (node (lf 3825541157) (lf 963865986091106350) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434573) (lf 9371972933313251541088) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 6493920524759159963662) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758472331) (lf 1080963975187660854) (lf 140750642544708) (lf 13758472331)) (node (lf 132503030849705) (lf 918834384776822838) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076770979996205891734) (lf 124804502716436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249001657) (lf 8117504219226196017166) (lf 17249001657) (lf 17249001657))) (node (node (lf 7896026202252887867526) (lf 126452763508814) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516155) (lf 1026943867054456890) (lf 516155) (lf 516155)) (node (lf 6510321745) (lf 1022435873809694758) (lf 6510321745) (lf 6510321745)) (node (lf 3293461) (lf 6493974572352735019030) (lf 3293461) (lf 3293461))) (node (node (lf 221207) (lf 1144037459715145824) (lf 221207) (lf 221207)) (node (lf 963880284776317062) (lf 1080983764853276750) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454243881) (lf 5903624713299868942348) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342681) (lf 738678306798600224) (lf 3342681) (lf 3342681)))) (node (node (node (lf 188423) (lf 1080959577006932014) (lf 8117423173124600873008) (lf 188423)) (node (lf 1433771) (lf 100063880069172) (lf 1433771) (lf 1433771)) (node (lf 132505178579089) (lf 1022395190134030348) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 675618016410648590) (lf 958515) (lf 958515))) (node (node (lf 2214731791) (lf 9060384826) (lf 2214731791) (lf 2214731791)) (node (lf 11363716797751741530148) (lf 8412679167994082541622) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6241869851) (lf 1022405086678351898) (lf 6241869851) (lf 6241869851)) (node (lf 1007675) (lf 6789122476433113088020) (lf 1007675) (lf 1007675))) (node (node (lf 12416393367) (lf 119855827861588) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 1026932871938031692) (lf 8523341879) (lf 8523341879)) (node (lf 141302345441489) (lf 1022431476971077688) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440943) (lf 8117360108436166410262) (lf 3440943) (lf 3440943))) (node (node (lf 123156108083344) (lf 131949717749765) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490512069) (lf 1080981565829988436) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 6493947545257412608012) (lf 614443) (lf 614443)) (node (lf 3408231) (lf 8117396142730743578656) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1187975) (lf 5637570567) (lf 7674701319752812838968) (lf 1187975)) (node (lf 26941189349415) (lf 126450682937396) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569923) (lf 124803965845516) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 7010483402019495477262) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 8926494778) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 9371981917422762115126) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 1022413883174158368) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153061709118554302) (lf 7674638249566820237332) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 119857170497674) (lf 981902375571374166) (lf 119857170497674) (lf 119857170497674)) (node (lf 4765294659) (lf 8855401037858544992332) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 140754334285892) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 1153035863883120662) (lf 3440955) (lf 3440955))) (node (node (lf 11342749859) (lf 1144009971319865390) (lf 11342749859) (lf 11342749859)) (node (lf 44535388921869) (lf 131949717749844) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 7674584201973245181964) (lf 7584194661) (lf 7584194661)) (node (lf 3359091) (lf 8117459193125526880288) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 1153022670682914852) (lf 548883)) (node (lf 127005875364007) (lf 1008901980485697582) (lf 127005875364007) (lf 127005875364007)) (node (lf 8117504253868195217548) (lf 1008926171620704346) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 7674737324360576057356) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 918834388467810358) (lf 140750239891518) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 123153624596532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 1022407285298987028) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 7674674275065304383502) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 1144026464464650316) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639129) (lf 123151745450042) (lf 12416639129) (lf 12416639129)) (node (lf 6107619407) (lf 1022435873675477028) (lf 6107619407) (lf 6107619407)) (node (lf 3178765) (lf 5903651740395191353366) (lf 3178765) (lf 3178765))) (node (node (lf 2214813719) (lf 1144034160575987719) (lf 2214813719) (lf 2214813719)) (node (lf 8412634141899923931268) (lf 123151745450062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 17181925480) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490125) (lf 1153029267081691162) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 918829990421299246) (lf 1153022670817132582) (lf 1597603)) (node (lf 7046897705) (lf 8855419035764380090414) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192781) (lf 1080987064193646688) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 1153002877996924942) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1171471) (lf 1144014369366392837) (lf 140750776762438) (lf 1171471)) (node (lf 1080961229026295952) (lf 8412634131997808754742) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287348821) (lf 1022401787874983958) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443449529) (lf 1153042460416114702) (lf 16443449529) (lf 16443449529))) (node (node (lf 1677910037) (lf 131950455947342) (lf 1677910037) (lf 1677910037)) (node (lf 8523341879) (lf 1144037459110920250) (lf 8523341879) (lf 8523341879)) (node (lf 6510223393) (lf 1022418282294476848) (lf 6510223393) (lf 6510223393)) (node (lf 3326231) (lf 7305631311597431685142) (lf 3326231) (lf 3326231))) (node (node (lf 4228046863) (lf 125352647884805) (lf 4228046863) (lf 4228046863)) (node (lf 1035945575395639430) (lf 1035951066443415630) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960348811304) (lf 7674512144379207122956) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3539291) (lf 7674593220167616217120) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 95666572329006) (lf 7969876242132420296752) (lf 1237127)) (node (lf 1450155) (lf 119852807700532) (lf 1450155) (lf 1450155)) (node (lf 1008921229187940496) (lf 1022407284762116108) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811091) (lf 6493947546356924235790) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 119852807700485) (lf 3288473613) (lf 3288473613)) (node (lf 11363716797751741415444) (lf 8855419040162426601526) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 121510733373595) (lf 1022418280818081818) (lf 121510733373595) (lf 121510733373595)) (node (lf 1711436586065756268) (lf 7969714097152671875092) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416458905) (lf 125353251864660) (lf 12416458905) (lf 12416458905)) (node (lf 17047216310) (lf 1144026463994495052) (lf 17047216310) (lf 17047216310)) (node (lf 1153045214430691536) (lf 936853182742134846) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309873) (lf 828744801788035094) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 1144046255673950320) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 1035947767908483156) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 6125039685380314759180) (lf 2056429) (lf 2056429)) (node (lf 3228009) (lf 7305766425083811184672) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1187973) (lf 123154228576308) (lf 7674728341350577111096) (lf 1187973)) (node (lf 61026184060967) (lf 119852807913524) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995624981) (lf 1022399588314824718) (lf 51132995624981) (lf 51132995624981)) (node (lf 1728691) (lf 7969714093854136991758) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 112155421147141) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 112155421147194) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725987057741) (lf 1022424878290599968) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304358904033) (lf 7674674278363839266836) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 14832378011) (lf 1080981565829988357) (lf 14832378011) (lf 14832378011)) (node (lf 13624729795) (lf 8855419052257054507084) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 124807858159686) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 6125039693076896153626) (lf 3375425) (lf 3375425))) (node (node (lf 1026913085091496068) (lf 9371765740242601426990) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132727140365) (lf 981902374833176662) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693645) (lf 1153012773467504652) (lf 7315693645) (lf 7315693645)) (node (lf 3252619) (lf 8117504229121800667168) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 131950455947269) (lf 7674737337554715590692) (lf 1204357)) (node (lf 8486322024707362447494) (lf 95665833754670) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8707854109071898083468) (lf 1035947769384976474) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194287) (lf 1153035863212032012) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 100064484294710) (lf 7969930296323065118788) (lf 7453250302387237781643)) (node (lf 1450033) (lf 1144040757645852724) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 1022421578950361108) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023607) (lf 7674701296663068655630) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 9060384846) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 1035945568885194810) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 745551) (lf 140754334023716) (lf 745551) (lf 745551)) (node (lf 3293453) (lf 7010456384819777716246) (lf 3293453) (lf 3293453))) (node (node (lf 2214780943) (lf 1035951068658057312) (lf 2214780943) (lf 2214780943)) (node (lf 1630279) (lf 139646433132622) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 6051171644292049518604) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 1153042461221421082) (lf 3342673) (lf 3342673)))) (node (node (node (lf 172037) (lf 963865986829303854) (lf 1153035864956862502) (lf 172037)) (node (lf 11879653541) (lf 8486511175887282241582) (lf 11879653541) (lf 11879653541)) (node (lf 101553310987325458780586000) (lf 9372026978707803340900) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153054011731837104) (lf 6493929531958414721038) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 81605370723237347941498886) (lf 112155286781957) (lf 990906274210873424) (lf 81605370723237347941498886)) (node (lf 3959873587) (lf 1008906378532208694) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438467608) (lf 1022413882503069718) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153056760913395896) (lf 6789077440436839301140) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 2214797333) (lf 139646903238734) (lf 2214797333) (lf 2214797333)) (node (lf 34638576148527) (lf 1144040757645852730) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 1022435874480783408) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260709) (lf 720658410730946582) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 1144039658738401380) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 1035953265466703950) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 6493929530858903093260) (lf 1007725) (lf 1007725)) (node (lf 3514795) (lf 7010555469509138186272) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598023) (lf 100064618266676) (lf 7969930285327948841008) (lf 598023)) (node (lf 11879620749) (lf 963882476215304244) (lf 11879620749) (lf 11879620749)) (node (lf 8855446076609772716176) (lf 1022418279878557708) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023669) (lf 7674539167076483022862) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 123154362794042) (lf 5436219409) (lf 5436219409)) (node (lf 93694038668630720082395158) (lf 8486511180285328752694) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1126020867820175514) (lf 1022431474957811738) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1711436585663037532) (lf 6125057704176870785044) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1269787) (lf 131950321729620) (lf 1269787) (lf 1269787)) (node (lf 4228325409) (lf 1026932871938080844) (lf 4228325409) (lf 4228325409)) (node (lf 1153045214162190496) (lf 140752723623998) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3473717) (lf 7969849206241004863510) (lf 3473717) (lf 3473717))) (node (node (lf 8338730055520019054755) (lf 139646903238780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 1035951066443415636) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 7231844329804901122060) (lf 2056431) (lf 2056431)) (node (lf 3457387) (lf 855771897110446112) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1253521) (lf 126450682724357) (lf 8117504242315940200504) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 1008923970718318644) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972254741) (lf 1022413881966198798) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 7231862345302922264590) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403094675) (lf 963882476215304199) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1035940071326974010) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 1022438072430329888) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 7969849205141493235732) (lf 3227907) (lf 3227907))) (node (node (lf 1810587) (lf 1144031962022789206) (lf 1810587) (lf 1810587)) (node (lf 1613893) (lf 8486511192379956658252) (lf 1613893) (lf 1613893)) (node (lf 107598678058756990325784612) (lf 1022438075651555408) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 7674566195271317061658) (lf 3522881) (lf 3522881))) (node (node (lf 56628003266595) (lf 1008901980485533742) (lf 56628003266595) (lf 56628003266595)) (node (lf 100344827939109294114947084) (lf 8855446079352376918102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974509) (lf 7674638245168773726220) (lf 1974509) (lf 1974509)) (node (lf 3375485) (lf 1153040262600785952) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 747687705076613156) (lf 90119)) (node (lf 100616656707747) (lf 918829987132964910) (lf 100616656707747) (lf 100616656707747)) (node (lf 121509793849541) (lf 8855473100950141190230) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211047) (lf 7231952416195958210572) (lf 7584211047) (lf 7584211047))) (node (node (lf 1646761) (lf 8321925125) (lf 7969876249829001691198) (lf 1646761)) (node (lf 97318524477583) (lf 1008926169741606964) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400632852) (lf 1022435872199081998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007269) (lf 8117315068041846112270) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 1035940071326973957) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 119852807864378) (lf 3825655861) (lf 3825655861)) (node (lf 794715) (lf 1022413883442593828) (lf 794715) (lf 794715)) (node (lf 3383707) (lf 1153029266679037972) (lf 3383707) (lf 3383707))) (node (node (lf 14832377997) (lf 1035947770123173978) (lf 14832377997) (lf 14832377997)) (node (lf 55531042086981) (lf 1026932873548824652) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062975421309026468) (lf 124809066119256) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342661) (lf 6789194537325686030362) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 139646903238663) (lf 1153042461892509732) (lf 1335431)) (node (lf 3825541159) (lf 95665833803822) (lf 3825541159) (lf 3825541159)) (node (lf 100949364581849158054887438) (lf 8486529217773582450784) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129454063665) (lf 5682263785514463297550) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1207006482650996740) (lf 1035927978779656246) (lf 1153040265016705092) (lf 1207006482650996740)) (node (lf 11879702697) (lf 100060793094198) (lf 11879702697) (lf 11879702697)) (node (lf 1108004270019068102) (lf 1022431474555158548) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577781943) (lf 8117450176030667472910) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 119855827861582) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 1080983764853276730) (lf 1564735) (lf 1564735)) (node (lf 1040463) (lf 1022425978204897318) (lf 1040463) (lf 1040463)) (node (lf 3195157) (lf 693636812966674454) (lf 3195157) (lf 3195157))) (node (node (lf 516129) (lf 1144037459110920197) (lf 516129) (lf 516129)) (node (lf 98531217821735768226848774) (lf 1144031961552699470) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 7305550241306580729868) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211609) (lf 7231862355198526914592) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1351813) (lf 1035923578652311557) (lf 828759095439196208) (lf 1351813)) (node (lf 3154468875) (lf 9372026949020989390894) (lf 3154468875) (lf 3154468875)) (node (lf 132505178579145) (lf 1144046255204171888) (lf 132505178579145) (lf 132505178579145)) (node (lf 974965) (lf 7674521152677973508110) (lf 974965) (lf 974965))) (node (node (lf 95667109314694) (lf 9060335674) (lf 140752253157468) (lf 95667109314694)) (node (lf 100067571941522) (lf 1008906378532257846) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101272265) (lf 1022438071759241238) (lf 15101272265) (lf 15101272265)) (node (lf 1024123) (lf 6493947549655459119124) (lf 1024123) (lf 1024123))) (node (node (lf 5973155865) (lf 117656804573268) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 963882476215320652) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474257) (lf 1022424879901212728) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309863) (lf 6789194535126662774806) (lf 3309863) (lf 3309863))) (node (node (lf 6509830161) (lf 126452897906790) (lf 6509830161) (lf 6509830161)) (node (lf 5973352521) (lf 1144046255204073550) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 5903651734897633214476) (lf 909355) (lf 909355)) (node (lf 3506533) (lf 1153018272367902752) (lf 3506533) (lf 3506533)))) (node (node (node (lf 598057) (lf 9060335668) (lf 1153040263674527792) (lf 598057)) (node (lf 1941645) (lf 119852807864372) (lf 1941645) (lf 1941645)) (node (lf 14698602707) (lf 1022431474018287628) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 6125039686479826386958) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 131950321729594) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 1026920778920919094) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332555817037) (lf 140754333941786) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153061709118619886) (lf 738671709728833556) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 50031738707979) (lf 139646903238740) (lf 50031738707979) (lf 50031738707979)) (node (lf 175926021652512) (lf 8265105227498765598796) (lf 175926021652512) (lf 175926021652512)) (node (lf 811043) (lf 1022438074846249028) (lf 811043) (lf 811043)) (node (lf 3277113) (lf 8117450180428713984022) (lf 3277113) (lf 3277113))) (node (node (lf 10773348921001831055364) (lf 1008901980485484590) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698504387) (lf 1080990361923141716) (lf 14698504387) (lf 14698504387)) (node (lf 2056395) (lf 6125057699778824273932) (lf 2056395) (lf 2056395)) (node (lf 3457393) (lf 882793494874718240) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286731) (lf 3408255) (lf 7231952429390097743908) (lf 286731)) (node (lf 100617059360931) (lf 9371864819434403758126) (lf 100617059360931) (lf 100617059360931)) (node (lf 130306155323533) (lf 1144031961553010774) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 7674728317161321299980) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812045835) (lf 139646903238708) (lf 8117540274411494113342) (lf 1812045835)) (node (lf 131404458745999) (lf 1026943867054456884) (lf 131404458745999) (lf 131404458745999)) (node (lf 5973401671) (lf 140754333843470) (lf 5973401671) (lf 5973401671)) (node (lf 8523800631) (lf 7674638246268285353998) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 112158508154885) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 8322138170) (lf 3825639449) (lf 3825639449)) (node (lf 8523620431) (lf 1022425978070679588) (lf 8523620431) (lf 8523620431)) (node (lf 3260681) (lf 990873288862040084) (lf 3260681) (lf 3260681))) (node (node (lf 1810581) (lf 119855828140122) (lf 1810581) (lf 1810581)) (node (lf 125907840311491) (lf 1144026463994871884) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 140752723869788) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 7674674281662374150170) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 819750798753185838) (lf 1153018272770555942) (lf 1597579)) (node (lf 7046766629) (lf 9371909855430677545006) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434569) (lf 8855473106447699329120) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363537) (lf 7231790287708884205582) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1187981) (lf 100063880069125) (lf 1153035867104346182) (lf 1187981)) (node (lf 132503030849681) (lf 7896125297933001785398) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108004270018969750) (lf 81372115697684) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577667257) (lf 936826794798612494) (lf 16577667257) (lf 16577667257))) (node (node (lf 963870386017198214) (lf 126452897726542) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8523341883) (lf 1035951066443415610) (lf 8523341883) (lf 8523341883)) (node (lf 6510321697) (lf 124805710676006) (lf 6510321697) (lf 6510321697)) (node (lf 3326229) (lf 6789122477532624715798) (lf 3326229) (lf 3326229))) (node (node (lf 4228079631) (lf 1035953267547095140) (lf 4228079631) (lf 4228079631)) (node (lf 1035937878814244998) (lf 119855089664078) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454227529) (lf 6051198665889813790732) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359067) (lf 1153011675298037792) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 1080959577141149742) (lf 855780693203468336) (lf 319495)) (node (lf 1400995) (lf 1144014369366392884) (lf 1400995) (lf 1400995)) (node (lf 132506252353737) (lf 1022399588180606988) (lf 132506252353737) (lf 132506252353737)) (node (lf 974947) (lf 1153003977508569102) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 117653516009477) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741530132) (lf 8855401025763917086774) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 104576584816600607743361050) (lf 1022407285701640218) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089211) (lf 7010483405318030360596) (lf 2089211) (lf 2089211))) (node (node (lf 14563877015) (lf 123154228576340) (lf 14563877015) (lf 14563877015)) (node (lf 140200551833775) (lf 1035940071326990412) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709622460577) (lf 1022438074040942648) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457327) (lf 1153018271696814102) (lf 3457327) (lf 3457327))) (node (node (lf 1335331) (lf 131950321827952) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1144031961552699476) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 6789095450437302304780) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424615) (lf 828750299346173984) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1253511) (lf 117656670355508) (lf 8117423177522647384120) (lf 1253511)) (node (lf 26941189349391) (lf 131948912164916) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698569875) (lf 140752723214348) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 7231844330904412749838) (lf 2056419) (lf 2056419))) (node (node (lf 14027071633) (lf 9060712506) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 1080963974449463350) (lf 105015642841255) (lf 105015642841255)) (node (lf 68725718605901) (lf 1022418281220735008) (lf 68725718605901) (lf 68725718605901)) (node (lf 1148555360443678910) (lf 7969786154746709934100) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805797013) (lf 1008923973335646294) (lf 10805797013) (lf 10805797013)) (node (lf 13356277955) (lf 963882478765523020) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1022431477910601798) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 1153040261929697302) (lf 3473723) (lf 3473723))) (node (node (lf 125905424130211) (lf 819750793585803310) (lf 125905424130211) (lf 125905424130211)) (node (lf 51132458688581) (lf 1144046255204073556) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389533805) (lf 738667311682322444) (lf 8389533805) (lf 8389533805)) (node (lf 3391859) (lf 891800694129475616) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548899) (lf 112159246352389) (lf 7674728330355460833316) (lf 548899)) (node (lf 6715398561535624495238) (lf 1026916379263615022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707800064226900869260) (lf 9371954915616207143002) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 1153030365653811212) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 100064484245558) (lf 7674737355146901635140) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1144037459110920244) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839052823) (lf 1022408384810631188) (lf 5839052823) (lf 5839052823)) (node (lf 2089207) (lf 8117396132835138928654) (lf 2089207) (lf 2089207))) (node (node (lf 10182981044251920580612) (lf 1144026464598868044) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717040758936) (lf 126450682986554) (lf 101717040758936) (lf 101717040758936)) (node (lf 8523571287) (lf 1022438072698765348) (lf 8523571287) (lf 8523571287)) (node (lf 3195149) (lf 6125012669280108625942) (lf 3195149) (lf 3195149))) (node (node (lf 2214813711) (lf 1144034161180262490) (lf 2214813711) (lf 2214813711)) (node (lf 1026930679425286276) (lf 126450682986574) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 5534662810227242549260) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457359) (lf 8117504225823265783834) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7158066364012550996100) (lf 95666437734446) (lf 7231979452087373643814) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 981880384600621102) (lf 11342766245) (lf 11342766245)) (node (lf 62127843418129) (lf 9372026976508780085344) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 5682272792713718054926) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3154255887) (lf 1144014369836744758) (lf 8117540284307098763344) (lf 3154255887)) (node (lf 1466419) (lf 9371864823832450269238) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1022405086409916438) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248755897) (lf 140747018665998) (lf 17248755897) (lf 17248755897))) (node (node (lf 2214797335) (lf 8322138117) (lf 2214797335) (lf 2214797335)) (node (lf 516143) (lf 1144039658134208570) (lf 516143) (lf 516143)) (node (lf 53332555800657) (lf 1022424879364341808) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178789) (lf 7674566193072293806102) (lf 3178789) (lf 3178789))) (node (node (lf 188431) (lf 125353252061284) (lf 188431) (lf 188431)) (node (lf 1646665) (lf 1080987063388209230) (lf 1646665) (lf 1646665)) (node (lf 13282160193960214593576) (lf 666609717644263436) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3318163) (lf 747685506053357600) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 1144009971790233646) (lf 8117450194722365145136) (lf 1368199)) (node (lf 1400997) (lf 123151745237044) (lf 1400997) (lf 1400997)) (node (lf 1080978823225868432) (lf 738667312957390860) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 811059) (lf 7010456380421731205134) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 119855693643834) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 981884782647132214) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1022421579353014298) (lf 120410684874907) (lf 120410684874907)) (node (lf 1711436586065756252) (lf 8117288049742616723476) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14563942553) (lf 125351037140999) (lf 14563942553) (lf 14563942553)) (node (lf 17047216302) (lf 963882476215369804) (lf 17047216302) (lf 17047216302)) (node (lf 1013430876934635680) (lf 1022431477373730878) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375413) (lf 1153022669743390742) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 1144046255204073479) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 1080983764853276756) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 6493974566855176880140) (lf 1941707) (lf 1941707)) (node (lf 3309929) (lf 7674701306558673305632) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1253509) (lf 123154362794036) (lf 8117450199120411656248) (lf 1253509)) (node (lf 34637904994319) (lf 123151745450036) (lf 34637904994319) (lf 34637904994319)) (node (lf 46734814781461) (lf 1022401787338113038) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 8117288046444081840142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 112159112151116) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 963882476215304250) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556749) (lf 1022425977802244128) (lf 68725718556749) (lf 68725718556749)) (node (lf 17248952545) (lf 8117396136133673811988) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269909) (lf 117656066375685) (lf 1269909) (lf 1269909)) (node (lf 14161600707) (lf 981896877275037772) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 140752723689542) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408193) (lf 6493974574551758274586) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 95662746583086) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 9371927891819419615318) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 6789194529629104635916) (lf 8389501005) (lf 8389501005)) (node (lf 3449251) (lf 936836690403262496) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 131950321729543) (lf 8117504231320823922724) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1144009971320078382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 9371981937213971415130) (lf 5436465223) (lf 5436465223)) (node (lf 17114718439) (lf 972854492306014220) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 963870384741597238) (lf 8117504248913009967172) (lf 1155085)) (node (lf 7583703087) (lf 131949717749812) (lf 7583703087) (lf 7583703087)) (node (lf 119311441649815) (lf 1022424877485293588) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 8117423154432903200782) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691175955) (lf 117653516173317) (lf 3691175955) (lf 3691175955)) (node (lf 11585104751532957909018) (lf 1080981565829988410) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1040475) (lf 1022413883576811558) (lf 1040475) (lf 1040475)) (node (lf 3326221) (lf 7231817313704694988822) (lf 3326221) (lf 3326221))) (node (node (lf 4228128791) (lf 1080987064797626464) (lf 4228128791) (lf 4228128791)) (node (lf 56630687948871) (lf 981902372551442510) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071983720075411622) (lf 6124958620587021942796) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424597) (lf 140747823972378) (lf 3424597) (lf 3424597)))) (node (node (node (lf 303109) (lf 981880385338818606) (lf 1153042462026727462) (lf 303109)) (node (lf 12416524453) (lf 8855446057362144362542) (lf 12416524453) (lf 12416524453)) (node (lf 101553901283135817486237712) (lf 1144039658134405220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919390896) (lf 6789077437138304417806) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 783705509597364358) (lf 112159112134714) (lf 1153042464845299792) (lf 783705509597364358)) (node (lf 3959840803) (lf 1026920777310126134) (lf 3959840803) (lf 3959840803)) (node (lf 12691792317210304249880) (lf 1022424877619511318) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 135256306548920) (lf 7674521155976508391444) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 3825410069) (lf 139646433083399) (lf 3825410069) (lf 3825410069)) (node (lf 4228341815) (lf 131949717749818) (lf 4228341815) (lf 4228341815)) (node (lf 12986944727638820388896) (lf 1022438073504071728) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309861) (lf 1153009475603660822) (lf 3309861) (lf 3309861))) (node (node (lf 270361) (lf 1080990361923141637) (lf 270361) (lf 270361)) (node (lf 7047028807) (lf 1080989262411497550) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 7010438364923710062604) (lf 893003) (lf 893003)) (node (lf 3375461) (lf 7231916398394055458848) (lf 3375461) (lf 3375461)))) (node (node (node (lf 204817) (lf 8925954100) (lf 8117504237917893689392) (lf 204817)) (node (lf 1450125) (lf 1008918473160097844) (lf 1450125) (lf 1450125)) (node (lf 1728595) (lf 1022421578413490188) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 8117261024846317568014) (lf 2056437) (lf 2056437))) (node (node (lf 9731956877) (lf 125353251864634) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 8855446061760190873654) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224362949183415074970) (lf 1022435873004388378) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 7231862348601457147924) (lf 2089087) (lf 2089087))) (node (node (lf 3959644179) (lf 8322187269) (lf 3959644179) (lf 3959644179)) (node (lf 4228259873) (lf 1035940071327039564) (lf 4228259873) (lf 4228259873)) (node (lf 9445746396616225063072) (lf 140754334236734) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3506485) (lf 8117423158830949711894) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 139646433460231) (lf 1351717) (lf 1351717)) (node (lf 6107537483) (lf 1080987063388209236) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 7674566187574735667212) (lf 1958091) (lf 1958091)) (node (lf 3285391) (lf 1153025968949411872) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1384593) (lf 126452897726516) (lf 1153035866164822072) (lf 1384593)) (node (lf 91277957943850287122137102) (lf 1026938369496236084) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995510293) (lf 1022424877082640398) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 7674584203072756809742) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 963882479503720524) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1080976068271767610) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 124805308022816) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 8117423157731438084116) (lf 3293443) (lf 3293443))) (node (node (lf 10805747853) (lf 1144031962157006934) (lf 10805747853) (lf 10805747853)) (node (lf 46734412128323) (lf 8855446073854818779212) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076771388835266596) (lf 124808529248336) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 8117288053041151606810) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 1035923578652409902) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 1008923972597448790) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 7969786150348663422988) (lf 15906676941) (lf 15906676941)) (node (lf 3391869) (lf 990879885931806752) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 6789194542823244169252) (lf 155655)) (node (lf 100617059377319) (lf 7896125293534955274286) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510062301381) (lf 9371981935014948159574) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523751535) (lf 7674674273965792755724) (lf 8523751535) (lf 8523751535))) (node (node (lf 7379454317793767374980) (lf 8926494772) (lf 8117450202418946539582) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 1080983764853276724) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762974726246480931749908) (lf 1022438071222370318) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 1153012773601722382) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1035940073407561804) (lf 12013756563) (lf 12013756563)) (node (lf 3825655849) (lf 123151745400890) (lf 3825655849) (lf 3825655849)) (node (lf 6510272591) (lf 1022418281489170468) (lf 6510272591) (lf 6510272591)) (node (lf 3178761) (lf 8117504222524730900500) (lf 3178761) (lf 3178761))) (node (node (lf 1810593) (lf 1080983766262743130) (lf 1810593) (lf 1810593)) (node (lf 97926090784102505085681668) (lf 9371981929517390020684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 140752723837016) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 7010555466210603302938) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 95661001654277) (lf 6789194543922755797030) (lf 1597575)) (node (lf 7046766631) (lf 1144009971320127534) (lf 7046766631) (lf 7046766631)) (node (lf 1712209) (lf 8855464099248444571744) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 5903624714399380570126) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155211) (lf 1035927978913873974) (lf 990899677141106756) (lf 1155211)) (node (lf 11879702673) (lf 981884780365168694) (lf 11879702673) (lf 11879702673)) (node (lf 972895731106496662) (lf 1022435872601735188) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577650871) (lf 1153029266276384782) (lf 16577650871) (lf 16577650871))) (node (node (lf 819738705199775878) (lf 123154228576334) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228341815) (lf 119855089664058) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 936839988602601510) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 1153006177068728342) (lf 3227925) (lf 3227925))) (node (node (lf 1812127759) (lf 1144037459580928096) (lf 1812127759) (lf 1812127759)) (node (lf 127008023060679) (lf 1008926169741606990) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 7674485122781442850828) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277145) (lf 7674584212968361459744) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1613957) (lf 1035923580733145134) (lf 1153022671488221232) (lf 1613957)) (node (lf 3959775267) (lf 1144009971320455214) (lf 3959775267) (lf 3959775267)) (node (lf 132506252353741) (lf 124807724097604) (lf 132506252353741) (lf 132506252353741)) (node (lf 958563) (lf 7969669057857863204878) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 5637619717) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 100063880314934) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272217) (lf 124804636934166) (lf 15101272217) (lf 15101272217)) (node (lf 1040507) (lf 7674539170375017906196) (lf 1040507) (lf 1040507))) (node (node (lf 10268893333) (lf 119852807913477) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 981896874993238092) (lf 4228309039) (lf 4228309039)) (node (lf 123709890896033) (lf 1022425979412856888) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359023) (lf 7010555464011580047382) (lf 3359023) (lf 3359023))) (node (node (lf 15100813465) (lf 1144040758115811430) (lf 15100813465) (lf 15100813465)) (node (lf 7047094345) (lf 139646433460302) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 6051225687487578062860) (lf 811083) (lf 811083)) (node (lf 3539301) (lf 7010591498306157215776) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760605869320014184452) (lf 5637570565) (lf 1153042462697816112) (lf 79791760605869320014184452)) (node (lf 1062946280492531852) (lf 123151745400884) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14430134467) (lf 1022435872064864268) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 6493974567954688507918) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 131950455947322) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 9371972910223507357750) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725987057755) (lf 1022407286104293408) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445881521099734106302) (lf 1153011674492731412) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14698111123) (lf 139646433132551) (lf 14698111123) (lf 14698111123)) (node (lf 175926021586976) (lf 8412679180088710447180) (lf 175926021586976) (lf 175926021586976)) (node (lf 1876195) (lf 124807723941956) (lf 1876195) (lf 1876195)) (node (lf 3359035) (lf 1153030366324899862) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414891845003001860) (lf 1080959575597154350) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504331) (lf 126452159529044) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 6493992581253686394892) (lf 1663147) (lf 1663147)) (node (lf 3482023) (lf 1153029267484344352) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3441023) (lf 8117396144929766834212) (lf 548875)) (node (lf 127005338427555) (lf 963865983540903982) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793800333) (lf 8486511200076538052698) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 8117450174931155845132) (lf 7449927759) (lf 7449927759))) (node (node (lf 5033271307) (lf 139646432870407) (lf 990896378606223422) (lf 5033271307)) (node (lf 7010555477762724118670) (lf 1035951066443415604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7986683991) (lf 1022401787740766228) (lf 7986683991) (lf 7986683991)) (node (lf 7986798679) (lf 8117360104038119899150) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122323) (lf 112159112527948) (lf 46732801122323) (lf 46732801122323)) (node (lf 11511025036863824265240) (lf 139646433083450) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 794703) (lf 936838889090973732) (lf 794703) (lf 794703)) (node (lf 3293449) (lf 1153042460818767892) (lf 3293449) (lf 3293449))) (node (node (lf 1810573) (lf 1144034160575987717) (lf 1810573) (lf 1810573)) (node (lf 125907840344261) (lf 117653516222542) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 140754334482524) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 7674701303260138422298) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 95666437570606) (lf 7010591501604692099110) (lf 1335443)) (node (lf 3825606697) (lf 8265123225404600696878) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192783) (lf 1035951067919859808) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363505) (lf 7674512145478718750734) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13758505101) (lf 100064484622390) (lf 8117540278809540624454) (lf 13758505101)) (node (lf 16174686377) (lf 8043699250522946633782) (lf 16174686377) (lf 16174686377)) (node (lf 1108003719927611542) (lf 140752723279892) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248985305) (lf 1153035863346249742) (lf 17248985305) (lf 17248985305))) (node (node (lf 963870385950048390) (lf 131948912164869) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309039) (lf 1080987063388209210) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 140752723427366) (lf 6510288977) (lf 6510288977)) (node (lf 3162391) (lf 7010483406417541988374) (lf 3162391) (lf 3162391))) (node (node (lf 221199) (lf 1080989262411497477) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 1144034160575987790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 6493920523659648335884) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440987) (lf 6789149504627947126816) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 95665833492485) (lf 1153025970023153712) (lf 581639)) (node (lf 1400971) (lf 112155286782004) (lf 1400971) (lf 1400971)) (node (lf 132506252353681) (lf 1022401787203895308) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 5903651735997144842254) (lf 974931) (lf 974931))) (node (node (lf 5435957263) (lf 117656670355514) (lf 5435957263) (lf 5435957263)) (node (lf 93091568007182266614972436) (lf 8265123229802647207990) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733439179) (lf 1022408385213284378) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056411) (lf 7231844334202947633172) (lf 2056411) (lf 2056411))) (node (node (lf 12416393365) (lf 123154362794068) (lf 12416393365) (lf 12416393365)) (node (lf 12819284142) (lf 1080976068271784012) (lf 12819284142) (lf 12819284142)) (node (lf 141302345441441) (lf 124806918635576) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522863) (lf 7674674279463350894614) (lf 3522863) (lf 3522863))) (node (node (lf 2617548835) (lf 131950456045680) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 1008926169741606996) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 7674539165976971395084) (lf 1958125) (lf 1958125)) (node (lf 3457383) (lf 1153022670414479392) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384583) (lf 119852807651333) (lf 855785091249979448) (lf 1384583)) (node (lf 34637904994343) (lf 8322138164) (lf 34637904994343) (lf 34637904994343)) (node (lf 981902380672499858) (lf 140754333827084) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859795) (lf 7305631307199385174030) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 139646903238714) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 9372026953419035902006) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332555767885) (lf 1022421579755667488) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249067249) (lf 8117360107336654782484) (lf 17249067249) (lf 17249067249))) (node (node (lf 10805797005) (lf 1026938371845161046) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 9371909871923351961676) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1022435875957178438) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 1153042460952985622) (lf 3522875) (lf 3522875))) (node (node (lf 15369281699) (lf 8412535048407959912494) (lf 15369281699) (lf 15369281699)) (node (lf 51132727140421) (lf 139646433460308) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 1153011673955860492) (lf 7584194637) (lf 7584194637)) (node (lf 3424627) (lf 1153030366995988512) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926167047) (lf 882795693897973796) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1035923578652573742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132620) (lf 9371972930014716657754) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 8117504218126684389388) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 100064618463286) (lf 891820485338775620) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 1144039658134208564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748167) (lf 1022413882368851988) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023655) (lf 1153022669206519822) (lf 2023655) (lf 2023655))) (node (node (lf 10182981059645284720644) (lf 5637783557) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638576050203) (lf 131948912214074) (lf 34638576050203) (lf 34638576050203)) (node (lf 745559) (lf 124805576458276) (lf 745559) (lf 745559)) (node (lf 3244301) (lf 6493947550754970746902) (lf 3244301) (lf 3244301))) (node (node (lf 4228128795) (lf 1026943869269082208) (lf 4228128795) (lf 4228128795)) (node (lf 1026932878448541828) (lf 131948912214094) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 5682236762817187397644) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 1153035864151556122) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 95666571952174) (lf 8117423167627042734118) (lf 1089541)) (node (lf 11879653543) (lf 9371927869829187059758) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192777) (lf 1144037459111149664) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419117745) (lf 5903633721598635327502) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 43433863536651) (lf 1144014369366392839) (lf 972891875701358672) (lf 43433863536651)) (node (lf 3691421747) (lf 100061195911222) (lf 3691421747) (lf 3691421747)) (node (lf 103971162662587912732344344) (lf 1022407285433204758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140753999134936) (lf 5682272796012252938260) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 3825410071) (lf 8926494798) (lf 3825410071) (lf 3825410071)) (node (lf 8523341871) (lf 1080990361923141690) (lf 8523341871) (lf 8523341871)) (node (lf 53332555800609) (lf 1022425978875985968) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195173) (lf 7969714098252183502870) (lf 3195173) (lf 3195173))) (node (node (lf 516119) (lf 1144039658604183652) (lf 516119) (lf 516119)) (node (lf 4899528773) (lf 123153624596558) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 5682272791614206427148) (lf 909421) (lf 909421)) (node (lf 3375457) (lf 1153012774809681952) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 1144009971924451374) (lf 1153029268558086192) (lf 1630343)) (node (lf 1400973) (lf 139646432919604) (lf 1400973) (lf 1400973)) (node (lf 1080987069898653840) (lf 1022408384273760268) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 679987) (lf 7231817309306648477710) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 119855827861562) (lf 3288604689) (lf 3288604689)) (node (lf 31339772698647) (lf 9371927874227233570870) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820241098) (lf 1022424877887946778) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1711436586065690716) (lf 720657311219318804) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14564139161) (lf 126450682986501) (lf 14564139161) (lf 14564139161)) (node (lf 139650796011694) (lf 981896874993287244) (lf 139650796011694) (lf 139650796011694)) (node (lf 1153045214430691488) (lf 1022435875420307518) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3391797) (lf 7231979443291280621590) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 1144046255808168048) (lf 11476983971) (lf 11476983971)) (node (lf 972891882211819716) (lf 119855089664084) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941675) (lf 6789122472035066576908) (lf 1941675) (lf 1941675)) (node (lf 3359083) (lf 7969849211738563002400) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1384581) (lf 125353251864628) (lf 1153029269094957112) (lf 1384581)) (node (lf 34637770711055) (lf 131948912214068) (lf 34637770711055) (lf 34637770711055)) (node (lf 51133264076869) (lf 1022405085873045518) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 720654012684435470) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 112159246368844) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 981896874993221690) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977997) (lf 1022431475360464928) (lf 123709890977997) (lf 123709890977997)) (node (lf 141304291786976) (lf 1153022669609173012) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 14832328853) (lf 117656670666838) (lf 14832328853) (lf 14832328853)) (node (lf 14161633475) (lf 9371927886321861476428) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 140754334302278) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 7010483408616565243930) (lf 3440961) (lf 3440961))) (node (node (lf 56628003282983) (lf 963865983540740142) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939109294114947140) (lf 8412724221582542372950) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177957) (lf 7010555458514021908492) (lf 16175177957) (lf 16175177957)) (node (lf 3187075) (lf 1153035864554209312) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 9060712453) (lf 936838889426518052) (lf 1597573)) (node (lf 1384489) (lf 981880382318870574) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 1080983765658763354) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 1153042460281896972) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206973497100812292) (lf 981884783251111990) (lf 936856481612562500) (lf 1206973497100812292)) (node (lf 7583703081) (lf 1144046255204073524) (lf 7583703081) (lf 7583703081)) (node (lf 135804250415255) (lf 882786899080019988) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 1153025967741452302) (lf 17114783959) (lf 17114783959))) (node (node (lf 5838921751) (lf 117656670355534) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 117656066375738) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8523538511) (lf 1022418281623388198) (lf 8523538511) (lf 8523538511)) (node (lf 3162383) (lf 7305604289999667413014) (lf 3162383) (lf 3162383))) (node (node (lf 270359) (lf 1080987064931844192) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 1008923970718318670) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108012517094375590) (lf 6493893502061884063756) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490133) (lf 6125057710773940551712) (lf 3490133) (lf 3490133)))) (node (node (node (lf 565253) (lf 1008901982968873006) (lf 7010591507102250238000) (lf 565253)) (node (lf 12416589993) (lf 1008901982364893230) (lf 12416589993) (lf 12416589993)) (node (lf 101553901350691461298454544) (lf 1080990362728530022) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445818464107209818288) (lf 7010438366023221690382) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 79174434898054) (lf 112159246352442) (lf 140751447851088) (lf 79174434898054)) (node (lf 3959840787) (lf 1080963973643878454) (lf 3959840787) (lf 3959840787)) (node (lf 15101272279) (lf 1022425977131155478) (lf 15101272279) (lf 15101272279)) (node (lf 140753998905528) (lf 7969669061156398088212) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 5972893717) (lf 139647037456462) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 1144046255204073530) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961617) (lf 124806381764656) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162407) (lf 7674584207470803320854) (lf 3162407) (lf 3162407))) (node (node (lf 270353) (lf 1080990363466727526) (lf 270353) (lf 270353)) (node (lf 5436416069) (lf 1144039658134208590) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 7231799293808627335180) (lf 892971) (lf 892971)) (node (lf 3391845) (lf 7674638256163890004000) (lf 3391845) (lf 3391845)))) (node (node (node (lf 335889) (lf 112155286732805) (lf 936845486496284720) (lf 335889)) (node (lf 1941681) (lf 1144026463994478644) (lf 1941681) (lf 1941681)) (node (lf 5839167571) (lf 1022424876948422668) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 693632414920163342) (lf 2007267) (lf 2007267))) (node (node (lf 10805715087) (lf 126452763508794) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855638) (lf 1008906380411404342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020317460381850) (lf 1022438072027676698) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529086) (lf 7305649324896429572116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3959644171) (lf 8926494804) (lf 3959644171) (lf 3959644171)) (node (lf 3825606689) (lf 1080976068271833164) (lf 3825606689) (lf 3825606689)) (node (lf 827491) (lf 1022425980218163268) (lf 827491) (lf 827491)) (node (lf 3522869) (lf 855766399552307222) (lf 3522869) (lf 3522869))) (node (node (lf 55528894275619) (lf 139647037456508) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758980291) (lf 123153624596564) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 8117288045344570212364) (lf 1958059) (lf 1958059)) (node (lf 3375473) (lf 7305793446681575456800) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1646737) (lf 131948911951877) (lf 990893080071340088) (lf 1646737)) (node (lf 91277957943849737030778894) (lf 1080981565829988404) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135043605) (lf 1022425976594284558) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564565) (lf 1153011674090078222) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161191059) (lf 1008918475643289676) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1144026463994478650) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160135155916) (lf 140752723378208) (lf 123160135155916) (lf 123160135155916)) (node (lf 3416479) (lf 7674728321559367811092) (lf 3416479) (lf 3416479))) (node (node (lf 1319061) (lf 1008926172224684122) (lf 1319061) (lf 1319061)) (node (lf 55531042021443) (lf 1008918475039309900) (lf 55531042021443) (lf 55531042021443)) (node (lf 134705543946405) (lf 140752723771472) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195205) (lf 720660609754202138) (lf 3195205) (lf 3195205))) (node (node (lf 88858040197222780681601030) (lf 95665833590830) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 9371954913417183887446) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941733) (lf 8117360102938608271372) (lf 1941733) (lf 1941733)) (node (lf 3416479) (lf 1153042461624074272) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548871) (lf 3359103) (lf 792723701350400036) (lf 548871)) (node (lf 127005338443943) (lf 8043699246124900122670) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724033677) (lf 1080981566635507798) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 828739304229896204) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 9060712500) (lf 1153029269497610302) (lf 1138699)) (node (lf 131404458762415) (lf 119855089664052) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762974726248130400518164) (lf 124804100063246) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800679) (lf 6789194530728616263694) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1080976068271767557) (lf 14161240211) (lf 14161240211)) (node (lf 3825655833) (lf 126450682937402) (lf 3825655833) (lf 3825655833)) (node (lf 8523620439) (lf 1022421580024102948) (lf 8523620439) (lf 8523620439)) (node (lf 3211529) (lf 1153035863748902932) (lf 3211529) (lf 3211529))) (node (node (lf 1220749) (lf 119855089664005) (lf 1220749) (lf 1220749)) (node (lf 97926681079912863791333380) (lf 1080976069077368908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 120953259188316) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 8117360110635189665818) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 95666437521454) (lf 8117360117232259432486) (lf 1204363)) (node (lf 3288670245) (lf 8855401021365870575662) (lf 3288670245) (lf 3288670245)) (node (lf 53331750412365) (lf 1026943868665102432) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 6051198666989325418510) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758472331) (lf 1080963975053443126) (lf 1153042464039993412) (lf 13758472331)) (node (lf 16174686383) (lf 1144014369366425654) (lf 16174686383) (lf 16174686383)) (node (lf 1108004270019068054) (lf 1022438071625023508) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249001689) (lf 1153030365788028942) (lf 17249001689) (lf 17249001689))) (node (node (lf 963853893275631750) (lf 123154362794062) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341807) (lf 1144034160575987770) (lf 4228341807) (lf 4228341807)) (node (lf 6510321753) (lf 1022431475763118118) (lf 6510321753) (lf 6510321753)) (node (lf 3277077) (lf 6125039690877872898070) (lf 3277077) (lf 3277077))) (node (node (lf 4228079639) (lf 1144037459110920199) (lf 4228079639) (lf 4228079639)) (node (lf 127008023044291) (lf 1035947767908483150) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 639588119879991308) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293529) (lf 8117306070738196004896) (lf 3293529) (lf 3293529)))) (node (node (node (lf 122887) (lf 1035923580867362862) (lf 7674701315354766327856) (lf 122887)) (node (lf 3959775243) (lf 100060793061428) (lf 3959775243) (lf 3959775243)) (node (lf 123709085556881) (lf 124809066274904) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 8117243010447808053262) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 8926167098) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 1144014369366638646) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 140752723296278) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007707) (lf 6493974571253223391252) (lf 1007707) (lf 1007707))) (node (node (lf 10805780631) (lf 119852807913479) (lf 10805780631) (lf 10805780631)) (node (lf 69823216672815) (lf 1008918473160114252) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345474209) (lf 936849884207251512) (lf 141302345474209) (lf 141302345474209)) (node (lf 3408175) (lf 7674638250666331865110) (lf 3408175) (lf 3408175))) (node (node (lf 15100813457) (lf 1144040758250029158) (lf 15100813457) (lf 15100813457)) (node (lf 7047159881) (lf 981902372551442516) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 6125012663782550487052) (lf 811051) (lf 811051)) (node (lf 3359079) (lf 7674674284960909033504) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1106053) (lf 8926167092) (lf 140749300367408) (lf 1106053)) (node (lf 1433647) (lf 125351037091892) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1022438071088152588) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 6789122473134578204686) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 8321974277) (lf 14026940557) (lf 14026940557)) (node (lf 135802505339063) (lf 1035927978175676470) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398294605) (lf 1022408385615937568) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153061709118619838) (lf 7231916391796985692180) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14698111115) (lf 139647037456468) (lf 14698111115) (lf 14698111115)) (node (lf 175925618933792) (lf 8486466156383682871372) (lf 175925618933792) (lf 175925618933792)) (node (lf 1892579) (lf 140752723673156) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 8117504223624242528278) (lf 3391803) (lf 3391803))) (node (node (lf 10773348927599102173188) (lf 95665833541678) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1679437) (lf 1144040757645852756) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 7231862344203410636812) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539313) (lf 7674737335355692335136) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 828752498369429540) (lf 286739)) (node (lf 127005875298467) (lf 981880382318821422) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132676) (lf 8855446081551400173658) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 1153029266142167052) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 139647037456436) (lf 1153042463637340222) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1080987063388209204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973401623) (lf 1022405086275698708) (lf 5973401623) (lf 5973401623)) (node (lf 7986798647) (lf 1153018271159943182) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 1144026463994478597) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639145) (lf 119852807913530) (lf 12416639145) (lf 12416639145)) (node (lf 1040481) (lf 1022431475628900388) (lf 1040481) (lf 1040481)) (node (lf 3326217) (lf 140747421319188) (lf 3326217) (lf 3326217))) (node (node (lf 990879889287708812) (lf 1144034161046044762) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 918844288368394372) (lf 119852807913550) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 17181728872) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 1153025968546758682) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 95666571788334) (lf 828753597881057318) (lf 1597587)) (node (lf 7046832169) (lf 8412697177994545545262) (lf 7046832169) (lf 7046832169)) (node (lf 62127843418185) (lf 9371981940512506298464) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 666610817155891214) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1679501) (lf 100064618840118) (lf 1153042464174211142) (lf 1679501)) (node (lf 16174686353) (lf 8265060179407863906358) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 140754333892628) (lf 1777753) (lf 1777753)) (node (lf 17248985273) (lf 1153040261392826382) (lf 17248985273) (lf 17248985273))) (node (node (lf 1253401) (lf 131950321729614) (lf 1253401) (lf 1253401)) (node (lf 516151) (lf 123153624596538) (lf 516151) (lf 516151)) (node (lf 6510288929) (lf 140754334040102) (lf 6510288929) (lf 6510288929)) (node (lf 3211543) (lf 7231844335302459260950) (lf 3211543) (lf 3211543))) (node (node (lf 516123) (lf 1080989263820882020) (lf 516123) (lf 516123)) (node (lf 1035945575462789254) (lf 1026943867054456910) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282128667113555558440) (lf 7231790286609372577804) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473755) (lf 7305658338692754096160) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1171591) (lf 95666438111278) (lf 7674728336952530599984) (lf 1171591)) (node (lf 11745452195) (lf 5234966580) (lf 11745452195) (lf 11745452195)) (node (lf 1080987069898653896) (lf 1022405085738827788) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 974899) (lf 6051225688587089690638) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 117656804573242) (lf 2214731789) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 8486484158687564480566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510733439131) (lf 1022413882771505178) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020088513050675347548) (lf 7674566191972782178324) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14563877013) (lf 125351037140997) (lf 14563877013) (lf 14563877013)) (node (lf 139650796011694) (lf 112158508171340) (lf 139650796011694) (lf 139650796011694)) (node (lf 141302345375905) (lf 1022424880303865918) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244337) (lf 8117396137233185439766) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 1144046255204073477) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1026940568519524436) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 6051252709085342334988) (lf 1941731) (lf 1941731)) (node (lf 3211625) (lf 7231979448788838760480) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1646727) (lf 119855693643828) (lf 1153025970560024632) (lf 1646727)) (node (lf 26941189316623) (lf 139646433083444) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995625029) (lf 1022398488803180558) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 7674566188674247294990) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252850316) (lf 139647037456442) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100617327796375) (lf 1144014369366966326) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 1130507970812559392) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249067233) (lf 1153018271562596372) (lf 17249067233) (lf 17249067233))) (node (node (lf 1319067) (lf 1035945571099918422) (lf 1319067) (lf 1319067)) (node (lf 14161584323) (lf 8265123241897275113548) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971941) (lf 1022438074980466758) (lf 59930430971941) (lf 59930430971941)) (node (lf 3350935) (lf 140747555536918) (lf 3350935) (lf 3350935))) (node (node (lf 15369314469) (lf 8855256906177794457646) (lf 15369314469) (lf 15369314469)) (node (lf 44535388872717) (lf 8855419057754612645974) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 7010510422517748121612) (lf 8389501029) (lf 8389501029)) (node (lf 3539315) (lf 7969930276531855818784) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1138821) (lf 117656804573189) (lf 1153029267752779812) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1080959575597367342) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854107422429315212) (lf 8855473103149164445786) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 936825695286984716) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624369291) (lf 100061195714565) (lf 1153030369411907652) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 126452159529012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 1022418280415428628) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 7231979438893234110478) (lf 2023639) (lf 2023639))) (node (node (lf 83572884127876) (lf 8926167118) (lf 83572884127876) (lf 83572884127876)) (node (lf 11584834533905444192282) (lf 139646433132602) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8523571279) (lf 140752723410980) (lf 8523571279) (lf 8523571279)) (node (lf 3260685) (lf 6789095455934860443670) (lf 3260685) (lf 3260685))) (node (node (lf 270363) (lf 1026943869403299936) (lf 270363) (lf 270363)) (node (lf 1026932878649892996) (lf 8322187342) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1108016365720846534) (lf 5903597691702104670220) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 990876587396923418) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106501) (lf 95666437783598) (lf 1153025969352065062) (lf 106501)) (node (lf 12416524455) (lf 8412724199592309817390) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192721) (lf 9371981942711529554020) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837136) (lf 6124994650483552600078) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5301985295) (lf 1144014369970962486) (lf 1153040265822011472) (lf 5301985295)) (node (lf 3959857203) (lf 981884780365332534) (lf 3959857203) (lf 3959857203)) (node (lf 12691760790363645214744) (lf 1022408384944848918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140753999134904) (lf 5903633724897170210836) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 5972893719) (lf 9060712526) (lf 5972893719) (lf 5972893719)) (node (lf 1040447) (lf 126452159529018) (lf 1040447) (lf 1040447)) (node (lf 53332555735073) (lf 1022431476434206768) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227941) (lf 8117288050842128351254) (lf 3227941) (lf 3227941))) (node (node (lf 516111) (lf 1144039658134208519) (lf 516111) (lf 516111)) (node (lf 5436416071) (lf 1144037459110920270) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 5903633720499123699724) (lf 893027) (lf 893027)) (node (lf 3490145) (lf 6789194540624220913696) (lf 3490145) (lf 3490145)))) (node (node (node (lf 204807) (lf 100064484048948) (lf 1153030368069730352) (lf 204807)) (node (lf 1450149) (lf 112155421147188) (lf 1450149) (lf 1450149)) (node (lf 1080987069898621072) (lf 1022413881831981068) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 111830139851395718072385586) (lf 7305604285601620901902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 123154228576314) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 8412724203990356328502) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020867820241050) (lf 1022425977399590938) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 14020088513050675347548) (lf 1153009475469443092) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7969822190145161576596) (lf 131948912214021) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228325425) (lf 1008918473160163404) (lf 4228325425) (lf 4228325425)) (node (lf 1153045214430625952) (lf 124807321288766) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3424565) (lf 7674701301061115166742) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 139646433460229) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1144034160575987796) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 7010483400919983849484) (lf 1958115) (lf 1958115)) (node (lf 3391851) (lf 8117423164328507850784) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1646725) (lf 125351036878855) (lf 7969930289725995352120) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 139646433132596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133264076821) (lf 1022408384407977998) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566565) (lf 1153009475066789902) (lf 8389566565) (lf 8389566565))) (node (node (lf 10134659219) (lf 963882476215304197) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1008918473160097850) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 1022435873407041568) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 7231979442191768993812) (lf 3162371) (lf 3162371))) (node (node (lf 1269901) (lf 117656804884566) (lf 1269901) (lf 1269901)) (node (lf 8338874188302428700867) (lf 8412724216084984234060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 1022435876628267088) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473729) (lf 7305631313796454940698) (lf 3473729) (lf 3473729))) (node (node (lf 56628540153895) (lf 981880382318657582) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344237589254090412032012) (lf 8486511197877514797142) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177933) (lf 7231916387398939181068) (lf 16175177933) (lf 16175177933)) (node (lf 3219847) (lf 8117540257918819696672) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 8926494727) (lf 972867686445547556) (lf 1138823)) (node (lf 2751782949) (lf 1008901980485746734) (lf 2751782949) (lf 2751782949)) (node (lf 5436465167) (lf 9372026973210245202010) (lf 5436465167) (lf 5436465167)) (node (lf 17114718383) (lf 140746884448268) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797105876965343236) (lf 1008906381015384118) (lf 1153035866970128452) (lf 9887797105876965343236)) (node (lf 7583703057) (lf 139646433460276) (lf 7583703057) (lf 7583703057)) (node (lf 118211661586583) (lf 1022425976996937748) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 7305793436785970806798) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546404981246148614) (lf 117656804573262) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104749883086422042) (lf 1008926169741606970) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 712783) (lf 1022421580158320678) (lf 712783) (lf 712783)) (node (lf 3211535) (lf 7674539171474529533974) (lf 3211535) (lf 3211535))) (node (node (lf 4228128783) (lf 123154228805728) (lf 4228128783) (lf 4228128783)) (node (lf 98531217785703672605851654) (lf 1080981565829988430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 7010402336126691033100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 6493992592248802672672) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1155205) (lf 1008901983103090734) (lf 7674674293757002055728) (lf 1155205)) (node (lf 1400875) (lf 9371954891426951331886) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461164236816) (lf 9372026979807314968678) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1153054011731607728) (lf 7231799294908138962958) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 783705509597364358) (lf 5234966533) (lf 1153042465382170712) (lf 783705509597364358)) (node (lf 12282388643) (lf 100063880265782) (lf 12282388643) (lf 12282388643)) (node (lf 14564384969) (lf 1022431474689376278) (lf 14564384969) (lf 14564384969)) (node (lf 140753864687800) (lf 1153003977911222292) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 3825475609) (lf 117653516222469) (lf 3825475609) (lf 3825475609)) (node (lf 4228341807) (lf 139646433460282) (lf 4228341807) (lf 4228341807)) (node (lf 141302345474265) (lf 140752723509296) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559))) (node (node (lf 794657) (lf 126452159528965) (lf 794657) (lf 794657)) (node (lf 5973286981) (lf 126452159529038) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 7674521151578461880332) (lf 909411) (lf 909411)) (node (lf 3424613) (lf 8117360113933724549152) (lf 3424613) (lf 3424613)))) (node (node (node (lf 598033) (lf 112159112134708) (lf 1153035865627951152) (lf 598033)) (node (lf 1351821) (lf 5637783604) (lf 1351821) (lf 1351821)) (node (lf 6107603027) (lf 882782501033508876) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 1153006176531857422) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 126452897726522) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091763) (lf 9371954895824997842998) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810525) (lf 124804905369626) (lf 1810525) (lf 1810525)) (node (lf 141304358953151) (lf 7674584206371291693076) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6107389979) (lf 9060712532) (lf 6107389979) (lf 6107389979)) (node (lf 1441185969377509408) (lf 112158508220492) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 843875) (lf 1022431477776384068) (lf 843875) (lf 843875)) (node (lf 3408183) (lf 1153025968278323222) (lf 3408183) (lf 3408183))) (node (node (lf 55528894308389) (lf 819750793317351470) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698520779) (lf 1144037459110920276) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 720652913172807692) (lf 1859787) (lf 1859787)) (node (lf 3408241) (lf 7674728328156437577760) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1384601) (lf 131950321729588) (lf 1153042463234687032) (lf 1384601)) (node (lf 105015240155307) (lf 117656066375732) (lf 105015240155307) (lf 105015240155307)) (node (lf 102762974726248130400632900) (lf 936826794463068174) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 7305658328797149446158) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111059) (lf 1008918475777507404) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 5637783610) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510305359) (lf 140754333990944) (lf 6510305359) (lf 6510305359)) (node (lf 3514795) (lf 8117450179329202356244) (lf 3514795) (lf 3514795))) (node (node (lf 14832378005) (lf 1008926172358901850) (lf 14832378005) (lf 14832378005)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820260036) (lf 990910671921840216) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227973) (lf 1153009475872096282) (lf 3227973) (lf 3227973))) (node (node (lf 88859811084653856798556166) (lf 1144009971319914542) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 8486529212276024311894) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941709) (lf 1153018271025725452) (lf 1941709) (lf 1941709)) (node (lf 3441021) (lf 140748226625568) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p28452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213a766cecd0ae23b528e6c323066a2764372c6170dc9472e05b8934a393207c01a8db3013a1c4c3fb870700ca0c2c16588e90ea61b2412088090eca0c62854c03f008618e42ee82649b67010401f80451b6615c46d743819382257402285a3070242a28e3d01100ce006c03a8215238b18641538638a2eb03240638dcea103010c02285a307024052808d011115a470432c90750422185431b859712ba01148de89b300e2005c033801d00ee1b0449a80bf075242048ae91bf13b14206108884f008a111425e890d0d7a0e0c171917513b20cd405b8e96a02301148de9011136541d630a8598a0230b4c44280730086011403a830306264204808857120e9470636091c113b21a4c8ae51c388aa1dc28e0c9350a1614744cf89751dbb1a5c25e86b49db301040218ee31dba162c76c51bd8aca46f28dfc99f0a1624d28dec6830afd46ee3f287c0a373182c2c647098fe21c24032443d887a356e6ad8064a31b01948c681e0a36f1efc3f987fea36b052404251b3850208528d8c31101091cb63fa872ca35f1314042473582a21cd23f5c7fd0fd6195a385c70b00c946a68d48113235b1e8c391c7f70e4546ae2758b7ea3530efc25d51a780ca02748d2cd2f0e0d468627291a0a3472f342798b6ea34313ac2748b56a33f467c8d08b7d09ce2f728d0c4e109c62d7a8cfcc1116e613b45ea4d8d8a5636328cec44d0109466e343868f15dd292615b82b91491466616e880d0ec31fcc3b051938fe61fb432b47558ffa1d5238ec7f50e3946161a8828e9ad334646b48c209b231f343b54d75984213fc5e24d69981614445e24d2f8fee1c4a68ccd190a26461268ccbf10a3a2eaa46fc1530e6b03a404246c18e6a466433586630bb2196c31c86370d6e464c11e80ed0d82237c042910b00aa166469789c28d831b0446fc043008a364468c85711ad11b06076865b0cc61adc11e82992326021488585d90cd6198c2cc80550cee17bc32d86b706021b2c3608d2f11be271c19583610f6e1b42697cd911a5e162c6ba51998cc6176432d8637232f0f4c35a519581d602128c9c6630cb61ad48c8c1550d6d1cd632d86630e6a1ada8c7c06503c6463687e87068e171c2c08987db0e4d462625d912580ca44943d24d5b8e121fc43cb4c6d855e021239ad1890d96198c2ec865b0c4218e431b86b5047a03b41e9815523163644153825b04ae31b468c8037045646342d987cf0fee1cd40f181cd062634bc171910b1ab60cd4420518d87760f046ba8d6900aa011404247378fe21cda8c5c9b5137202128c4c66b0bb2196c31c82570b0143268648360a30f055404251858a2e2e828c1c2a70c320a4a8c0c2ff05ee03fc0a48126a2d71b3426c84d70bb645aa8bfd16509b6179c2358469049a45f61258032a2f703ac0e4808108ad45e60b781791fad45de3b6877b0f6145d6365869b0c361b928b9c0e9039145c60aa823d01da02128b7c77b0ed91f363f287cca26b172c89a876aa2671b2419e9132900f201c3b286dd8d8a1b743278318a2db11543fc516b8cce1baa8b4c6c9064a44ca879c6c90652057c8b4831b0b9243ca8b4c329219516462af8590a2cf037c05e51658bbe19b426d5163873616328b0d12500c9457e2fb86368fb31f642e5515d8c2e1b8a8adc69d0dc51bf637e87faa2b310a431447038e061fe436847ab90121eaa8abc6170dd11ede3fd87fd0ee51bfe37f87b6895703fc09644a58956199c25243478c221b1434583470db91b3e36286cf22ab1d348a9c6c50d0e182c36e46d98cf21b628a8c34b0dc9453e1198580a29b159c2b582148fab1c0c3ea85caa297172c3fc88090fa945261f083dd00651f2e3e5880ca28f15a42b58032a28b20043c7c7e50f1d450e3fd87fd0fbd450686387dca27f181489ec6c50db944ee05782648e9b44ac40347018e021d3289cc58f0e921f2e3f987ca8b230e6c2c851378b961ebc89ac7e50fb144ce15c8318a263052c092512f88c612b2896c7ab225720243fc51298fca1d2a893c0f7022d44963ed870aa2470b04339810305f144861b583aaa23f010c11981cf03e144761728312a237118c26b40fb81fa03ec3395119824a1a9409351178cd219c42515115a22a3edc1188fc0a22b08b41178fcaa227159c2c985e6a21f015488751119fa20eec7ec510da21a3f8c1de8ff29fbb3f747f583b51fc53f761dd83c11fb9443e1b883a8a21b0f141e08fdea20709248814f9d9f3a3ecc10f8fa89f3b08941158f9ca217014c11b8084a2130d3430f8350a20f09242ff910587be179a881c61d052144067ff86231fe943fe2b386cb0d3619ca87ec7f70e6943e611990f8a1f705440e450f980a6073c10b50f780a608d410c4001801a000c0008065073a1c143c2c7f50f0943d62208084a1e7195426550f1a1da1b5c877c7f90e061d943f483190b8e195a876c5b70b7a195c18c87ed0fe61da2875c079098d43a623186cd09ba0f8c1d5445590121d92227c44f00fa1152873c42707b20fe2872c30306c5438e2ae84ed0be20e0c24382c70af543862b2857ea1bf1a9433950dd8d9a0f7c26d47798e021de286dc3d10d6943660af8320a1af1b542de8318a19f0c6c32490cea1ab202c869c7fd0ecd434615b8318a19f0c742de86d0a19b0dac1e486830725432e363815f063943263b890c79012201a862c69f0dd5) (ReplayFast.packedGroup 6 0x1d142f788da8007023402291bd0d82000c033876d8fae1b0c43a882710b617bc33b8611103d019e033807500361ed41098703008a46f43b6806700ea006c1098043008a22cc42989b5138a0d3c476832d0aba183c34781fb20664004120857122d236442c747b58d3215be8ae888a8007023402291bd00ce006c03a800304261c0c2b786db00e601d4189834f0cf61f5c3da87c1860641ba3dac8a1114617bc389456f80ce01d400d800304261c0c03983130d821db4459834f10a62714196856e8edb1a4c1a686e48ecb09048b446d38d861b4a3a2c24121a11c0e34a9074800702343618045237a1a6400187030eca210446d87d70e891d960dc808d0bde19ec361803f00861f5c3f686d10ff21fec40487fd0eca1dcc1b2829904ca172c11f90d111b91c0e360869922ba01148de89b50d821a648ae87028e9709442f34703811a17bc33d86c310a623b412082b7064e1c0a001c699011a1b0c02291bd0d82000c420915d136a0cd446d87458c2201148de8241056e0c643b5876d0fca1dec3a5881122a626ac83a85cb03e60a6413b45cb8c2a18e2001c08d0b961d143eb85ef0aba19ec3618041007e00d402180450c421fb47d590171dca37b43688139019e20043fd87e50ffa1f043b98577078242a414c8361061216c43e887d30fe21ecc38a870d013a000c03247458d8202342e586990f6a1b9442988ed064e1d123dac3230d8202342e5869922ba1d162f7855d0cf61b0c42988ed04820adc18c876510121eec3a987f90af60b3c36b847b12c5172e04686c10f6a1a642e58744903f0904403c6d12256201a3a2c6c3008a1d143eb881e8e8b42a414c86e510a623b41938744903f42442b890868f271f943c945cb8d321b942f7867b0fda172c85447ed8e261f5e19a832b1059172e2f7855d0d86214c476832704a2172a2c4c3370e250fae2f7855d0cf61b0c01f804511da16244298241056e0c641eb876510121eec3fc85750dae137c1f5841712211ed604687d70ae242a414c83230bde010433d86c30f6a3c3a381c3190e061d923ebd0a905320c8c2f78041008a19ec3618f030f6b1b441638749900a1de41b0474591da27144298241056e0c6483a876b03e61f9449c874b0c2609da389c6c322aa1b422e5c03f008a16241eb85e70c5e24e420985ca8df311e48d445cb87b224422c4c8ed10a6090415b83190c1e44d22b9c2c30ce515be0fd830320590e0601f8043054e0924132435f856a0c0c16d4317a2521daa13dce67058e38920fcc60f0d1e07ec89c827a83bb20243a240bf8706358a046c08d0086345c0468045237a26cc6b385711b1d02d610f8d2a81434694032408da38a472c80889c1109e183c02291bd136647044ae86c10cb207e404680a121022214713810f109e06e440f803f006a01148e690a9016a0a6413c874510121ed405f838308f211ec48681dd0486034c29d899f088a13ec20c424380ca469405141dd80e200fc00b8067008602ec6cc40bf80e2005c0338043008a02ec73c40a1938222148548299054e213c8e6860f016a472c0dc80710082005c03382790e8a20243b880a1017e15c405d8e2e817f01c4020801700ce011405d8e2a816b090447440a1858e0d7a046c885011a471405a86f9014102d6038801700ce02fc0ee40a183f2028442780b503f20284427824320222704307807500ce006c10a808d008a46f44d991c1070222144ae86750cb2157440f803f006a010c3608e27021e4734032870721521fdc14c871304f21d243f987ed062e0e0c23980a31bd6378c62985890cad0c5e0218045202d02360fc80a1008a46f44d991c120220e044e0888512ba196401f86c11bce42a414c82a7109e183c8e682431c3609e43a2874710121ff43b887670fae0234163835f062e368406b80cf03860e0c2b88e17133e11144864317910a02344ae810f058e207c01f803500ca1c1c3fb8713062e0e0c23c85710146381a18bc03f008a0c5c62f831911d10c5e045831711d102362ae80411b6602342b785710ae632ac2e5456f8aba01040228c9d1e0215bc2e54e1ba1520a9c42780b5816a24d20fcd01113824704442895d008a46f44d98041008616940ef8ee3202a11e480f86b10612403a050c88501421be40fc4de7910a1be615b88e8814301c400b80670142077485482a7017d07760ee803f008636640678e6083bb00fc021917481434704442895d008a46f44d9881f007e00d40ee8de71d9a0b1c0868da107060df423c8571002a1be43f887150142381e70386b11c35368685482a700e200fc00b8067008a3b640678da09db301c400b8067008a02fc7354ecd808201146d980cf1d99379e01f80450192031c6ec85711bbd07e68e38045237a26cc8e0901107022704442895d0cea196440f803500861b048e591c903f2213c30c86391bce043c03287070fee1c4c76c8383202d3b6601f8035002e019c021809f22ce36626f3c067003a01dc1d58ed883f340444e0888512ba01148de89b3103e00d41338e27021e043403287050e0e1fd43fb86f70e26027401f8035008601146f38de306fa07e400a4e2780e2010400b8067008602fc71351c9a1520a9c42791cd109e22140ee881f00e200fc01a801700ce01148e4810f021a019438287070fea1fdc37b8713002a02741be8da1817636828e5d1cb238a)) (q (ReplayFast.packedGroup 6 0xc6a8f2c0790561478e08e869123bd478607f8126a3bf0c0c15a82dca3bb2c242138afaa3b719e436947d98d3e187c3ec51d9819e028a8ebc15f063d47561c1857a8b3b1a0c2ce51d38be62dea8e8c6930dcd473e047803283f302dc0fc51cd8d1e1a4460151cb828a04928e4c55f0d1e464a8e3c67b0da5470605b861304f140de0fd9036a3730ae418d51b3829604aa819c75d0cad086611b8218959701e422c4abd957a40cc3778acaa35f09842f351a9828e04928d2c5fb0725460e1ef9156a303117423f517f87be13e426d4d5b9ab610ea8bac80b0dfa1b5a8b3c5ef0cee1b5a568c3df15a1167634a859ca2cb0dbc1c751638d36186c37151578bfe02bc20a459d8b2e16742e6861d1dc6455c109515d8e9a02328adc79d1005455e0e78580a2ab0adc8a7515186d60ea28a7c08d229b45b418d51398c361a6c1e68596a26b06447af51319fea3fb420e8e76a25717ec1c690e0a24f024405d51218292049288ec23d0625446e1498295049e085a88cc091018535662f88d58a1e344b436b50ed89f6156a396c11f0e5a1bea874c2490bcd438e0489000a1b3024405e50d78c3e434634986e2957b2af456d50cf8c3e3c02866c61f0dd1431615b8320a15317cc36b4abd8a1a2af2843c0e101812b4627a84d495972b2c819869d0dc6176c55e85190a1a2b4456d908188c613dc26a50759cee066c725506f805e0492819caed0a462af2816c0ff0249407e25284a308ce049280bc46309a935661c1857495973564565501581be03026acc51f1579216e37b86fa848700dc12148098d9a45fa3fec6c321e11fde36190d68feb19fc87147f3854a35623f8c56510b51fbe3da91808b7316e487647e98d86433a2bfc5650afd07e62af81f88fcb1a348b147e380aa43a23edc6c921b11b4633386d08fb31b2c8a847458d921d123e9c55f23711f1e02991b28e6b08f439a47bd8292447218ec6c9063915d62ae8574822300e4088458d8abe16320f1c03b03c5079601d81e483c300ec0f04387807a0e1a1c2c03d07090e2601e8388813b00dc04e409f806e027a051c0370145047e024811e8173011c05c41ff809607fa100c04b040107f602581fc822b00e408a41e78076079a089c03902250e7e026839e874301341d0439d809a0e721d1c04d0745163e2af858e8f731ff43de470d90121c323c4c8090f8d1e063ed87808e731f6c39c47178fb61c5a3bfc7f10efd1d063f887408e4b1fc4392477b8fe21e223aec77b0eb91e763dc879c8f231ee43c847bf8fca1f623d9c7e50fc51d5e3f987568f371fcc3cd47838fe61efa3b7c76f0f051ea63b787a88f331dbc3cc478d8ede1e323bec7b30fa51d463d987508e871ecc3a1473b8f661cea39ec7f70ef91bde3fa86f68e1f1fd439e46578fde195a386c7e90cad019638780648e0f1c3403247058e0e019237dc70500c9005637d801486331b2418c43218d920c8218dc6c906350c7e364831e8daf1b0c36b46d58d861b52265c6c7099515de2ae85768af315742bc457b8aba15ea1b8c05506e1024e0278092a02301448985001809e459a7d3c56720e93e0612491829ef71b2c8ab4f0f8d964572780c6cb22b53b9602891189dc715948a74ed98082449a766c055224112ae02884aa9cf31b3488d421380a6084a10ac0530429085e02982168437014c10d43ad80aa0eb21d8c05507610eae02a83aa875301541d443af80aa0eba373c6cb0dcd1ba636586e88dc71b2c37146eb8d961baa717c6cb21890866029821889b31b3426c44d78d9a135a26ec6cd09b9135636684d489b71b3426d41d98ad607621bbc56906ed030e02780c28b3f159c2cf412780a2049a094c051025104b6028812c8257014409540c1809e030205dc04f017502f602780bc822f010408b412580a204922c0c5650b0116162b285848b3b159c2ce459b8ace166a2ccc5670b31165e2b3859683e3010c0f84391808a0e421c7c045071d0e560228394872701141c94397808a0e5a2c1c5650b05161e2b285869b23013c6c848dd8d862372715c5f523790e062fc83809c4f1b348b24e1b80a64532703c045219937b60df8fc28def1bdc00a4deb862e09f26f3cf811f6a064c7424de39d66064c7cd4373875a15a41b986729b6719cc0848d989b43119423380329b3317846cc46f9827a00f437c4d998bbe02648a34d9181c2024a6acc24901c2039c14890f904c90dc61b883aa9957197433286b48127024c05e4c9d809e014c14847038ace08443814c5f8d0615942c086b704761fea629c6830d69237636386c51841236e02a84a490b715ac2f081f104c91fb618887ec8aff1a0c86d857e8d7f3f842b88fa68d7b1af432c86be903f130c8d748078cd219843fdc6b50d6e055418947ed861e02123e8c699061e1ada3dac05100a60bfa3b6cf7b1e6e069473947678bde19dc12083410c221b9636188068da3197c24b86b88adf19dc2f7808d8d861b42033c5670e05000e1c0808d008a46f4360800300ce19943b6856e80cf023433d80030cca159c02291bd0d82019c42088450bde1fb48ae885287d706fc67e4067811a000c3328567008a46f402186c100ce1b943b389c511da0c9c6838d4f136a15c41f54767866a3562033c0030bc2010c01f808d04ca0a6433d86c3008a46f40208323195a345c16383610ee61ff43fd87670da2) (ReplayFast.packedGroup 6 0x51c093473384561cca940cfbd1fa60d5c7e3527f829204aa93ec8010f66189293dc463094549e637e808ca4ef45bc408913ca4eb0cc489e5273a27a49c62e18318a4df185c7805033a4320ad481950dba1b60e5a936c4a70ec2046416e526ba3860d82934c11d1e751ee63dc87dea4cf054c932c0eb0391498e863913ca4c316842ba525f8cce1aea92ec14f098d496e231917ea283450431246d989de1b6292cc27503f9495e16381e0a49b040c0808672a2f745ec37d52418296490220cc5cd0bb6104a208c4190ba61042925c2bf06250e161da8369022649341c252458b1607fa8f2c5fd0b0145ee38781fd04ce02ea860c0cf006e0124079870a941b17542f284148e631e34398476f8c361baa3a8c7070ea20a82399c04b007607345a581ff0e1e1ccc37d85ab03c5102e1c2876f0e3507d686b850d08160a6c0fa8a0ca16f020c7dac0810625102e86081f50c42149420583e70862435c7da917b1fea417c29790b70e82131a8bdc525089d3ed603e808305623f0c82f852f07a6418a21bc0ed08b1102e86081f50c4210dc0df840a9f57102422c4ded81ce115a205c5251f8603942058ff50a5a3fe486b82b10e6f020c03f84c68817039467e86cb1bda39dc91587d90c3e1ba413f840b08b2020409581b31e7510de86086210a4a1cdc0e184371f8637847fa80c71cee37b68bd922a8e6f43040fa86211bda1cdc0df8e77035a06cc7bf8f3b095603fc3ec81270e8301fc8f24737a1821884292917b0e6e3784298922b1c311cde06f862122f60ac411e82350472087486080a30e2a49147ff8fab1f6a3f3439b8741039a492a922c0df0c4245ec158807f010607d429285310a5e48ac26390b6a2f7187c14286e89bdb37b4860c1f522c645ec86b90c100fa03a406e83af24ae10b42948a0d0536491292bcead20be42ac14d8421141b142450650c18a4a430492ac15303914946158823d0d794306860917b24aa435c06081711d5a06b47ca50c1a2f6435c31090c10d7a188c928823d0561495692a852d0a5242fa8c1c4f92305495685b85272175430685e852d2181494e2e685db08294946831852d20bd43a62ff90e8a49f02040e4524d8ede1caa8bdc525086b18848bd41f58c42149421a917b086a07d414d8f010bb6433c926850d030a286485d915709e22802926c43503ea0a6c78085db219e10b42188a01030a455a924c4550ee20d8a918c18104c92d2e01d85a70b42463a21ac43503ea06fc880443583ea0a7c14d869d0c42149422783e7037e10d422b80e101ce39dc6f08089013e1c4438e850d244d10d61e583d30946197c35a43a3810601ec22b43878b420e1a0fad0cf0c4214940fa922b2462418c1e9845701d637b20fad0cf0c4214940df924903ea031421b82b107463fd20fad0cf037e492428686210a4a07d421884351fe907d686786212492458c0df869d0dce07d45a58ff50a523ff25a5d0cf0a4a10d607482b1074701fc0e441f5830a18847fa852d086a3fe40fa82b1043a08f411c82351f9a3ffc7d58fb5039a012c1d1813b03163b5a1d1c03b0e0a090c87e8de103c602bc2d08b4a83eb122407280df1bc239dc01b80a3008e1c54388877b0e3a489c0d681b31efe3cec0ba80ff09363b5c8088fed05ca0bc41d18fcd1f6a07d409d8708a497078c0f085a106060802924c1bf20be3f0c2949245830a419291fc3bb0e1148c6292852f22f63f0a915c0ed08ae48a604182b08f6f43943db92258bd6444633d808c99df1a8c30e82110b31102e200840b0bcd0bf6114803b009204d48b042f585fa19a417a457d827a03cc248811e893317fc20b406380c6375c1d98fd922220f141e08fd31f9e101c9144063a4623f5491583b319da33bc04d923f1f42010c0318fd922220f141e080551fa63f3c1b58393071e15f420283a90932125433981d3244a39a492280330122063a923c1050ce54916013802101c202ec04291511d9a187410384990b3148b60798112a44b48c49128fd48e771c943a7472983a607c2031c06324591c6629e84c680c748fc7d092311faa48ac1d98ced19de045c01783930afa444407d849922a10186030805f00c6078439d87290e32490e0888009013948e6030805f0016003c91c52418936049a91fc1db07663f6488883c11f9e0dac1c9838f0bf648f63418580a4770bbc3395239813a47a4089523781ea044a91aca110a4628fa919c723022548ae9158fd524630f1c7ec522f8e761ca2915d22b245b3f3c1e08fd8a4570ecc2609151222148a61b5838ea44f022405c5225893606cc7965223811e036c05e46dda18e115436e52218cde199417d521f8c96194c90ed13d21ab435418c521b847207c290cc2b506060b2290bc69905ed303633c84ef0da510f61e1853901ae10f25ecc4fb22ad2f466068bd909ca2f42606c4ef09d2303290ac463094d484e2da913ca42346dc2ba520f819603247de520d81ae0334732520b807200f401d8edaa4130f0c6bd52079ada34a42c58d82a40b11dc089520385ca04aa3e9c7070efa16ca230c46108ba2f5a3e5c68722a61f2c3e95201848209e28ffc08f017547f60e681e0a3f7011401f8412a3f30b8c1408218a3ef037406051f5834a39a28f9c7570595478e19791e2a3e3109c5b451ef858e37528f6c30106c547ae2f891d4a3d31c5c39351e7856e))) (q (q (ReplayFast.packedGroup 6 0x4d9e0e681e2801b003405c536580a600cc1078124a6c7038486c5361897a1292902c0f5027a48129afc52d083e10e29aec5f90c754d6e0a184baa6b3037c8935239a47201829abc2c702294d563108452880f01140738407010a00941c853538d2e12b29a8c0e10175025604b80950bcd4d3e0708450a32b051c8ca534d8dda3c3a8c0c4f323014d2e1ec83f4a693450c31453478536189a9a2c65f0cce1ae2368c4a50d2e1b44251534387960eaa14ac295174614645f942958a3e14545d6428d852a177414642798c1209e29a0cc4115de33bc522533f83da07628d2d1a5082949862f49260a67b037486c40a98152093404c522d826248b21ced30108360e7299dc14905ca049299ccd2f2611491e2a581c88b5f1df42d74107820e491a99bc3f126670224999533580fe01ec0e45333818e027a998c5fb0b014cbe0e681fca65b00f41de9160a6570f3404253298d561ac407d44b9a2c21e9425c532787ce027a992c621089d4c8e35686a724994c8604580d301424bda919c02701791cc608f8731074112de25b92330f454c7e01783a8a63b015c0f8531b86d60f241c7531987a2131a97bc0d325ed4c26045809e873b1e5c3ca877b1a5e4c241db839ca62f054c98ac0dd03914c4e11b8312a62317d431c530fa49a049a7bdc6ed1ef54c361e683a8a61703dc09342e785ce0b7c3395309801a027a91fc04d247d4c1e00c802101094c160e982c2a607005c00f8084a6030edc20d8438a5ff0fcc04f52fd80f201ec16f831287130f4c1c45237827248da385c0390e154bee1b4858b073d4be604492f787de027a97ac14b23c14bce1e9854908b1468e1938744a1931a2c1988303219244f28d0c36f0729467e8d0919f234613bc2788b54a34346848cf438588f60e12978c0f5058e0442977c04b0776162c38392ed8e860802975c07f01060e4c0178116a5d301f403d8393006207c28d6c0f5027a11dc08991ad09694b9e07f9010a1d701f487541e5843e07340f252e588ae11442fb8416a2a30f248a852e38122451a970c05100a6488296fc62319e94b76647813d19ed4b6e332865d0d754b661f780d301454b5e0849146a5974b1c6b283bd1af502d696580b51a294b560a0813919494b4e06d91fea5a3033c967c08b0139486e2b2856b24354b3606c80cb19014b2e11582251a014b2601e803b1a114b1e1e283c11abd4b160e6918ca587033c06b8c62a4871c2438287150e46490a960c40d07294afe06f828505614a7e311929ea57b4af469e82211a554af611782251a354aee298852f1aed4ae607a86f8a56f35e43118d3aa56b106c2458b8c8adb01c42b652b3993211e46a74d5b8836356a958c3b70e094abe2b2856b0f014ab622a8752a55715c46785197809a012465e45398cca19b42b38569075612a229ac53519f2465c67b45358a6a14e429b8d808a6b35e429a8d76a553172426552a799e211e467b52a58aca15a41c952a380e201ec07380ed0fe14a869508ce68efb1df438352a18b1633ca94fc26f0ea14a6e8698318a53334bc04e5295880a0f3c1c852938b42363a8cbc53319e9449668a8ca9058e35327d5c5650ace2f845f585a117cd3abe6a6835d1a7939f668285711a8538c667c8d4b06ba34ea645c0e71f553226332865d232d20562918b9c8f0308ec0f845958cfe15c4164459399d633941638c8e8adb01ec07480e30fe112860768456893f059c0b28032800f01240038e4a85e7449425a42ef83ae0b0a119d11f00af17f4870400780963a1400382e91d2a0bbc0268ea71db238c470386831d4a447c1798eb2800f0bbc0268ea7000e381c75240079db238c402b804d1d4e127c24d8eaf0912012c7428479102a21a411980070ada447c73e85711d6508ce028852f0a5a39dc756814701d6021488582331d2a0b1c73e438981d6114202cc36b0725015e0268ea7093e126c757848900963a141d283cb079243e47598ead1d4a39f42968571000e11e476c8e30800f001c02b8059096a0e243c087a4893f0bbc0258e851d66127c75785930102020c094802d01ee128410b4593893e3abc759812d05de0134753802f01ee0eb4250ce31009a3a9c0258e850b261964703868325263a9473e84790ae2254a24fc04d1d4e012c7428eb305de052c09480f71c0e1ac43418e311d4a3a5488f82f39cfa0b1c2b8887685df012c742804d1d4e322c64482ef0296126c1e682f3025200bc926859507590bce17982e90d6d0bbe2508e77028e012c742804d1d4e322c64482ef093e1654891d24d0249127e0258e85009a3a9c6458c89235200bc0168101042e127c04183ac85df128473b814700963a140268ea71916322417882f305de0ba4891849f024d12860258e85009a3a9c6458c89252a127c94c84a105e20ba474e83591d2912860268ea719124a54645804b1d0a1654926812d093f127c2508672a52b012c742929b009a3a9c17781d7252a085a94dc235046e3a3c1ae8e94a533012c742929b25324a760a486bca5370bcc17486b8a53304a401686bd252f08dc10b52958b2a1ad291dcee52476049276cc1451db14a4e88f8598a52310c42168a00a51f1aa4946c6af0ce518ce07184148c5f18cc31785e6a5170f7c27a84d8a5131a2c89e528787be1352320c6150c6d18fe32085cd0c7d4a162fb84450c6d1f962af87e4a507) (ReplayFast.packedGroup 6 0xa7c14d8a45091a30ec9a085fd0abe1a0c34085ed0b021aec87081db06020de416487590ea61d6c3c7870d0f3a0fd4346847f090a10bc9eb448d87b6117c34085ed13ae276c2ae838327ce35643dd87c30e1a1e443ce83f508fe1214217848d27ad167637784f718422cfc2928aef08be1a045c586c90f5e30ec2fe868315de160487081db26361674620855f233640ca1b5c6ef153e2e2c8528c2106d61bbc59f93d90eaa30ec2fe868328151d5634093e71ab21eec3c184550fc20ca43aa47c5857e4ed23aac2b70bda0c642e193cf0c490dae3778a9f15de0c0c59f8325214a30845c593d904ce0adc34085ed0d920dac3aa836124e21ddc3ba87730f661d5c86982cb23ce45a408781590b86171c73c8629181610cc22e86910e664dba1b5c6ef153e2bbc1818b3f064a42946108b8b27b20adc34085ed0f8a502461d86830bfa2f14303842907b20dac9fb845b0c9a11743128c0b0fc212f434b926ca8131bbc59f8aef064a3084a04835121191f1637787c5187617f434186ef281727744ec858103da4eaa3e2c6ef15de0c0c59f832517164f6415b86810d921574a048d590f761f1422a875d23ce0b2c0ac84711cf21c343488c0aa81327744ec85a118821a5430e8599041a4eaa852c6ef1b0f2cfc5c58d87153d0c561ed86c90eb21d4c3df87ab062a139a6c3c32902be139c8bb91e686d71a0c54f868117161b24577832506d64fdc6c3837921c1361e6c38a9e8ae700bc01885729b0f2bbc34190a50b02361c98d81db206616743478c40a7ef17b431190e10b020de40ed83f527ee4862a03c42507e94f9e2d093e6a7b317b4522829b0c12468c3b587b327b15016214934a8f7319f42f687b91ab11ebe4eb89db0d920ae40af87aea8070d647df5401864e090418e53ff864a46e29fec4630ce54a6e3d5845521e549c61b092710ee616f494d53fb858200ca938c3610eee1dcc3d990d324e2189a9fcc19306c9171630385c4a7ef1e443ad53f58726104289bc327226d1716214862489971da426585c523254fce3469192a4d7090414d926b063144de22f860904821b242f684e7226e192c32987aca7e3186c34d85988f63043c16547ad8d921eb43d8919322de171c19053d187a20e3a273c4e727a11ebe1c185e90cfa157422f84e707b6132c3d787ad23761e3c3cd91930aea0fd423f84850d2216b41e28433027a12e289bc4e707b644da9f7ce7503663ce2717c61f069638ba9f6c44107252e0e2f685e917054fae0178168a7d30ca419989fca7cf33bc62051058bee44129f2c32d06c94f8e1ec83faa26f44dc9e84f2f9ee606a47944e6b9cd606cc7974e719e6a06cc73853e181fe4cea9efce7303663cda71dce3b1e5606cc7334e3b833a068471d53dd9d1a06cc7a44e259d6e06cc71251599b2e06cc6db4f458c0e4562744ce8903323d129edc1a11d113be623d8ef8a7b34f3c31453d7821e12e29eacc2127a714645e253d188be0f6c26547b98f72189a9e7c42917894f362e685db081d1d5618192190eaa0d829e5c3d107254f261b6838ea78f01943cc843886d72bbc18182b506c21dd43ab91c9243231040ed836a879313dc73c436b8d0616742c0858507920dac2fd838e8eab1d543b945af878a16ba9e2c14f022d4f0e0a5812688db117c265437586ea11b29e0c28f20020a5a771cee304294efe1f8839ca5130cc494453bd8faa1f7231ec5f90c794eee0a48126a77318742cc53b78d16431c22a913d0b8645a29dac24f041607629d9c56f0ff2115486386770bde453c18e864f0b8644f22bbc5ef0cee15da9d8c4f727554ebe1b193ad83220b629a3c609268d4eae9d3849f09ae136423593a987ca00ca9d3c46907c613529d2c3df015e126287ac44721e94e869d0808ca74709042b793a1a2da45a2374c6ef0dd14e7e04687f908aa0cac34591690b8645729bdc7f90b864dea9cec2490bf2179a9cdc60f0b424d1a9ccc46315a14e5e35e93958a9618fa8aed15d22794676225919ca72744448b68744969716a45a5538b8bc64e2a8bac5eb22e94e062f59380873b034c1ce44b7827a12da977c22525dd10f60a0843c86e701541b951338d1644ca9afc3c326bd460633c9180a68f17ac9a350c18266430290fc5bf243d1fc62e787f0a71b186c9c652898c0a4a229adc3c726b54d5e09d9356880f0f3c203519580a24652978c13b25e14e46068809ea5f70f0497d52f9819a4be2985c139022549161129244a4af08a492b40a987c202a20a2c14526150e262a58388a3fb087c8fe456d8b9e15b2951c5cf25454e3e0a681168fcb18343f25227818e489a907c0cd241d483606c920ca407052490147c7846a1f1a003c047000d01661e48058a4ef0f44952476f8d361dba360c5d10d813b361e48ecca2670cf493b9132a71b1a6c2cb538b820e025c0b4538985364e129c3c29b0e9248928bad17525114e068ae9288a2fb4e045ed85eb17b920265c8851717990e2e057856507be202420b85e702ca059c1c5917ca70b0c9c93591a2a7070abc3f65381a6e24d345ef537fa6e22f7a9bed16f100a1b4a9a6c69326994dee22a8318a6f30f7c27c84d8a6ef4c6c2cb53758b6a16f490e53738d46167a9b8c5231721461e11e9186a6df1fac3af82daa6630e3c9988392a6db020c0408213005a04a29b5c049026e1c229b4c2250ae2)) (q (ReplayFast.packedGroup 6 0x1ffc3fc845508562bb48d18a43056e479c0ac84f71cf2302467782bb187d10ae19293ff0612056427b8e7918110dfe20a93ed082d0dae4e889d506d50dee361832505721a442dc90ef01190c762ef867286130ae433c842a85bb056c00a86ef0cf2307c27486d3057b1fe42ce8b3c82cb0dfc21783f482b70594194815a857719e4361831c82b70c2400a86790bd6059404688050ef21fe422a880122521ffc377875505ba056c15e815909ee39e442d82b7057633bc94586790d862db45c2831d88ba058a15dc85305750af62f5808d0ff211548f3885a857721541b58a0a82b7059400a86790bd602343fc8455100a1de440087ff0eae1ecc3c9878f23761bbc27982bd02ba056c1bd82b7057629bc1ec831c86f70c642e185c9048a0c74219837b007200ec16744338b92170c0268047127610a4211431d911210ca15ec01509e619e42f58165011a1fe422a87ff0f3620043d9878f0dde453c18e91e70caa0aec15e85c9048e0c54219c88d14de10a47a2829f23350b760b280150cf217ac04687f908aa20143bc880122521d5418484f70dde0d4438687ef10b60b7415b87b90bd6023440287790ffe1d843ab8303243243940dd81bd275e1ccc84642dd82ca005433c85eb011a1fe422a88050ef22004894875508661bbc3f7815909ee39e442d82b70f7219e42f5808d100a1de43ff87610eae1b0c18190e50596064423893af05ba47240f986850d224ee4602485b9116223c1b58a5c8fdf4ffc3dcc8b3116e0dac559470d8dde059418484f7002a19e42f5808d100a1de43fc84550ffe1d843ab88010f661e3c8dd84f30e1a05640ae815b1cf21ee415b83190b86172412287ef116222d41bd47ef860648649d7803b00960dea3dcc67914962a0415c842a8e1b4ffc8f38a4a886713dc00a86790bd6059404687f908aa1bbc4f8885310aa0ae49ff815906d639e45058a2b09e610ae22e87b88613059419480150dde1fbc34c86790bd6059404688050ef21fe422a87ff0eae20043d991290f1e46ec184870d131a26445448755056e479c42d831902b205740ad823f0b8617241228cef183610ac89b837b16ea13ec2199048a26f19e404687ff0eae20048dd84f3251a2dd2215c98f13260a6415182a506c2189c40f83010b4249c2184c7ef002a19e42f58165011a20143bc87f908aa1ffc3ab88010f661e3c8dd86ef06a61c344c6899115120adc8f3831902b205740ad823f0b861724122929b06f62dd427d80af226e10cc1b083650c520c2418581b9037a0644215818f04863b646e0443389f60a6492f829486f7463c1b083650c5210cc184830b085e0dea8c7c29d053e466c21786231ab2463c185837b8e121bec38a86f7013a0dec1fd518f86c60b240dd918ea3370fd48cd83f8a53700540b286790bd602343fc84550dde0d4c3868a89056e0c642e1823f23ce05644c887ef0d3220143bc87ff0eae20043d991bb09be13cc5ba80af226e4a3414c828506c20d943148309061606e40de8191032610ac0c782431db2364a946c0af0bfe137c13281db05920b3c180810b08f6063c2bd854d24e3475460a470d802a19e42f5870d02c9497e05785ff097a1a6413281db05920b3c180810b031e153c2088cef16663b34251519b86f6027437b87108fdf005437781650cf217ac04688050ef21fe43f7845527fe0c940af819723360d8a8ebc5ff015e48641b081db0532099289bc59d1759216e2ce8a348fdf167456a41d1897a1a5c90a416582ca1bbc42d832f154e0ccc4ff913711de23b419184f72762136401482bf276a082c0e885db27810596377885b064644dc1978aa7066627fc47788ed02ca059c8a393b10d321b3415f820b0fde485c231928ca26f1bbc89b8b26a0831604820446d89d211b28eac6830d752cce32f925e93b70f14384485b8dde44dc593885b23ae1bbc89b8b2711de23b400a86790bd6276c36b88010f6646ec27b93ab057e49c49da81db03da4754599527193fe0a6c7a28b0ca3af1bbc89b8b2711de23b400a89db09ee4eac01691d6a4db0e0c9a551d7954e0d4452a83030f6e41ac0ce91211eb5466e56a8303151144de3778519161943ce9598d54a14b0efc25c503383b648622cbc6950b2d19a633086690d75276e00a86ef09e613a44ed4ad186060d824edcb2710b72bf447688ef06d51f861ec87be8b8319e427485c10da51ee634887fc8f5f0c0c16547ab86f6216a2cfc05300aa167a3c8c5e504c91d6e2b088408eab0a6c304940127f248023a9d29b0ff11c3604685c18ff2167622a87ab09d243ca2c1c0d50ea11606a0190488ac71a7493d45618bfa160a219c433019e18a42e083f8891b0d5c1ae8fd6862b00e401e8484802b1bcc37789dd13b2310c00a831518420dae1ef84fb0bfe4e948ab844115a24eac9d383930cbe07b42c043158dde4f4a100c15f0652479a0b1c55f27e500563778b3f153e0adc3408b8b0bda275c4ed836b0a7e13dc610859d05a61a642468015148a058c61d93410abe180c2fe8683056e1a042c086bb03b60c041648757062a1dd41b04163a7ce35643dc87bb0b86058622a91d6802b0f6c34085ed0d920c9c12086092712468c89b83090ed605840b191290f7e09dc2af85610ac608043a18014891b1a6416986ef09ee30841ed845f0a7e137c59f82b713ae276c3648525053a) (ReplayFast.packedGroup 6 0xd7aa39c05100aa12b2a38c931125e00caa37c50f0a462eca995c5210a462e7a8e5d1cb167a148c58451cba3962cb42868b08a3971b6c584851f163650d400a8b148ffb03dc8e547c980aa4caa3b2c1fb0ffa1f248698764a81f17942ea940ea8db4a342ed92708e4306fca33400d80ca1c243c68721001a0e7aa34c60f28d11b9630886e4a2970f2c1d650cb856e19ec92f47fd8d1a164218ec6cd063a1372329c45d0d12171a16dc68f05b5194612091c1062e432a053c0a7082d19162ae85ef229615ba1fec6510c8a192c32987fc87ef0ff42dd83f6a8b351643fc539fa75e46dc8f550d58cee4e7a372c6e528da192486a546da27a190c372546b8bd60232a34c3390eca07ec18b82768b2318342c85467865e43929c3c32d270d4ff636693fc8c9b1954326864726f70cac9ba86c726f602328b6d16d28453a5674a8f5303323f32962c04b2589457e30b915ea27717fc89d52a98d924aa2a2dd45b081d13d61ef84f5081d516e0c684129ab3516c6ac5465a0aa15c480454638a323082a30c50d1759517e2749166a8bb0cac8ae545ba36e4ebaa2cd0c7068d50fe28d8521178d505e1ec94169e1f1bc478750ed888a43b2a1ec07d249d1d8e39c8762a7670cac9d94b398bd213cc1c18b39275d43760ac90dca623516c854512d970a4416076845296734514a024b378c4617241fa4b3582be139a595c4f31ab246dc36b433d8d160cf2590c61922091b662f586d889cf139c89693ae86d710941b54b1989f602bca1e4b078cbe1964a1f86e295f320043d993468efb1b6c00a457f8d06185c349857e8b631df42d849fb966e2ce458c8b35165627ec57c90ef164213fc5834b39966a14245954b35966a2c6428f8b06966b27ec57c939928b22c82589c3cd075927ee58993af10021ecc58385230a1a2cac4fd851f163127ee59c8b13002a509c8678b3513f60a6c7a2522d884a460a2bfc5f52622314c2bf863722e345c435b51e9a3d248b2a2dd1431169516628c8b068fd70ad434087eaa8af0a6c1b252758d1649d2a10c6ef097a5082a2ac6930dd54b1610f92c4a8a704ac0928697249951461e88045009e037c8c3544f8d62125c339544d9fca3fe423c8ed6a84b12bc23c942481430284968544b8f661daaa24c0f30e15441e3669106a20b1b34882535f819a4d7aa0cc5f5283147ae33e91eaa75f19e49d74d598cfa35625c1c5eb17051e060e98780a2f7012c8bd544782721c2a9a5c5f126950b6e15c82db0ec951162e685d328871b8c33384d4a88313a42798b70a87f13dc2ed84d48643117c2748320a87b11149299284a87716dc88854398dc64424373542b810250aaa1bc45f08ba2fca1b8c371202d50d678085db210150ce0ac83c8a6970e0c9a54f0388ea3c0aa18c07908a14d2e213934aa85f13b45c5542d8a1a2ef2a15c07908a550a62f5914ea247181c2168624a22f1b2c34e8673095a445c0a59122a84f1bc4937542587ea10942ac432186760c82a11c24106313d162f68f44a843156434e941f894a0f2c89b514da29a1b4aa0ec2a726b947162fc91c4a8371b342b3861d220d506630a863a8fc317cc3f054178aba17c43df54158bb6105a3dfc6c90c2209043df4b49885a10c45a454138862295a931c2490c320a9c147433d85720cf493153b984920a429c0c5d30bb618e2350c6a127711eb6222863e8b3718542cd46c7a6ea45722dfc45f0b7d132e120925e86430ae4363815f0f5a132c190525f8632484e8b686d68b7f13a490985b70b7e497c36b47b98c0a4e02255c12d09561ee2a08c5eb0dad503e022803f082d47ce8f987fe85b707ec3b4876105b545d63029174a55309043ea4321a5520c82909c6c30fd6464c40587ff24251eb619d82b902be1eb2a06c2b7059d502e95682cea43b0d0430882412439502693885db202d1f5630983d90fa94a1e27c9286a80717e413253fb8ce24e741f184dca7f31ffc3cd8482a427484c36b53a9a74e4ea426a53f782ce0f9426e53f384164f029f6c3df202d4e9627c93a4a7cf0e541ea53d9867e4e4a9ebc0dd01794f3e5be8bb5085230c2532ca6514b54ed627987fca75f13cc854539d857e4fea9bed0170bb63c029bbc0e1224d2996547842914c94dbe34e8672a68342348848f00a567148c5a3529b89aa05e426e528d88c61372939c429173949c634e86ea9d133a247dc50e18c2a4ddc87050bf9e1a42fc23c90a68b8f1b142e35263a6ea4e7a7d3d15317ed1a8e3518fa6902b148440a525fa4c61fe290fc6cd0c32441a32bc769243d171e2e38657232645bc90fc80d24e5171e2e3921ea45348a4291851b174948a66098519176d466e9be8744a31f18649ce5137894e129423283aaa1df0f7c27c9016a11b1a743734b8580fa48a2540c6cb0c3e441a515c45d06f5282e74d8f5b03323f5a49dc1bf06c90256083809502d11f7e1e8839683bb0c9c3ef87dd0fce434c0ee87790ea922d614d86090c5122c602280430b0d22362818b2290b706fc1978362802b1bcc00a47ef80d200ca3dcc46b22fd119e22284668e1b07b49da4685839e09922dcc3df0829119e1ef8bd88247048c233810888671b4c215c75d10090dae14c863a85bb099c1aa415b89e613a45ba401582b61bbc00a8b8906d60b7200ac15b0dde2cf400a84f30652056c377801505ba2cf454e86790da6)))) (q (q (q (ReplayFast.packedGroup 6 0x163c35b86f30c420b4c2b3856b00fa020c1d983d1079a208c3e381c9243639f42d8c2312592120c09f88ef009625946878d0b01ae162c2d849658ae207346af8d5d01ae4bba477cd010ae23482411c5d70b9e036c31d86650cde159c2b58822911f13bc2788b6090470bdc3dac2a704290f562b289b507a9163e06d83670cca19742c786b68b4b199433782a7055a096c70d858d05ed0fae8b983ea86cf173c1b392af017e16942f0856f0f6a00fc13247b586ce1fe422a87b50bae17844478c9d10aa468c47747b58f6a173c06d85d706ce18ec95187ec8f6b173c06d85d706ce18e437985a50c7602fc037844305e61ed48b342f389be077c17947b590021e3c06d85d70b9e0d9c31d8443079e01f431c86f3255e02fc2d285ef084a43ec24181bf176e2dfc9368bde8b4b173c06d85d706ce18e42c7c5650de650b4614443d879e4a921b3c299060202fc06d86210bbe15942e785670e92163c02280351046000c4da89c50de61acc31a85a50ade26948fd8801100a258c488878f0ef213bc1c1934b06ce358421e8d5e8e931994337856513721ed419185958e9215ba2c7d2af01b608f4310856509c61bcc2c7807d07660a9c70d80b50b2a16cc3e790fd256e43ec672936719cd165606d80bf09c61bcc18085ef0cee164e06d82a70532164c5498b31270a28fa2c9c299011a20143bc81bf06cd163e9c180da89c7175c2e78637191203b43f640bf81b619942eb85cf0cba27744ec80bf0c6e18e43e886b7191203b48d842f98cca19bc2b3856b05f21f1c91040bf817e2a7a241d2ab19c902fe2b280db0de6175c2e7856b017e120c90d81f10c76020c03d807f0392138c2288c3509f235d2271cc3513b227740ef8e31184213845f64483986a120c4ec89dd01b6163412d80af031a06047188b8b03be138c610458d8bc2173c13282a706a5120e06d86650cde159417b911f090615b62f085cf04ca0a9c1568e1a89071594337866505ee447c0c38181037e164a05fc5651876036c37989d913ba15a4241818d015e077c5c58395233e02fc5f64483a55e0c042f085cf167e099414c82a7270a29120e0c5650ace07021eac4df09ca077c60a42f385e613948d542f3982613c45ba40a78bbe173c05342c9985e139460d41df8ad615a4a4241c1952a168454c40db96560c44957830f0382149418085950cca197416484830d6a00542f485d70bc2173c2b38fab17da258c4b38a7712ca2f9c4b08d151b0619dc912860303be20043ff91bb0f9a1ecc3ab8575273618943138379077e28942128299053e0994179858f0b1a07cc1cc829107aa036c04242f38c9e1a34165813d05e5120e35994871b1d0b26332866f0cd615942b3865d186e2f8400a8cab098612f41b98c011ae60e6c5de42c5856e0b220e0c6f50b2a15942b381c118524a4c61741c19656363c65585950ace1594a438c370b4e2a544dc89b5255e345c11584af1876489433d87ff0f3607043f684bf18023eac22e82bb09de0b1424141c18aca26dc062856d254633f46be81c10862090c0558c6aa90f4abc68b857124ee359a3b1c01517d90c36186876323f9521624f8e26a5bf06fc61752b7837e30a261fceaf19f52f2e3118d3e965719942ef866d0cba1adc35d8b2b0dea14fc26a801517962e642888bd69657199432e86b70d7612f437a4a438cca19bc142828305ed275695b8d88939f33ec96f8ce88b2b2cf42ca89cf13a7199432e86b6939f1bd42d1c01517d51656a4392af0622159461c8567187e290c2d185a5153a0adc12d823d0602273c4ea89d313a2177c3368c430b2a52140b7873509b6307c595948b291b344c2b88d62a917177c2b285cf0ad20f3ca44c415072952162b28c390bde0adc33f8301139e27544e989d10bbe15ac2b4948502b205cc24f8c1f1656319c36b8ca719f2033c3fc813908aa1c2418f8715048e0272595c9d513a22caaa42c565187217bc33f89d513a2177c336818f09b6042c60f90df165713942758c33171243d45ec45958bde19fc26f818502f21b5c86f87ff0eae16540509277290a32aa050ccf118ba335406781390141290e54e825b047a0c044ea89d1148602141d98565187219fc15b8301188617bc4e789d30bbe19b42e78c691a2a077ca448cfb165632a486f82cb031605cc3ac84db2376307c2ba84eb06f2105c5c454898bbe19b40c2816f09b6337c0af8c1e965717bc09c80cf0e12458412187150e4e2cac04e80092615290e14c82a5270a290aa43d2af13aa27442ef866d0bc219bc2e7856b0ad209940c68177014a061c26d8033183e048c28a8c08a5c703fc97154858dea520e00a8faaa903005437a547f87a6115a2eac5d50bba18e2a3dcffd0a6242eaa3bc5fd2479437e8f986d6a15f4e7486f48cf8d261bbc37148bda8ee236445e88cf118523561cd90ae919f147c28c88cf2732235245ec8bd28f623ba937ceb11eda06647fe48bda4de239445e947711b201a403788c308a610a43778055009e51f67568421215549bea3b88d928f623bc378926ea8f7148c461526f918649bc28f88cea6a701540289352a8ef0154028947711aa51ec9a9c46326a551ee2929474a8f31a742319472a8ef13fc461547580de01ac26348c991b213bc464469b8c361a6c2cf4de39bc63ffa7f4c1991fd210747f8442b88560b3a1afc68b0662) (ReplayFast.packedGroup 6 0x49dc15381c104ae110c04d856514820d3c6ab8d070ae2353a2d9c3030b29070604d81c106a2355a2c1c189165507062c185b311de208c0c4809b0cca175c2f085650b9e159c32e8a9503822a7435d863b0de60f4c54989b50fdd26e6332865d24ee1aea4dbccb3034a31d24dad0f9230923be2d98a9e904706244e940f9808215ac2b4809101f200ca3f7c5e10aca173c2b48265031a02bc1c888228f9f1bcca4145b38606062404d83511a81160e221809b03120d3c6a0830313d1110e2b3856b0136099c10d834f1a3e07ec0c48d4106062a620c4c189088615b6332865d24ee1ad2221c44303121994336856524ee4a9402c83cf0de6520c6c18d711af6128c245841b174512ce1ea8d6a85930b246794443831249dc2218caa88fb11f41e383c51aed11f69048d8288871bd423e823d0886062223ec1890bae173c21e863a8887026c7da92a4886715942b4929487ab35ec2c58d268593339c2c58cfa83ef0f9c1ca41e583ee363a0e1c0812549062695782c90602026c2eb85650b9e110c4dc8ae50312042c4ee8a95047a0ad431c86f3187630a41ea867b08660b2a0c4c56d0d6615b404d856508862b942b38c37136e1fcc05a92c903120b243108be1002a30a420385830386311c652847d08e630ec60685b30ffe1f3c8e490fd056a07920e1c47908ea12cc65387d3038606146474583880e326c6b08477027a358c3e981c3030a33c2203c3c1078e35820f2c583080e079469484791925160e68481e51a41110e2b685670312026c3f988ef136a27743f785830b16199433686b317ce00542218c2f1ac212c460284a9148b052418949dd829a0c4a4dac9b50312026c3f988ef0fde160c2c585670b9e0b242eb823d0c722f9c00a8c2f0776012c05a92c90d66310422184ef193652340c68179030a02824dac5670312026c3f988ef0fde160c2c585cf0592175c11e863917ce005431d807b0106177c0c3818b25c91fce2b3856b252d1fbe04d90b70e93159c2b483aa8b270eac6ae45839aba15c4685456d8b9e0b242eb863904ae18dc076823d013642dc2b28cab02aa0d9c8c544e39c4e467a221c571080f344423c8c9083ef34b42c58d728313363c35981f70592360c6c78d650bc2173c11e823b04ca06240c38ca8831308dc695804b047a34f410e807b077e00f4310809b0ace04f423c81890ea21bcc06a90fb19f507de6b28d830592188404d85670ad6085c695831300960efc01e8301013615942b3812f02a205340a48cfb1952331423c8be117ce2b1c5f6818903ee0b5c2c1859485934abc164840702f2062c37a86b30a4a520c6b28d8319be4ae4654440785921bd435994830bbe15942e785691aca360c6c4847512ce258c5f681df17ae13ac5b080af06fd0fae9538c8e86cf363c6b385711a2d0b2616483670aca363c6b38d170ae232ac614815507d50d9e1648567013615ac11e82170cca19bc33585650cba32ac26184bd06e6363c6b38d171a5a35cc2c58571186d0bce2418cfa8593026c2eb85650b9e159c2b48d8f1ace345c69f8571136a30e461b8623053632ac6be8a4102aa42dc3f9910b1a5a162c1d58d7283132f9c0fd8ac681b70524983933a817f31741f88d5e813702fc27183670592036c04d84070ada01bc01f844b08860bcc0c48d88880f0c3c0a680db0bae173c203863b01ce4c1c08b4407807e0c0414c80e50e921fb204dc09b09c60d9c06d8565061e0c44203856d84b6175c2e7863a8137138c04d803f06ce0b2406d85d70aca173c6548d6504b618e431d86b30de6039c6c1847917c2259c5ef85ef0ade1fb440084430f1e223c5b090e71731138e06d8367255e0c042f085cf04ca0a6415384e3167e29149c28a9e89c70d9c2e785e1255e036c1648265053215b41808c690e92345405a84e30d6618d43798d830b26050409e8cfb02fa32a22c9c2c91b0635ec1e180d31a56012c01b836706024b14121867b0be6164a271c5cf0006138a2d2c56b0ad201c43f7458d999e33441ae8cc886cf16342d292e1177a00fc0c681df1c620d9c54f8a89015e13ac52e436785920d9c2d289dd22492ef61b385a5144b17842e7826493bb17842e7818704c91ed66588c73033233222d2c0db06ce16922c6c0db0ace15ac4ee87b506ce036c332866f05ee06042c649dd86ce17842e7923092cb08a41168d028b63341c6a082c719310d9e1b380db0bae173c90d863a86cf4b6c1b3858f8a96499a1b3c0db059233ec332865d0d6e18d475742c981b619942ef866d0ace197405f83670d761adc25786f30b1e16c4212896513ba2894617856f10061bfc29d84df09aa0b22512c0db0cba199435d86b70de627741e986650cde15942b581f1223e4a8c03f82fb075a072495049dd8cca197435d83d301b61adc31a86f30cde159488f82fb075a159c96f89c5938a0d7469a858b1a35271668e858b1a89259606d86650cba0d9c35b85b10de61aec93380db0cca19741b386b70b6218d42c786bb24ee39f4241835d1a0615c46994823a91a02bc44745b18b1e036c332865d06ce1adc37986bb25c2175c2e7863b05f2052c41183ad12ca49dc2d84965808608e463645b18bae173c06d863b0c42159c2b585b10f6b08d43da45b19cfa4b2c16991730b610eb62b3856909360eb2411c66506ce197435d85d70b9e036c31d82f90296)) (q (ReplayFast.packedGroup 6 0x274004828f014102fe142912681434abc6848d650456026c05f8d61080e04f4385847701c9026e0098d2f19aa028462e80db013634ca06dc0d1259d026e06d8cf10136054466a80130e4606148b98d630a9648146b040db99aa028462e80131a5e4b42050c181014102fe02589d30fe63482050ccf119aa488c08f409b8072026c690804b016602fc699822101b633c409c821b04ce09bc63d92d301410a3e3598d668437357c57792cb0ea1047e0c98c7a82170fc405140bf84b6028601c809b1a42004c9578d09043e4b2c02580db19e234bc62e80a123b202fc072c1791ac5036e0c08c5d002602cc697816f030a33546b180bf261102ce6af80d301ae042c62e409ba596357c11b8e1b013603640668d33050631ea04dc09b0fe60ba465d80f30262274c1698039152a1cb204dc2371c361fcc1718d4f05d232ec04d8d33050627c204dc565044e447c68440138bae178400987f3046e0ba41718a411c3632ec6a782930336069c678933d19a9004e0098d21013632ec0988ac70072012c072870504ce031405980c118f5004e690809b197604c456380390096039438280c501b6317408f80131abd047e06b810b830233c2009c0db18ba026c0728cbb1a421cfc3c3810b07a60f2c6b08d5d1aca1244922858b00260e82085c03f1a42026c65d8131158e00e4025872f01ca1c1408586650cda19bc33585670cba047c6b0853906e635742be82d71a9e297469980d5019633c463d804f011e05b496b411f9a42026c65d8131158e00e4025872f01ca1c1454a815501e604c408f82d71a9e297469980d5248e33c2072c5670ad20ecc6b283bb0b25036e690809b197604c4563804b00721994337866b0ace197407280db010205540a88d6119e2033c38283b90a721fba072c0c50e0a4b2c07080eb1531036e690809b197604c4563804b0072036c69980d10e0a067467881c91ace153c96540db813632ec06d81b318f5036e04d8cbb01b629746a740db9a42026c65d8131158e012c39f803905ae07f40e681a71a12335402189c526c626dc382409b953e1c7c0a4809b1a9e086c1478d3301ca0b7462e80db18f60a1405d802702490b76147825b1a65036e38f809b1a9e086c1478d3301b60ecc0a48a9f1a42012c01c80c7025612fc6b0813d15d1036e072823d01b503962b3856900fa037c07680e518f6357c62e9227083a164a147c149153e348402580390bae17842b38569053208841478291024a009c16e832d00fa037407083ab19e2357c6ae813925610cb60a48a9f0bc2175c14c828f052248cc09242dd818a02f2147c28f018a03440658c5d23fe31ea147cd210136353c0a48a9f0072175c6b288b713d204f46b086b302563c041aa421b82922a7c690804b0072099c10d8d33044209bc63d8125004e02ec06280dd01c233c409c92cb0e09086e133809b1a9e2a7c16e823d1a4200e433285d70dc64d3447786b3056235946b080c5027a27a204dca9f1a420a3c10d826d18f634cc06f823d04ce0c8c196833505623dec04d428f86462a7c33285d70bc2173c56f8d33051e2bb46af8aef0dd6062431d833113dd2bbe3118d6495db359c6908adf1a6608840a4804b0072359445b8aed0e0a031406a8cf10a9e0722576c13d0d663582574cac70e092b7e11e814906262a7e690873f05a62a7c1728d65044a2b7c0fe81cd255e342256fcd4f0cca175c375833503112b1e1128d64953f0b4c3978cbb026203cc54a811e953331ec0cc8cf0952b12242b38569091e124c6b08b131ab929760d98c7b14970a1480a4a41847a159c2b5821723f2386c17482831a9e32ec4f8c1b118f527a602582250e09274e02580491a420ba465d49c58476359420392c7077603b43e48d5c936b359c4e283010cca19744da86ba938b0c04332865d02a61aea4dbc0d31abd26d62a6917291df359445bc3b3080e0eec411c3ad1ab91fd61ae8d328fdf0dcc6ae47cf84460b540fe421b8ace15ac1338275043634822c1c0c901aa31e22bbc9b70322064c63841c1809a0ed406c83ed1ab506260e0832f0137026c0c4857713e20a9c2c1418981362bbc2eb85cf0136159c574856515ca06240e087ef0b422bb431d84251046199432e856f10061bfc35d87cf095e2b7c45b8d3106b21fd245bc09b031207043f788230f9e2b7c332865d0d7612bc2b28ae50ace175c2b788030dfe173c57485a115da18ec212835b0feb1fd429d47ef9a9a0d5c69e4577866607060e0882286d7325c1ae8c948383026c0e0856715d2159457285770b422bb457786f315be19940c4865d0d7612bc2b4856f1006201437f87790fea0dac3f790f904ae27141e683aa8feb026c45988b711dd1fbe04d81c11496159c574856515ca15dc2d08aed0cca062432e86bb0de62b7c57787f50c6a0f4c3f747f5813607042b38ae90aca2b942d08aed0cca062432e86bb095e15bc3ff879b100246ec2eb85df0b9e18ec14c859524ee516c55987f5158d0dae2eb85cf0a760dac1b2457781360704577809b0382159457285ef0cee15bc40091bb0aee15d40ed89b5013606248928a4a936b0de404d85df0b9e062c0c38d8918d2105c1f98ab291df137c27281df15a907060e088228b67159c2b58235042d110e0a991728383110c00a81c10532159453b8bed0b662f82221c1c10312199432e86f50d76) (ReplayFast.packedGroup 6 0x60e01d803703050e460bd8437232d0dce96092c286af00142b28059011e001405884331af6035c0a0847d0aca15a46b8804d06ae31a401b87051a5e4a941ca807d07ce027c9998087017a321a1abc00501620d562b2856925810b5e07a870a8527328c0ba8cd883870dcc002418398a24abc62c40f980a203e2058c005087a02c20bfc0d5019e315a0bdc04d0096348a059c337077102c61ab8004814334bc99b408f800a028404792a52446522a047c08f0306151c00280b30143023c0c180b1000a02842a3857c814332140508c6f0cca19b40bd854f0a9a32041b98c8309460d5463e417b838607242b2856900fa0a4a050c43d02f5023e058800518ea10f467d839119ca08ac01d8cf5078a05fc93b8cf7011e33a44e780d901424dac16b40a181b2028466487150f2e101c1ea8cf8880f15942b492c1072a313c1f3808b27210f5693b8cf70aca15a429981f7087d023e67a83d501a6313c047900087ab0e44672821b19ce073406f817f24ee33dc0508cfb19ea0f14115803b009e01142b5856907aa313c047803301ee32cc09b917b05a60b54675823d13b90f56673804b199233ec67a83c519ca08ac01d85650ad2022c1ea87051a5e4c9c1ca43d5a4ee33dc09b82d79db232ca0bfccfb19ea0f14647817f189e034c1ea82d7027604f4675945119ed0b5e1c88ce50436339c0e6804b19f608ac01d80450aca15a43828d2f05ae33240fb930885af086c67380df009e02449718cb322f60b5c05f8cec87ab05fc1c88a2482ff323c0bf813d07a905fe67a817f01b2096c67443e98cda19bc0bb810882ff15a42b2839519f60e44672822b007633d41e2817f22c21e94206927719f2323c1e28cf70a6611dc25d417f8aca01340bf43d5a4ee33da1c8d2af13710d5e2ef83e885270e442ef85cf01d618ca0c1c56d000902ce06e924f254902c6002856701623b3495283cf016502e62859228816300142b280b1017205fe02c8cf28173001421e8183000902c600280b9087610f4058817b82f605fc20340b1887a35ec1dd83990bae02c42f085670e22354c1ab829307aa12cc693829704ea28521eac5b305d206c465f42939aa635ec05885d70bc215942e785670c7634dc1498273142628542d08a1686af354c6a483d506ae34da1eacd491946011433285670cba095c68782c714d2218c1ea82350d760f4446f47119946159c2b587110f8e12cc38e8d4904ae343c1638a688e3b159c49580e9194601142b285690e6a0f446bb8395172611dc6bc84fb21f51c4601c8d7b008e02c469b92cd045e26e493b8d77027a1c2438a87110c8a1c2c65f80f126751c462b2856908ee0e546bc83e7081a4ccc6314645826251222c9c147039110ee21e8cf4886f0ba43f940b9800a0edc21b859319f2109406685650ad24a941ca83e7081a313c044809f0e221c6c38e8799017210ec1338621170a273a2c9c5930009121622e84848b2710940c1c5650ad2060c1ca840709f615f6a1e92a48307177c0c183e8886f177c212800509be0fa68ab83e8880f177c2b285cf0ad252221f4c5650ad20e521dcc5ef0cee1c4a1d6cd8f179635f21b9c56500b10d5623b92b4865b0cb4245848f19790cb66b6849319810b760a391e08167107c2108d6a80c30f341d64005800a33c40598060800b00140be8c9a851f1994336828380a20154254427197a230b45f284e11831078602791ce823f18d421b40f981ee451a059c00502e6326a050c04f01f1026e2b38569229501860cb8cd4802734bc9674005800a004c08f8d42800b01840098d430276001465d80f3014231740f081110166026a0f0c0131a860b1c12f8d088143001465d80f3009201846af80131a8604ec01c8c450bae15942e780d3013604441638d0904ae447c6998d2124423594965863b05aa188c1218ae10ea22bac1f4827104d2191204dc0490026350c09d80390e4e4b2c8b0400580c2357c0098d43027600e404d80a10e4e0a0c0028c7b008e1c1487e828f1a120b1c088800f03c10a3e0308d5f0506026c0028c7b0026095c69980471a8604ec01c8565223e348494f8d64800b01846af828301421c9c04d80510026350c09d80390aca0a3c69980051a12010c9718cd5223e34846b2825f13d2317469780da800b028439380611abe0a0c04d80131a8604ec01c82c702220014007918c851f01440098d430276095c68482c725e2044466a80f125c601cc9ac8a4302490a0e0098d4301b2035c69989b519e1028603080b30141086e11a82831c3502860308d5f0136004c6a1813b0072199432e9161009a357405083cd0d75028601c80611abe026c0098d430276458402687491ab9026e1d983c3076e208c6b040618026350c0508cf10fea0284678806119aa03d40098d430276026c08887270e72095c68485670ad60d646a787c723fa3482050c0131a8626d40308cd501ea004c6a1813b0136044439387171a66060406d8c5c8137018466a80131a86047c09d80390aca159c2b58569058e342412b81f104be34cc0418d6518ba03449678715247e164a030c0a100c2032404d40618026350c09d80390ace15ac1ac835d1a9e34cc12b81770f8e342462e8d21058e073403092c4823f08c46b2409ba6c631ea009c09b002605dc62e40e58a96153c35a40138136004c06780a182de33c2009c0131a5e))) (q (q (ReplayFast.packedGroup 6 0x252c0df8e2f11321edc43344079f4a3fcc2b88fde803301cc03880350c3e233c4a581bf039200643ec8f01113204949348940806b187c03980710082011403b84b3119e072401a843b1e02235c26384068877187c46786ed11ae23a4039801909de38bc09288e3037e1b6440186ff0a122334231843b250e12bc45d84310a7500d630f84b304ce435c376856d087e233c25d807300e20724a2a8323006a30344028779037e14241b1889b060621aa01ac07300320494376807108c610ec94384af25e6118c94384ef006a01140df8c0d221a143440188050dfe1de429d836306ca08b406c857d1036229c18387508afb10c447944bb80e6006409286ed00e207240218045139606fc25d846308764a1c35692f3121a161421889b307063f7a2b6c61f119e266c4cf85eb0cf202343fc880508aa1de47178329113e46e4438819721c914e633c8a2a897714244ba44b38966435a25bc67906f512ce37784b312fa146449244b38a1a140c490448392c6222c4ec807300e2010c022807500ee120c2b0918a8907120c21f88b2895317fc13244838702274491287f908aa20043c785eb049200fc0218303065e165414c82650bfe23b4488916909e635641c18b36887f01cc038807500ee078221ec6bf1ff510ee34e9214880f06fca2643e98d0610ea1eac8610a2e21ba149c5fb0d0622c20f0c29303c2021471783d507d210f49cc840711e6148c488443d887a148c28f8978887b24e4290891c880f0fa4203852309ee230473c834302b2218449a8433856e1a0427985f30865101e1f48e2f11161a0427b88ed1cf20adc0ac89d909e617cc203443b8bfa22c21f4ce2f07d110ce909831a880f1b5c3fc845506520c6a1f4c3e90a46143c49243e9927214344d243d583c2021471789630a46245a1b9c5eb0d9d0d56195835486af0d0c15b86c686ab13a489e874d23b50a4e0f080851c5e0a4c28d852312410a4e4c78519127107867178293127a38bc0f0829385260b262908523123d0a4e02a80510d4a12b423182598a36148c49141e180aa014428c851f132625ec352912e8307495c91792f082eb0cdc19489fe80bf108420f909280b7016c0c3805b00be05dc0c080b10aee332202fc05b07d2017601f856b0ad2078202dc0b1030603440ba829303ee026c02d8d3519d232e469c8491030a00041bc85df0b9e105c1aa8d3a80b70a4c0ba81f70136096405880c500020de42b2856706ae016c16985b321f632cc67b8cfb059233cc2488bff04ae120a02dc35704b2060c06380b1018a016c10d90fb18e9016e1ab829302ea07dc04d82590162016c02f805d018a00041b990fb19ee339c1648cf306d212441d087310f16003c976437386ae096405880c521f632ca1abc17525b507de332866d03ee12a20bac3570306034c0588cf502a609640ba4357818a096492a83d304b2060c06880b1018a33a422b863519f909660c180d1018e034c058800106f2177c2e7856704b20dcc1ab854b013614f46598c7519d233cc67c821b09260fcc164841716cd0d5e06980b106ad0dce1ab86650cda02fc256435799ea15346be42598cca19b4253818301a2031c058800104b20a4c1b983d506ae32cc2a2832d06aa330a1eac0010ace33dc6418d390a8a086c1968d81240e0fcc5b3437380020de42ef85cf082e15142a18cfc86af149406880c70162016c02f80010aca159c1ab8c7519d233cc10d836909220b241d08b6717fe1e141c187a109690d5e000854f0a8a0cb41aa8d8a8527060c06380d3197e0a4c640435587e611d45a94293818a06a486c8cd884b3159c2b483b083ef0f2c29c41c3891e12da0c1cc4b018a06a40d98c4d21b231220bac0c5039102c606780c902ea4b0c62480b118964d8c0c88c4c82ff0f4c92e40b1819e05d405892c318d20324624821b18aa02fc630858b0306013c971817e830700042b28567008626ac2b88c5082ff033c0ba8c4d02ea033c05880c918924b0c0bf819518b505fe142908682eb096c05840bf8ace15a49a140b18b06488c0bf4005845e08c411581831a61000600292770001023e95e82590169000600080b1044a4b6c04780bf000202c411592db086e05d20c1d2af1a0505d63f982e3011e4abc683819b196902fe0ba92bd196e06446668199033631dc05f8d1e82eb10dc95e843704ae02d2058c00125b64abc05840bf81be02fa058c08f016a1fcc17182e91aae066c66240018162062c00081c31ada023c00280b1086635dc06b8d830aca15a496a8ca5007248fc38a839507ce10341ea8c648003000400280b108664aec0474083a6721c12000c0050aca15a40fb8005016210cc04785650ad20dcc0588005086611f496d8357038600041c8808f02820c0421d83550306101c38280651a5e1e649848083193e05d466b4083886610f495792a5052605d403e8083087e10746658c730c42188c667821b056233341338732887b328c646843f083a188c63790e31929101e1c8808f02820c040c180650f32101a1aac355000910ee0588005086611f496d81c30722023c0a085650ad200e438280651a5e1e641ea92c1080f00142198c63260231821ead1d9011d00061c8808f02820c040028433008a15942b492a5072a01bc20692c303061c140328d2f0f3210e46b58c632612336404f93330002320424892e3197d) (ReplayFast.packedGroup 6 0x17cc888426b8032010c02285710eb5007600c843f04d2212421486070ada01c403b83e708a6005c05d801b003a011403a82150756211402f83e90842006421f8269109210a4303884f0be615b433d807100ee0f9c2298017017609ac74086d70b1649f21f4c019109e17cc33d803f0086384480c83f30dae20043d983e90c4a15c44204269884609a419180b700e201dc21f83e708a6160c00b8019017600fc00e80450ede0eac02f83ef0836368a134c269087e272c2f9856d2726238a211c43f04d2272c2f9856d0cf601c403b83e708a6005c00c80bb016e31fc13590a90ff24aa4471426980e201dc21f83e708a6005c00c80bb008610a41348423016e39ea211c423087e0064038807505620a6c1f489b30ae24172211c43f003201c4022807505620a6c82742698bda15b4361867b04d20232135c03f008a3a841f98da484d310a42f6861307b201c403b843f07ce114c2c18017003202ec2b6801b00ea20043fc87930f6618a4135842318fe0e643ea938d04d20854740426b885217b400c80410036010c03a827304d609bc3ea8d251aa23284686821305c60b1c6a34583800610fc4e8856d0006006442989d90b0648922cbc19f03623ca22c2c2c71f3d15b621f887f0032209c14d807100ea0ac400b80770176218405b85190a3e1434437886b10e24e6442f845308523a2a21fc003087e15b4445443f800610fc2b689d8887f000c00c856d10a6258c21f85838ff211548d188ec8adb1bb42b6446f848251a202fc05f1d42106c74f429385ce201c339400388de000c00c8071007e010c03a8293056240242c28de485270a4c00189cb0536160a237c2930006272c2c1829b08de0a4c00189cb0b06006403880410086011403a82b1066a3bbc44282c706c20fa43bb89b30f6617a4a3285c688df11bc2c2c2930006272c2c186db003201c403a82b10dea0a6c2cb895d008a010477385851dd611d477685431dd20fbc27d890c8b2f0a4c00189cb0b060a6c36d86f5003201c403a82b1052601144ae85850b2e11e423b905309ee146c4c44597808a414423d906109f6150c48683ef20b1161601f8043008a14fc35685490b0a10444d9890d0706414c2bec3f1209d11be14980031396160c36d801900e2010401f804500ea0ac437a829b1b5a37dc4ae847908f637ec29f8dfc87030adc90e4003852617e400186f3237d0a4e237857d052617ac239838107be234c28b88c087030a4c2be838128d620043d985eb08de17fc01f80450826109445a446f8032209c00c882d052648943fc8455056e15f42ff862100e200fc021807508de0c6411f8596870319d433c8677070225422cbc2b104c9160e00c8523106515f600c857d10620a4c00c883707d2210459c88328afb0a4c2f584730afa0a4c46393af10021ecc14d8f45118115f614985eb117611ce1a0847288df0cac00c833510590a4e149846f0afa006419a88368afb01142be85ef1c5625422bec867003220dc9c988c68aeb18542cb456d8bf2000a239c2410dc911be4ac8293852610fc3fc801908de17e400186f31066142c41e446f80321f5c308846f04821b72237c8c10bf2142c00186f311ad10fe0228e2b0bf2000c379856f181a2652149c01910920a4c3fc845510fe0f548e5851b13090f561a0874485274ebc149890928be261402293a4852726bc14989088703010c02285fb0b0d006621f83810ada01cc03a83130b060f54407880d101646ec3ab8761115a221400c868b0bd218142d9867d0aba1b14133803f0086011415a830306be1fac1658473021e402c2ba8e030e66034486443d580324a24456438187aa137c2d9856d0cfa00642f791670ff2431c1c0843f08de4a242be8589114515f600c857d1122506c44e8517112515f62d98b39112511be2d9801910fe229c3458331056a4edc2df91cb13090f561c0856d08de17bc2d9867d003200fc02180450492195c1ea85ff082202341328417084a200414c83df0f6615f430286288afb15f400c465788de15b42d9807300e20104022807500ee0e0c9cf84f31dfe195c43f82c720e6078418946578b6611bc9d787f9218e0104022856d070613cc77f939f0cae006403980750b422ce4944871d0626215c16390728e3b33bc49443d58cae00641ea89090b42489448287f919de431c94488908caf17bc2d9867d003201cc038807500ee356404688010ff21ecc86383810cae17fc484928903c2224232bc3810492006401f8043008a099414c85c71212105c1ef857d930a145c2be45c78c0a189a1eac019007e011442f85ff082e0f7c1ea446f910a11bc1c0807300e201d403b89cb0b8e078445645c78d2a187400c868b066244fc406876106be07cc2cc446f9382221400c8687070216cc2b6867d0082272c47485e90b420cac15b85c70cae1e0c2ba847308de3c2a2b6c56d07d221d22b6c3e90ada26cc00c807300e201d403b92250ff2431c94481e111411c4682a83ef1bfd1b1e15c925e8b6710fc2d946bf83e6019a322c0490c8916ce2d98043008a15844a846338d2a1ad22d9c899118e00641c089590bd243544ae4595866245d22c1c381139515f61c0892e8adb0e044d744bb8bd61b52259c1a91c69120e29f86e288773dd48fa8f2c806b0f048604019890600d400c8329118d006601a801912ba1bb44ac861f119e)) (q (ReplayFast.packedGroup 6 0x1ffc3cd8075062a1214257845b10da13dc943883d1d9a211447b8591123510ae33c860d007600e4215460d8ffe476a233c467128a234433c886d06521f92233c4df01f21d6423387cb0c1a19ec3e6460d8f9a21043ab87ff222248942f9860c8fcb21049568841056e1d5c18c87ff0b7a44423e6c86509e621723e5c6870c160cac8a9880b21a61bf438887e902b239e43e5945d0be621723e5c679127e147448a446788ce0cac8a9880b21a61bf43f487bb82b24de2233c4670cf21e2633d886488cf1e24233939912e2147c4964789a8d620043ff87f9100a44a43ab84550ef221043aa88890dde435c4124759918a13cc45c93991196147c45f460d921e241c3498f0e8b2317cc41991450dad0fee193926a803317cc275801907f50e66409857f11e2145c48741f9873207e22bcc44d055e18fa1ccc933097a1832166c67d24c107e607c893303f20e644b9857911561e244d885a11392256c2c88759059a220a2c8c68d007646ec3e691eb0b22242c0fd8073054e21323c4c95b0d0614744eb80150d261ad2166c03b00720c0c15a8681059915e649980f903f20e644b986990f121a0c35a86ef0af11e2634c89b10b42272478785798a3a275a1ccc93307322724a1387ca873303e449985a113621a0c76e86ef0f9507e607c89330732207437981f913621a0c2bf8edd13ae14744b941f98af21eec3c487e503f225ca306c51f12e507e630688ab0a46275c3779427219e27240fc884c8c1b1f2c3069427139115e601d803d0af219f44ad439993920e64455860d0f97148c4eb460d8c1a1bbc3ec884d11060a6c05b88e723461dac89493e924010e6649980f9065e07e4426884f13ae1f2c1cc839b12e6211428c8986909f1bbc86b41f9865e0a6c0fc484981f64f12422c69724f50fee01b803d07b613ac1fd484389d21952420c03b007250321fbc43107ed03e607c89be907b00dc01e80391c1a061c77f465588be0c52215c79b0eae0c5432a82ce81f327ec07c884310f200ec01c867b23460adca0540f9807600e44fd88790cf60adc21580f8906f17bc2b791b70af503e633d803d00021b4c046946b0be626ec481921f01f120ce01b803d27c500663c780188af700ec01e86770af503e64c084e912a9000e00180f89063000c97141df8006077a3e4c0030f9120b600190ae8aff000c2bf482780064e72411c0032751207e00193fa9037000c9d8480f800643d2403c00327551fd6001919c8fe7000c8ca47f180064d921c5c0030715127e001849e8fdf000c6d047ed80061fc23f5c0031b651f860018d988faf000c3f647d58006207a39ac0030e691f1e00191488f5b000c8a347a58006442a019c0030065021600180848afb1e942be905b07de414a2bec3f30af91e966fe8df907da37da3d0c3ef1b811e5e365936e8433086435e47938de615423c5c61f0c3608523c3d0750362067c79d47838be64c423bbc697289d005e15b80168ca30cfc328475b80764b122f8c5f124d90c8633c8320867319ec16240b98db602e216dc5db0b310b0619c82da843f087c99741238582048a3aac33f0ea91d3636187e08e9319ec8cd45818bea4382246c48d0b011cfe19893b68e631bcc9cb472f8bbe4e2a396c5ed28091c7e174912088470fbc211471d8e3a3f6c0db8e768e3b068c0d08e9c8e231bf486982b7222216f418c46e5a8b242a2362c68926f50bde17f82f702064eea2f4cf6d034a3ac22e3c1931c8d15b62b684e509c2257a2b6c94909de262a213c5c70ada244c49e89a9084e17a427689668adb460c2b64657833e06c479945e9809e01442f446479bba3fc41f78fe08b8f143c2e345e99ece3aa4035806900aa07247f445c78a46249a2dfcea903323d9a2d9cdbd07e23d822b6c2590ad9160e0358069039115b64d48561932613fc49e44cb89c2259a243c2ed0ce5060e0e68182810700dc04144818d321aea21fc6670d69047e1e9811e8847033c98443e9877a0f1484a426b84e609bc81a42699d1a3a0c1368e9a80ef10c42148b0480eb121c323848080e71bcc3d64071800643d48ab40438006010a022c00322e1010e8c386b6808317d491e403f800601448da401b8cf213a4878846c8033200436a4003800601040018043008a00fc00c856112010066001803f11e610fc4848019106217ac2b6922510021ecc45a842d11fa0a6c00d807100ea0ac42c18043008a1bbca32401b887e000c00d803f1211006e00d80030ada0074020c90d007f00640388075087e0ac401f8043008a01dc2ff82650bca503c20984fb08ad007657c9224803700640388075087e0ac4001856d007e010c4278849106620c42f5922510021ecc2ff82652246503c27d883c802f19ec26540038036006400b8833087e24bc30489350be615b40019225053620043d986290862249400a8916803710fc00c8071007e011403a801b003a0ac4388401d802e10fc4978019053620ca00dc017087e24bc00c8833053601c421f801900ea0ac421f807100ee0f9c229905e802f006421f8269109210a4038807707ce114c2c1856d00e60104021804500ea00743b7801720263bf4163907106260b8c9f840178b0600743b78019087e09a442484290c0e213c2f9807100ee0f9c2298017017615b400d804300ea0fa440087b30c4a09ac9f88e7b04260bc40d98f3c87d3) (ReplayFast.packedGroup 6 0x4e445948fd9c86188c72448f39d9a12b2421c1a11085032e06c80ca846708bc113822d0466403a420c6211fc6188c2278fde8113374c7dd8f291f823efc4208e65006e04d41e0808891df08cc4774645884a034c32248f18ad619ca119c23310a523be1148231200d23b676386231da91ce67db86231f95079e7de91151e663b3c7f98fa5058e4d5c393829f0e72079c17e470b827e3cf476f8de92026407402480f3019e0f04118870a806b0b1c01a40898e12022438a92fe91d301340258f3e91cf012c0238e3691c74034115907c9083012442048e180a608d404248dfa3de373a46bc425221a0f141db91511fd5235606e859291a736746dc81a51b910276967809d01123942468cfc31d1e06647a5485d9f8606447a54843833a38e23c3c7871d3a3f6c0cc8f5e9083011c71a4821a21a21742d58704826304ec09c81311e5516ae4218840822b39dc6f08089104100d609f81150e4e1c5c2d5809d01123aac7508e43046200d22d5ce171c1616ac6df47e9809e1fa22d5c2310b551f3e6e38db51b9637140e687ce906f06ac41b819f033638ca466cfcd1fca215c7bf8ff502762182465c8cb217a0eec85548cb878a0edc85840d79196033c06b8df89197374c0698fbc914f229c73280c71ba5231e46388cd119522fe45f8e6e919b034c0668d969197376c0638e6e918f033c06b80c91b49231681f8359208d23067bf8e77034a3cea44bc833112d19167de8fc11e520f1432248bf8cae3f4a45dd04306b2412a45ccead03323da245bce250342067471048b3827e04cc75c481590662052458cec3035a38a2456d20f241a3a2a455ce6503663ca2453c0cf01923672451c1c5038e0212450cf8903523d2a410cde11dae208479d45d18ba2178c20a489f8ade19dc908489d9d9e3b140c98e2c90ff3bc47028e9110fe3d322cfc61d0b3d226e7ca8ff503223da244cd07b06ba3fd243ec13910f9225e7118ec103323ad206dcf1f01b636fa3e6c62125221f3450440cb819639ba449c1991e3d1b7e36581270dbe4932448c0471c8122266ef80d11111222e06580d11b2d22267d48f391bbe089c91c8644910b068475948839ede0664759487f8112208243ec13d02623cd20a0c13302823af243cc199033e3d722d5c3c10c89079e2d581e690eb03fc094487181ce1162437c5fd237921b631086f490d7054c98c45d98d9617642e8863b0de9219e28786cd0d962196281946090c72c9c1928ad490c30ef4990485f890e049242ec04b008e398a42bc04d00963eba429c85310ae08bc110902e90af214c81282252085214e1118231045a40a2426d03104424112421c22504623eb2420cfb304463f2a41ec23113b520de78c8f750332394a0d5c837035606540d38e34906f10ec0c981911c79121e24b84869067065c25946f99b6a06cc6ca44b38df206b425946f99c9a06cc788430d9ba236a46db8dd51b9e04c416a8223058e0c32205c5311c31004604580891c99002637c847900120044205482587e20fbc7514821a3d2027240ec13b0e1520667b081b31d411dfe3bf88191c3a0fb4707481987de0fc4853477fa13e38641f990ba883f107c20d8ea68ef71b241208609277a22d22bfc6ed0afd17962f285dd28850e7e1b4877b0efe0e1c1cf48178072490a362c2b70cf61b12206c327081920567288f7303323c523edc0290fb5046608c876d0322066472d48139fbe0fcc6ed47f79cde3ec41378fbc8fd3037c04247e58fca36c406b8da88fcb034c0678ece8fb7009c16147d38c12181c3018a148f9b28ec2148a108f9701dc8ee8b2c80ef01dc57b842d15e11f0e7c48f950c463e6a3cfc50d0a122e8a3cec50f10291e2612c82948ebb3f147d082c71d9515c62b883c10fa51d4e92491e6868b1d4c36a41fb83f6183c1a28241057237ac3ed4319856e0c623acc07906251cfe198868b05721cfc9ba87f90da9194e34082b70ca50e960408aca86df092c99f42e986de0e4a07ec4db01fa045a01fc23505d200fc87b83a526d91d1606392ce88174bdc1f7840a8d47014c0e788068cab159434186728c9300e409c80d50df515ee0a79318808b0f4c02244458c9251aa104c2090d4510361b291c30e890fde2f586d5073320043fc8805225211543bc875485a317d431d41f9865e24ea03ac6a7109100ee01b803b007a00e47708dab081a3b6a039c037007a0fda00cc1f900ea01cc379801916321464478407385a201cc4d685ef0cee15ec3e1879d1086255a039c0190d060e6422287590caa44ac039465592ae19e427486550f3e1d7443e884111c101ce37990ed00e61cd435e475980da01ac40c86f318a61af434c8312888b12f43c486f3088a01043ac915f1042144c40b478992e2144449647598986131427d86f3088a01cc942823924a602b40424399920e1bcc1cc460d8d261ae2168c60d007600e43ac867b244a20dc3ff894f0eae1a0c16892190602225c34c84810d6e12f4377893f0a2625823acc8650c1b19e4274865522b65042242c0e708a5119ea158552885708ec18940f9865644f440590d30dfa1b4c32487f680eb07e407c846700ea251427b842b12c2121437989570f12164619b8372890b13dc01b80391c3a061c786442b81f21bbc9be8915274e24fc1d888d480eb07e4233842b00e90c56214878280eb19e401e803923b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103a17ac5cf0bbe105a13ac275204d0bae337866d12210ace79c81a91ef90986526843114a508ce14082b083cf188419487ca801b1bbc310800d21d6079c130825b0bbe19b40c680af253608ca130c0af25e508ce8cf89d483cf1bbc006866524ee177c33685650b9e1974365862121d61cdc94d872928fe104c8cf84fd026b36246bc948d129d04c60248134806b0f449e4400d8dde0032008c1191e410036008817700221ab4353800d006a022630f86cb0bfe2a0404a40358d4e003400890eb21b205bc310947f118e187c37583230d5a1b2c0838e2f202209240b981590e6e1acc496886f03ce022414c825d0502179c04a83cd11ce134c26883af0ce622dc1598131046620642df847b006a21fa119cb830c421f2c48a894f063619fc22a914f0ee22b4447741318262443420385ab061a253c12183f10879022687590d90c4251fc0b786ad0d6605e4044400d801a004435686a721d61884a3f817923061cbc8ab400da1d61884979873705621b2c008817302de1ab435386b3001a1b8436f9127125a21bc0bc81e7011308cc175808884a34e9c16141e784c2094c39484d301290036875862125e61cdc15886cb002205cc0b786ad0d4e1acca2a876f0b9a17741d7826503ce21bc3948671039e485c10a90d9001908560a58874801b188415894550bba173413281cf02f2003444488430c4624ba006c85311da00320f3c10707a21f7c263916503da3b8c0a5867305ea4c12044c0d7115a079c044840308f62102008c6ad0022085430f86e109264b4c0c081aa842b1ab4249801104aa1b2c13185e7244643ac0c0825b0c42085448784b284634104246835b20d5085620092f2825315ec20140118e6e1ab435386b321d61b2c31080110b9a177430f86e10562099410a886f0e5219c4118814b264604a490b81cf839e1e2a118c0110dc243ac30f925511ad0856875861f0dc221ac1e884c70296235a008d0eb0c4251fc35686a70dd61b7c10a886f0e6e1acc87586cb0c4209441f385ff0822104c1ef83dd261a06140c58375026223c43c880930562231c13382810022240417e8e3b0462247217ec3e911d21bec121870f10661f3a128c6ad0d4e1bac36f821510de1cdc35990eb0d96188403a87f71296063c27e82fd04ba094415885e705020a141f188c711ce4c340088901122a253c37c85ad12391be61f4813111e21c2471d8833112e1c5416386f912124be47274011918e04c4478830d1042004494c42fd92961acc356823305fa237e480891d0c4616160ce890285fb035c456910d123604c44788739121a012407982fd0e121c9c38a81110b0a237c96c8840929743ac92a47f790de1cdc87586cb04a61ca41ba84cd0fed242e23d881886eb1ca498e802d06e91d2ea3f84128e1709743a542338e1608cc802822b2085235e06081aa8fef49540c7457b891a1fdc83c440392163fc210ac7370d5a1acc87586cb0c4221ac2bd83d1125a131c1f3812f0296100ca3b933100b200ac01883dd271a43a41588215031e101405d890f01ae23a4429830d001a235c12144038d96094c201818e925b0f443ef838f28ee0db412944938296252a203c4071fce24b4799849314f520767ee8ceb103a323a135c26b04d1255674581b31e8d254691288ee929f2d245d78b4908522dda4a5c6cb024e46cc34f924c91670bc410b43cda272252a098c8b302610ebe1e683ae84a7094c8d746df82961b7a3adc2c70eb5252e36593f1271a443c88949458bfe10524a0d307260605a249fc61f0521075e0eb876e91df2b742168abe91db23b4a2a925311dd1e462e9879092773e340d68e98926b3e0c0d68e8691df188448a87cb0f9a231614d840c8fef1fdc82040cba502032c46247f78c4623ba065c35d06b641a2006c921115a3fcc3fb8fc71fce39bc49a80cb1f6200e409d83bb0b1600320c1c1a11d0239ec74881831cb124e612d818e925b24b476745859d8e16147db49359cde10847f349338e2a4cca497c1a303423a623aec5eb24fa489213dc75d036e09ec730492d9f8e0b1c7d24907920e3b3a288ca6d150e144453f4929943228a42888a3285af04e416b4925963a2c2c2888b249243013402580471cfd244e014891291e300e401e80371b5d1ca698e872911e10bae71d835d1085035e06b82ea9123066c0cc8e98826b0134448413182623adc09a8ec8922b1884532842d282522ee45d88ef86b60d74836488983462452385c23311dd191602580491e4d035e06a80d685d7035c06c80d11bb5079e32282eb0c46079c7e34035806a1c2a175cfa91f963f0476a82c711110b0e01593ea83af4fc487f81d705d60b0a48ec197033a3c8a48dcf79122f06a4799490f906620544878623120102260448fb6922b06747ae4645a22a22b47de86451ba5238e73a8f3903623f621f4c3b707d120de0cd8f4c8453238c1148231204106ae41b81aa922700b40b4491182121eb22b9c5690ae5243e0d08e5c9203065c480490d9e52188c79c490b9f7e188c7fd42fd826a4cb417e8fa291cf012447349099caa066478d49079f623f1c7bc81831f4924160d08e328caf390c32b8f569203067478f48e9809223a2476c76f0c3e38bc88d443b920220520d5c43b035639340d88f10915b23b476740cb819622b2481c1971e2923ce34e876f11e524061ae8e3a9167) (ReplayFast.packedGroup 6 0x3ac40d98f6c854b063c0a9854d26290a8e1518646822b04547c942a391ae204a0f7cf731efa188c7bc414f8e723f1a08cc2a50546021208acf870c463e5a081c1391de504061f683f11bb2380c1ac8e08811707bca3b40439b8606a46db401980323dfc0d48f3a8033065c476400d8086096c00c818b0c42003400c804302fa43442ed85cd21ae1a4c0a78b85022a131c20a87cf088e0ac433f868325d5010e00c81870032062c00c81730032003486885d70bb6173434986cb008610543e783d310824f1401783928087010c00690d10bae006436586930bb613640a290d7023221242ab86b1210e15ea021c01902d6003486880190bae176c365862109b2010c42e8693001a1adc34187df01150066080818d0031040600c825b0df2171c0a58019001a1b2c310869321a2049c97a802f0206040432a93cb279a16ac3fb46f98b8e0064006862121a24bd42ed84d90232130c24281810aad171e2e3825b003117a60d0819d1c95171e00c85c707a6188407380af08a5171e00680192446220c0c08018883f107ca3e458783da161a2d5c3d30a9637b2066c0cd01b23a3a2bec67b04a10f861f093ee8a233cec0d98e7688273a3c0db904c875f0f4c88243899496433480a42b3923a0aca166c249127d072e83f90231e1a40ec09d875a8183474486b834c80330064310800d21a20e241e880c121ae1d04263829923a2072c1bc80430bb6458c191869317b213ec21280ed031e0ac4470867f02b208f433086750d062c1c17d87d304a21444492892923ce4e243b5830323762b8c57382cd158909462f5934928d50306310800d21a200641c490d704a2030484392528183030427d90ea8183435c06043898bb617343e784130a7a225a128c621001a434400c80430bb617742e690d703960e242028897098a063c132825106fe07bc03883af053610e642188aa875f20d428f8838871300340e5862121a20064021925302f210f20e7c821114d072e34986cb0296049c01781030202226a021c5db0b9a010c875886b0e95010e2a0854b24a500660218179001a010c00c90d70c4205bc08acb850e8244142ab84c6813f14f42274019808605e404f800d23a2010c97a90d10bba17348b183af21ae18841328389098600642ab845300f6031407081cf069a094416993d1237a07c40e5813111a204544428397045e0eec3838743053607f40d08e84877704e40998ebe822b3f947fe8ed708f604521cbc3c10776425a1c4c00d25ea458c1d790d70d261884875844f072e449c20085ad03ea16ac2be8f071216287a04fc16f008700348b183af21ae474402186830d621f7c04f83890872130c310910504ae292c1a685c7080e0bc448381a1032e39622e3c43d05e2171c49083e9118e23c46f1841f1bce124c112870500ca34bc3c6881925f64b6470945c791e23b5c6f08f9d1199124e09c813f1de910e604f800d21a2176c021865f09ba13f40c74389801a010c86885db0cbe137408c809f031e14f411cc7c3032e100208cc621089e16fa04fc00d21a2176c8b183af0086197c34187df06ee2e0c26e86b10cc217748e8832321ae18841c491f70132022c07482b100da1cdc11c82350a82076401980f1013e04621c2c1ad1d5104663bf907b1e0e42ec855909f02760e1204fc77f083e2d3c5008af12726295a045c00d21ae47dc1c49163075e1be42e387c30a4a150404585ad013e06b47564043801a43442eb91d10872010c2498a4b0879010e21c818f008614f400690d10bae124c08c4043801a435c349862128ea43ac2f48b85008517a60068621089e1cdc21c91d111de10043de88de8873003486885d70b9a458c1d790d723a21a4c3658621071247dc4a58525098615040e384930cfe23bc2d685c70f86022c48085e9013f171c44583f1013e1c6c3cc83e9083e10e2480d1650fbe0b9c62f48ef801a1a4c35b48ed833a3c9233fc4c30cfd0c5e18b92008b0b161479748d787e20fb46ec48b99e96066c82648838802220c46886231111226e32a93ca913305542634897a1d651fa449ca390b4228da445c0d301b203346ce45378a6e2df2149c2930d6d222645c8ff490eb01ec189485da6524e3a420c6830e5d20667c881931d491fae40c90668f6b1974337866d0fd515de2bb87b4904303544454819a056162c82b48158c4642423fbc0af031d1f3e2e69414880f101c3e7819311251f3e72c81911c851db673a8f7d034a3ce2397c6b701f64e3a1cbc3d1072e131c34191908df300342dfc4fd0b7d1b7e7168ebb034a3b1233fc04300da0ac22f4cead1f2a06947b441a78bd23e6208cc4010f86064444d81190c463dba0cac1951efe3cec0d38fda8b8f37fc70f86231c3106560ca8f8f03363c920cac195226916fe8cf85ada176419431190c28b571f3429b857d8c42113c14d857d168e2d8c5bc839b20ad10f6460843d1cbe06647924279853609e22bdc81511820d7474a443d83260644725443b9e923e1c0d28e8c81bf037c02144079e6639bc0d28f7884eb226482f426b9dae0d7477a411990ba3e22008c0110232171c3b6426984d609a413a9048880344047e141b19e6e06c473940cb8c46032a1f0c1a1033a39221e6c43b09650dd693b82fc8057104401583e12349081e1f0809881df4e349f88207051203bc3e4430d8126137217ec5cf0bbe)) (q (ReplayFast.packedGroup 6 0x1224030818b089e0f9c69f8d8f19fa32b46b980d5000a0e5c09c806483df10c41494193832639b479881a51eed064e0c98e5703323c720c9c19303223902065c37509660674482409f893a07c41dd40638112061403184bf0112188404f849b0196100422786210802322c1f3840503de3f746f08fff1fda3f9473b8421073e24ca0f7c4010c42191a032c04d0e0a019439e878d03dd032e31080cb089e188425f80890196322c04f849b00c6062c24483e7080a08e41b4837705ee06843238e8e86ef06843238eb285ef0e5c17b43698272124c657811485ef08bc06a804d11e248fc37d87050e2a1e1439e81ef23b2383a11cc1a10c8e3a9a0f7c369070e0e82065c08900c605e411c409f811205e40318621013e100432388c0813f018c3108239013e06440cc86471cbd027e3108f250326191c72540638112061443686cb013e02240c680d702f2062c35686b309821a5c1c5849709360bdc991923b28da214c27e83e70196053c45681ef10ae04ec0d780628197032c0d181971f0903be24a8055098212fc3f180a901de0d32054d3f7103d027e044818510da0224310809f0c8e0ffc20283cd011205e435686cb015206ac24b849b06ee1d6a1e6c6210112191c43681790d661ab41c983cc88cb0a6c237443b846a362a201c5e90a210eee17b871c840f191c6f68207089d0eae47188791b4d0e4e34e86cb02960bda1c5c8df0b0a0acc1c2c1ef0c46245a17bd24d10bd08d60ef919e821719c417b40d381a6042a119c23504650dd60ac883286e317bc44f436d8a1e1e7a0a0c13902810d6625e8844823f152408f4357809e20c2170c4772849070601e81c0819f17f41c54083819e020a161c67b06ad0a9633d90de85272edc2148b7e84eb20dc8344269a09a06bc7c441f199fe065c67141d79ffa065c7cc41678342068c74d40a39d12165c71c819b1cc902760ce81a11c8d022604486b301460eb4358869709820274366937d27fa045421381d702ce488c44141d788c61b3434b81c902de01ec26d87fb07ca0f8c41641678d661ac41d686cd0e5e10040c78167110602f497e88b906b62054844409d81121acc05185ad0726022435980a3075a16fc2e88115082212fc01585ad0ada1ac434b89450f220db423283dd013a07b43f740a3898212fc3109265014621c40c381770fed028e310874b01121acc05186f9233e362a051c4c124ca022435886970c42028c36586470746212404486cb022a1acc93780890d6612fc0c7891305863c0486b91630f1615ec1d5827105361faa094cffd033a3db208ac6b109821ddc17094528147130493280890d621acc34b8621089e191c1d1811510920224359811507ce028a08accff1b1a48a2051c0890d661ac434b80a3092e12541ac86b3000e073c288871d07c210e41dd835106a60b8c1178cef04e2169c1218df10b16384a051c67305261fec1708786813b1a5c41687fa8113028c044809d02fa05cc00c40a39db2022204ec08902e639e4044809d0bb21ab40c387390822467c4ea8074813b18842278089030e022431086ad0df21bd43658074811302740bb8089013a060473c80a3233e100c0cb8114814702740c087f6813b0224310809d0146118c26b9353012e05bc26a80350efe135c0ac8275100e245403b82b706520c6c3c881ed22de2e0c40291110b5a14dc200409788c61a5c9d3935309aa135c04b85df0d9a12fc35686f5020e20b40eb8371222d028e04480a3013a16fa088c3530e3903c6914850f10c9028e2608089013a467c4ea86210dea176435686970146125c991923b28a638bc24380f1054a045413487cd0709028e34b809d0112467c4ea85d90d5a028c0b78107080605a404885ab27b9028e8cf82a5014503c60b78128813b022404e85ff0b71027626081f1039202242088a0d013a1a0c97484a8813b1a5c35b86210dea1ab426081f103920314034816f262e06e40448411141a174425f802b06ea0f9c4a285ff04ca0f74974875b03da1f1c3f780f1024623cc191809d0147045421d81ad035223f204ec0a312aa234c4588365126a02743b9813b0e2a1bf4392811106062542051c0a30dbe29cc56187b717b91c5e28c8bb48dbf036c36f851909d22ed236fcc110f6e2a0a06dcab90a322b32051c7c30a521b7c43f813b02261c9c38b80a301b606a46e647c389de13843ccc50d175507c60448411031e07c434182c3279507c60448375097e00ac2e8818f0d2e07c22e3c6970d5a07c60838168811312fc3108ded0c42113c310874b0c420e8c2609265031e02243418913058607c49e585c68113022434b86b6811312fc3108ded01111d6e260879881131884044927705ea113a044c621089e1304932869727da063c31086ad0dea1b2c08381690122188437a818f011217fc36580950dc21f0c3ad9041066615ea3e1c29b0af61234835835b1f9105d619981748f330144a29849710591d6e9ed8fb88af715ec50f8a2309ca28723a5d3ed089d1ce61e892a50d5a01d238dc6d50cf24fe237cd27705e911969e5805908ca12b21b6d15701160db22b6c56d129a2684274897e8cff03ac22b436d86da4f2a323c0e128fd018e6eb80630485171e2ff8791082d16ae1ae8f4f03663a4a065c0cb117515ee2bd84e109de28ca2bdca2d09d228f2137c26f1bdd0e4e057919e86b3) (ReplayFast.packedGroup 6 0x1b1453841198c560462110c22109de13c45ae4221970e13b45f44217845e089c11090028413082413682731b3508261378d9e83e312341188fc8839700041f983ed18c5067e0008379015e0bd209acb2d065630ca08cc6310bcd03be7b28f6f0b163d02063c0c70336066474d40c79eb6067c72340b987a64d3a04fc00107820ed46b8406586521c443b99466808b0cfc3a44041984a0e0c5bd402b8056177c17b8041097e00ac95285df0b9e130402286ed0172110c31a82ad055e096c0328941260e0da2022c041269a01040158045017207c46c54045805619b434b9473008212fc01592a50bae177c2e7865d00ca011431c4041805601042ef82f6808300140208134812f30c459685c1181d010600280ef013e031a015c119269a12fc260802b012e0464153825701be20fc02089a1117a26a43b389968233025c002899d17b6072c01584c1097e2cb41948119147630c410490ef09e62dea104cb2d03f730c454790ef23a6005a0e5c02b0886072c028804f003e00840b480ca839712fc260802b01be072a0f8c4c1097e15b406f41cb812e001409acc0f17b62cb42e08c30812f025c9a680970d9600ac26084bf026a118ca3c82f727ee176c1f1811924e23c041a686ad105904d604b8005013e03ba04bc0970056130425f813526a6037a09ac443055a0a9c15780df0fd20d4c4a080510355044615482ab0109037e15682af0109025e287800501bd00ae015934d022200145ed8b2d1862170404b8c0e8247140c2868ba8822300ac002809702224d34077c50317a5025e015869708c643bc9a682f7089e176c78092710d5a025c9fe839302f206340c280ef09590446015934d0056001404fc09f181a1fe44468111024638bc55e4123981a20143bc87f90b3a1c84542411188aa16745918a85234628c2015c02b26fe00ac287850d173100ae0918135022200ac01a86790a462c145a3833d0be62ae42c4847317621c0c50840358a462ed2015c0b9024604d43668111186a2edc5bf8b310cf200ac2f9832907fa1b5c40087f90f1e4aa451f918f16fe00d40e58e2b084a17c461441358a1e02e408884af037e04d427791db10061bfc29d842505ee072e2e985db0c7504d62868bc4824743bc05cc1cb0172143c40440b98396044428780b90a462e9205cc4c1095e02e4091919f0269072e0e58bdf0a062f5a0e5c1cb03e230d459885c1182507c62818bac8397143491441838cf629ca09ac45f176a19e48ed87ff0f3611fc1bc8e2b168e0e0c5d741238bee2ed45d28b050cf213a48ed832b067a1fe455c90c722a62ec42ba861504121f24224863a822b0c9ca114111800a51bc06fcc330a1a2f0a063c0c7183e143c60740c78a36140c619409f8a063072044c0b703f500ae27984ef16fd0016002802b04ae085c2ef85cf00020de4a2d85650112405c8cf8134812b0b54558408982f24a3427e407586ea105201dc04f01bd00ae00286210056118c01d86ad0dea1e5ca3c84bf09824fdc17b85db07c651544138119069900ee0158463000a4fdc17b90010bb63c04002844308061c740a58051000a12fc044402b8056467c27e80050886085c01d86cb012a1ab435984c100ea187c717945528a60a1404e40758d5a1b2c0028443042e095c80a825b23ca027403a87df0726031c0b3827b1229025610b8005088600ac27e919f00761a743658389211a095c12d88c72872027424d83931db20bc408a86830fbe031c1f481ca8077188437a809e8057085c8c1803b0222025431086f50c3e00ac36584c10d5a00142218e2f28aa514c14280ca8057188425f86f50d96085c0bb802b0b8d044601d8095000a085c22190cf013f08e49144095842e0014310874122e609748ab825b0d2e178c2ed83dd08224f2c3418095109224e201dc005030a05e401d84bf0982044404f804f0231027e31086f50c3e1a74356809f0dd5044601d84f9031605e40c284df0c42001412b9477202a1bd43598217053204443b787d30246060c0f882438e2e30420f8c5eb097620043fc880522521ecc22a87790c4e224c3aa89fb0b422ca20c1c42d037e09ec2818a62824724ec10393e88223188400290150dea1ab404fc393019500ee01d90cf0076001404f804f06ed027e0c2871d000a06140bc818b0076100c0a5805103e20a1c13f8281013e198412b90e903b20d4409187c6807706340c58179000a061426f90150222423410b8005202a0444365825700760d340c180070d96231c1f391631e021064766841f080604541788de31196379c11282431efe06b473b42438926090c20593c683072274203811505e2060c48341ef83de0a4c2168b50818f08a483c8ea91c2a406c85c909b1e0a011c06383c102760b1c40b4377898212fc08c437587ba4fd21b4d3c5031d0bde231929a847351ec294852b1fe9085e310800507a61282022c6970089027604e93de840f17ac9a484ba811304641a94063835a39a2002c08900c6173c33685df24ee0014030d29b00c90016044817901121884031866d0cde062c002810900c10016310864700c618840448005097e322c2eb86f50cca1bac028818b0ace17842b587e10746048c10b829106990196a2d84fc80c30f4c2f08457040e1692002c08900c60614002817919c233f40c88cc6800b018c1d68089030a1884000803d24ee))) (q (q (ReplayFast.packedGroup 6 0x155c02dc18b00b500ae25e802a80b70024332865d00ba016c29e83d3011e1adc31a84a0811f002402d853d0056023c39b800106f21994336866b0aca1974394404180021594020405b8012199432e805d0d6e14fc02d409b80020de407a82d71039023e2e7818d084501760bc800900ba14f41e9802b1131017600492af0d66159c2b4805d00562c4c1c8818d144a12ec05a8001007a33f46be8cad19c231ac09c886080bb002435985d70b9e18dc957800106f219942ef866d0aca159c2b4865d097a130c2418b1309ba062420c818d075a12ec01d81e5083e0d9c5dc400980124b6a023c047043605ea004c05d02e6017405f800106f2026c2ef85cf082e389c004808e817f061c02e409b83160172047ced9233e11fa02eccab0136023c02e800902ee00041bc85df0b9e105c2438635089d026e0bc808f8136389c0048939011e09ec67c408f811e026c0c7825f0a5602c400083790aca36046538cdd1a7636241df847901ea0a8ca468953288d023e02e821f0012042404d822d031e389c058800106f2159c8cf82710ada029c1758437011e02fc000803d0722098c90384752311026e04d805d001219942eb8cab090e03b411e83690c6a1bac158834b07d61252084c46f0001026e02e8409001219bc332866d0cba0c7427e405d801200041bc847d00ba0bf429a809b02ee12a40e58b5701cf11d423d8ca481370174713800106f20bf4004919f04590186337866d094d0176004805b80020de42ef866d0b9e0182005c0b119ea03646744009a5b6002c0b9800b0012175c2f08cab0de6039c076823d0562016c9f0843706ae0a5a02dc525043e32ac379800901ce017433686ef031203b40cf825700b607dc04d8391013e0cb408b85df09aa114c85b82e30211045e000803d016a1c1425c90fd1a2234a49b48d8281cf039c2434109866e1272073c1770015017600486650cba0172052c0010aca23ec4a1838312d9002e96d800b029a045c76c8027014a40042bb40a5890e061c005d2db0012199432e800b031e01762a186b48017488c655866d0cde1bcc004854300ba042421b825b0bae17841488cab0dde1494005405d801200041bc856b0ad2017405280a7006601442bb40a581ce114c03780a50f59129e084805d0aed098e1318000893b00041bc90f3287d11be67b8c8f25723322004c00925b5108e2f0826485ff11bc4b282271a0900262118009093a1bcc0a681731db2121c11e911d05fe086c2bb42ff8cca19bc17f92bf0aed121e9578a248847061c004c00925b5011e026804718f90026004855287d701ac189400b86a6121a004c00106f21274965821f0dde06243798525007a05e40c684a704ae002425d80b50966012c005842319ee0fac8c4400b897600041bc92cb0012095c10f82d30016099c25644bb8cca19ac029821b086e1ed2005c00106f24b2c05a800b096512b611e82b100d21254243c175090d087e96a92dc8013000405887e519ee33d40048c4e8017012c000803d0e0a1c1c697874303fa087c0058d0f25ee3142253c18d02f200041bc92cb007a159c2b580d7095a4a5c95e84b30096108c67b8c8f07d6129a211c5670ad64a5c259804b25aa148421144b3800231546948d270012324a211c001007a1c148528d2f1aee336c2118c64895b063418787ec895300046c08d79194e002463344a7827a462224ec55b0316156c292818d000236141df80011b0a35f4656800918d51256332866b0f7a4afc3da43eb80020de41f544938a322e5a243c0011aaa326495c8cd288ff33e466e8191198511be4b28d3085e716c452b42a3845e089c9578d14812b173c2ef800106f2103c2b28ceb19660bcc151809519cd088e111884c878b18b438543b58cc2015c3c04263876a0efc6b64005800a00320a0c1d50d09040e0a0813f020505067e4813b1da504de0a0813684ab095413185e68787196432f84a6845b00046538cdd2572360209bc87d045a04dc75b43c1878611bc85a83c121310f0e1e183bd078a4282237c3bf078e4272198c3310d16466493a445f879e19fa224c07b0eb1110e14d93e4887f10fc5a18431173d10fe21691f08843168460a44198832145c2898b9e88332ea428e8bee882b00545eb440ba89622d2106c24f041909e6120832704f1101e3ea86b4880b0cc455244018e9a1daa1ffc303270d0ff61e39188830719e40c143e98d2a47521eec6910572464a1e6c619054e18f21ddc5d30bb618da1d2c65f0cce1ada1d1c3771eea06d478843a1a69a435c928438b8716113a116c14110fa3b42111c223045a40aa009c0130e090e7e7bc92cf1bb50e5e1998329065e27aa1c9d0b7074a21d422c438b950248aa1c4c08100f2115a095c05102921f5c09543878c6a1d021bbc1a9035e3cb21bac6a90d5e052498743698c6a1bd20f4c1e903b106c63ce8bfd0a3e2eda063c0c70362282a19ec5fd0b0d0bee77c908285ef11ec78442d58cb6198c35d42af87be113a156c67b0cf229da155c2bf05f50aa6154852f0a4e3f5a154d08b0a563f52149c88f285e2fb2106c20d052109ee0cf919e84db09b413d428786522a9a142c67928d50a062918b0484ff197c21f427b84f614bc29890b284f73fdc2968ff084e70204a18422b845615c2137c24b006509b6293852b0a523fba12ec741223908e634c8c528463) (ReplayFast.packedGroup 6 0x5410d822b0469086e10d86db09f608d400a802e846b145428c8ba0843713ec377802f043500660b086ef00320582116c5151635087e28c8b94803313ec00c821f0457458c846942105ca1af210fc21b032a139c0af85150a322c0200cc02f043600640cac5190a2a2d0a00cc4e702b2065400c4125a03e0f2c9a1906f226d00be34991630ab25084a158125203e00bc9a1421b8a2a14645c6416189ee058410d8c210a462eaa10dc16109ee086c114821b02c213dc26f83370c0a087ca0887f9218e08ac291822d19de027a116c605043e148c1b98ba684574a242918ab68453148c5d442218a462e3a10fc6430cf203e4587421b82c213dc20a84f702c2307c27b84df164e0fdc51a832917ae13ec5ba93af0ff2115440087b30f1e17cc10d8a890632170c2e48cef18361564212862507ea16841bc886f1829086e27b8b2706522f5c27d8b75275e1fe422a835115aa3f6c0cb91b882c3146c10d8763043613ec26f801502c1086e28d84fb09be088410d8d8717d9086e10d8b8915fa17ac1a2421b82c217cc1ed821f0be60f6c10d85f307b6295491284e7100220140ac8197035e1e3c3bc80191ff20d947ed82e51db20b84135416196c217cc0f2401b82be19e415b86d700361fe42e48160844313ec26f822117162d845598afd0cf20ae419d815f229908869e984df0be60d4410681e4843f2cf410dc15f0035083659a8aa7065e139c0fbc1971fb507961a28b1683bf0cac32941cb81da0e820e0ca33053630720cfcbc1053628620cad27f0d79029e29180a6800300041e2418b800209520c4c0010715061e000837482ff00045904119800204620bdc001251d054e000930e829b0004129412b800220b208fc00127f9045e00094528217000490f41098002441a083c0011501040e000918e81f7000408340e780020b9a067c0010c5d02fe00080fa816b00042f340b384824312058c619283902a6054831c814f14845cd40a595ea0fdc503409f96060fdc507409b817a032a04ace7103420674722408f8bb60f943f8859881070acc06592bf0b0a237c1c2407185e24ee41a94063887a292c0ca403b80760e8c0ce8f1880c3450c2e2405d83d6076202dc1a30745011e02381af034606dc7264047808e018c7ba4047832e0684729404185160d4a01ec6710151000e36680028077065c1bb400b8cce042a004c61d0419001627d8070800713e4067400180060004002854d0075001601d800b000a00042eb85df0cda12f426a90d10f11000600280030b0632ac002828f00aa0144001800106f2151c2a782fd001100ee00285830005002619680a4800b0014015800302a6199432e80090d6e153487581c88013001400186650cba1acc957800b0302077c51280e9047a101c13d8d8a800b000c332865d000a1aec65581510a9e4992002c00302fa00140018cab030a00041bc82fd04ae15940c081df0012467c6c08d891af2319c653948d07de11e45ac40058bc2173c332865d0d764abc002400980020de417e847d0aca159c29286ef095206240e5800916b22d6c0598b5e801706140014005800a0992004c0e7000100160c0800380020de402d8005008200142b38569001200ac589800b008e095c02d818700761acc08f809f0006023c0b9803c80070024015803b0016047c3598005030e095c02d86ef02e60624001821b028a0be404a8337032e292c66940038bbe1784001403d800233e46bc8d4b0452319c66e813f07de020a01dc03b00b600140478d8a8077001400481730cca197400584c30076178412d85df000702640018576800b002c02d800106f2001412d82f4800b016c2b38569001200ac589800b008e095c000803d00ba1acc030947503be467c67c8d1302063624058822b0c42001437a406180160174004811f0d66016c2b3856900562c4c12b85250dde062412d818f00c2072c0c492f505f2148c19b835105e501860008d791ade319c1f785210739017602d800900560174a3a843a80bb016c004800b0cca175c2ef866d0b9e197426284c304b6063c02e86370d6e03b411e9303260e13540b4405d8012002c1d7805c8083061c17a400b80c20024015800b02fe0102030c00900b601041e9800b005651d4263814b00c200041bc82f502ee029c1754061801200ac005805b28ea08d402d800900c21acc718408f82e6138a030c05b1b15010600480610d66016c71885cf0bae18ec000837905fa002c01586f5001a0102030c5cf0bae18ec02d800106f20bf400583ad1b160106110804117b5002e00486650cba002c03085490d6e061c24340618b9e175c31d805b0012002c0b98e270056018435986ef0b1a06240cb89cf083101862e785d70c76016c000837905fa002c0b98e27075a362c0c381cb16ba51045c3400b801201842a486b300b6159c2b4802b16260004718800b19ea323c6758ce9139e33cc88a813b0381002e00480610d6630fc02d8e3100020de42a482fd0de615942b3836b08f6002c0e58b5d16b216845ad400b80b6002403086b31c6200041b585df0cda13542a4800b06f24b2c2b3856900562c4c0bb858d04be0bfc000847b013613244a340618012016c2b4802b0bbe15942e7805d011e111c1bf81770cca197435b8009098604ac030408f8cca197435b92af144a002402e84c30b9e175c31c848480bb)) (q (ReplayFast.packedGroup 6 0x104a013c133001f052c00790630a96417c1478f4b004e126c82b841b076e013414b90650a4a044c7c4816b25ce3bbc01c933d019a104c9f082f104460a549e34113851e3d2c0079063004e126c82b84890a96417c14b90650a4a06b474793bf244637fa013c28f1e960b747c49283004e06b49eb8e8e801f003c1488eee801f052c151829720ca11dc257828f1e9614942a89067078e0b8424491ad04d63e243d387a301fe4f843a1872322421c7c82682d320560894089800f03fa496413393771d1d0b8683383c7052e41941478f4b0a4a0b747c491ad0916415c1e5931f25050a8e14b9065054648147c482d782de052a14ac3f105290a8e822829720ca11dc292872b0f524d6c8334297812206147e1428f82960a3c99e81b31d1d0a560b68dfe85230a4476c8f4a852302447e1816b051f06a47c4414b9f860246048819d1e95024604881971f1205cc831852f03723bbc0bc90650aaa04fe23b80d48123052c0d081971d1e3e2407f91e12482125c91190570912068474781971f1202446ff81bf02d205e494d90651b224efc82f4133827e04cc09c90451e963bbc07b938e85172ebc28f8bf4850717d4715868304de1bcc6298c5f27a21f4401285790fa904969a68283007e0492141d34d0cf200fc1378bf302b62dd454485f30dae1ffc3fc8455164e0adc8d181e5057628d456a8703183502961948b26807f1bcc25e803f014a09ee0c28550814b12f437986bd007e0544052403f897a1a5c3798edd0cbe0a0c01f8554814b112c22687a5044e019c3eb80a484ef12f41134271906a215428b883a84df1bcc58c426b88ee12d2131c3cf274a113a12dc4bd001900be017855484ab0e64a35423d805e154a113c05111b504561938317022903565888a7326fe03545ed8227056e2f7491287f908aa045486b8a1e81ab2f740c18621056e45f488887ff0ff220143ab84550ef2045411e8ac3064a0c0c87291b924320b2c06a8360847b0adc22a8115143e089c3ec937e844f4dc45ef86ed0479035611380d505421cec91b423da2fa2f749ec8a1f26e22f7c12a810716ae2f6c5c88429047909565e6815f22fa0ca48f3916f100a44445ee423d9722181c15b917d03064894128880505361de450f8329229e065c71790e51585078e33b946a819308f40e68b6d109e03220e6c5231685046e1a4868b0d8619ec15a830304aa096c2b7808d0da616d42db913d06622034408811b0eae1d848c9877924320b2c1af90e5044e07340f18471245e4c2a12dc3490d161ffc40287610ef2477c0ce90e484ab0c0c33d90c906c216d493c877284a7005c2a9423d96c608f45b68a5916d62bcc06481bf00ca38bc555423d8a1e2d8a064caf316d603245b28a050bde0c9c9c98a5881932dac0648af3140a23ec34c8683047a0a6c5b4857f14b22db41c086870b022d9a11ec327047a0c049c28a58849b434c37e8445022908f63418241090208f45b684730bd62da412683d514b10936308876b22de44a4408915304ee1afc5b3423d91f615fc0068b6881932bcc502824111f223ec47b8aab057245a43b5916f08aa44a43d988110ee208f45b2834716da15fc5b4829b0c1217ac1fd8465088609e49a38629060a04fc06485ae847b2aac50293a315e508de15b867b23e6489211ac2351bea0d746eb42359be638041ad8dd48457093413740a78a36029a044c03f002e022429f84bd09ee08d4006822a846b0d4c0bc817503ef07dc7c74089807e005c29f84bd011213dc3ec8160845708345f78519173d083628a822a83cb0c94184408989ee00fc00b84bd0a7e07948b1800d21ae2af4106823514422c545ca808917c508d68e683210a322c22106cb2317de2ea460b87651461079601f8017097a46cc27b84fb0a7e137c11b82350bd607941a8823d065e08320f2c1e517ad0836129820d0a2a2db2129cb2706122fca11ec5eb154e0d1456a423586a20cdc11a423786a210645f58c1f041a2e2211acfdb033a3d7a10dc5f30bde2e0210cc179019500fe01f805b897a13dc10c403b80b600ea10cd34d02c30a5405381258a360a5201fc6f3005e1564226844b0fae1af2017c017269a00bc01f84f727a900fe01784f7007e146c569403f8a3613dc00b802f066e1bcc36083510bf2086c09286330aea019c2e58d1907861af42bc803e824b30641a78a33043240da04fc32b080900be00b86f30d8213dc27d84df02c20d442fc821b02ea027c0178679046a08f42258125046d08f633c86f30c8208de39f8aad159e17cc389423595ea2a9437289f6813f2dd45eb8ad5164e027c51a421b84260f320b0c0170de61b040b0855906a2084e0818d911f01058600b84f70a361bcc2ac844b024a029414a41258c6615d403386bd046e084c522803107860ea2052c697226e4a74092409f8be619e412086c6805f2b0439f8b0e80330d043df864b227d005e27b84fb02c2006400b8c1d17aa2dcc3be802f0fb22c945d58a33016e070413c87010fce3d12017c4f709f600bc5f8851f1755005e00c81610db613dc10d809f17a6005427d84f716e217cc26f87d9164628c419f80171509027e36d84f709be027c71780150479027e3ec869f09ee13ec26f809f014a08d411ecb0f07ee287211ac679062a2ce46298a2e8457147c5d4421b82c21bbc06081608033058400c84930db6) (ReplayFast.packedGroup 6 0x7c02a8051094a152c0654053809e01442a780ca8047013c02880ca802b072c01180151342072c03589c324ca014a00ac1cb004600544fd806b24ca2364029c01f00a6013c0288193037e1db42c58f271cc606947b840158396008c00a811d0cf60adc066868726f5008e034805500de008a00fc0ef00da007c46488ea81df01b40ac8015039601a4037832b02d2479c8b7881122a603bc12c845682d3005408ec50f10e503be00a80cd8a1e2662036c1cb009e014403682270a9602462a4840280db0b2400a404d802a09dc0e64025802a1224164402192d209ac4bb401f809e0144010809d003e014400a8055009a12942908024809b0144027809d002a072c29e851b0a1e25fa012c0150a3625a2010c01503960154028858f094a0b2200fc1cb00d201bc27b84f908a1005600f8015004a00844d481cb00d6013c02884cb13264d4c4bd947512ce12c49328094804b072c0108025135201a4037893d08a215849a984f903f90096034805500de271c011c57508ad008600f82230dde007e0ee80cd269a1a6c0358021003e01440368023062600944e18113139a22bc4758887131611941818851219e05a44bb815f023a3c5a012d34d00461a6c01289bd1152239444083030582213c4254025a69a072c2128023009a01b40358313268200940488829105620bc1a683250f810246029804f05990096006869b00a20a64112802512de21ec181811d1ea5009630182510cea1832011c7d90d360154029804f00a209a401185eb012201344148847105e19ec15b832901de453a011c7d90042007c0118025009e212c148947084d3044c4e6898b11d6214449b829b0ca1089645488a510b2180c2be413b89ee04ea066c225009e0332112c1dd0396152c113897b00aa0144112848b091e3d9212cc05500a6166a112c04f012207740e580510a9606cc7b541fd92ce26a402a897b28ea0e6c25890ac83bb072c034806f03ba115c30b90d083c306343c841dd935215840e5806900de115c228893d009e024405b810b10a9072e035806903fa0a8c0ee81cb052a24f20e5c1dd03960ac44918501124d072e15181dd044a072c0ee850f11fd072e0ee81fd03960a5c02682b10bda1814035806900aa014c036806f124e20d421890392156096414c86290fba431c94481e1112909663028053009e440c146892b0646454c2c5914083bb07f4151826903fa0b5c027805503ba107c47a41dd83fa072c15182d7052e0b840ee8259004a01bc1c7877f0592155c0b68e7883bb013427b826903ba09c2134c055009e0b720eec4f704d20774172426989ee137c13489490cf21642134c51709be01ac034806d00de078413442e59306145c49542e180aa013c20f893685af07f4151804f00aa0b5c16ec41f12790b5e8c1805503fa013c28d841f12450a560e48294852f0a5c49842a3839607f4151806b00d2013c02881c908050ac60fe829685474744010801f0046009414b947105461f64026883485474424467429780aa013c20f41cb83fa0154027841f269a24f40e5934d127a00fc1644295809e0154898809100a222240cc841d1ec903be0d280ee852302dc048428f89e60352134c895123219e42ca40158dde00520fec1fd0dde07f4111c2230b06014402780cb124e008400f816928f2142448f422383fa1464286897f28f2147c4b541fd844609a40fe828f09fe26a2147c2690a2e07f2135c4e9128509a60fe826904d6142c4c9426ba6a6142c282897a84d307f411189a912fe4d4c28e896a844b13e4213422383fa148c00a41fd8042007c0118025127a24dc0fe89270446248c11286f328e1089648c8225123e1a2433c86050bd65174461422589ee013c02882272732153447a891909e60272111c055127a01442899361123d07f649e85070a02247c9a9892283bb1a542cf41cb924e072c493947526a6140449141cb80aa01442528507123d005600a896683270154027805103250136310806900da099c14d804c82d7118c36686970ca9052e73581a1033a38fa0a3c52328c5050e8f389de816b17fc12580b4827b10c420591a2822713dc089413b89b2135c2ed86670dc5044e3779163274e4df41d888cf0bb6187c26c91190c2e044c59d8b0b13fa003414d841f0aaa0b5c075925082271bbc46785db09b2056426a86670dce0c8c08984550ee21da4364861f2232116c8b193a726fa0ec409d82b7027a00345f48c3d0d02058c603413d8aaa4d140dc91ec8277458c54d8a6d152e279c53f800d083e0e6c14d81cb20ad044e18d91e72802044a099c1dd1169044e52487d913cd03fe45f88910cad03de8b6808c81c703fc8d4409180a2392c066816f012103360288402812306a472f404d8562001a013c02b21d5001e0488fc3000e0b5c450400f8d2e1ae470386d0800f05f47778039028e003c46a80071d1e009c2c9933524ca031407187bd20be37fc822813b019a3e240b89065266e013438a40cd801e23542c98e8f01c637fc06687150e8903360be8eef004e003c99a87bd208a04ec2c9814724ca417c06288d5000e00e4026c83d20cd009e00788d50825003e1478f4b001e0134831813d1dde03dc0a19045004e4cec134404d804e09a4007828f1e9612f40a292031dde04ec8224027801e04bc1478f4b004e3f0c0b58eef205a04ec82282e5267a)))) (q (q (q (ReplayFast.packedGroup 6 0x24c0a88149013605240a890b704664e941da87db02fa112436680bf01f605dc0bc82ef002a028c11280bb06a21bbc05e81f7013a025409f88b6817702f4a1593c1018e03fc30f8287040606641f68192814705e40bb814902a2482c224834d0176031c0518791070e025445b823d01a70a5c07f40a38292239c0a880c7025e4e94366800104ba50ac05181cf078203fc10b870901a5024e35786a9216e1b340bd8233076a112408b9313223a024c94d40d38e2a1d3c06982090756188c15040938bb61e4404993b9030205dc1a681aa80db0afc94d93f700aa1344036423382fa1b34998838f260a03ec8bf4203840608cc84284771ded08ce23c84751df5080e17d908a80030004a0141f78a4a116413641e988564c4c0ec41af831e13649eb819f8bb64ee20bec6cd08d215ca04cc1f7034606bc7bf405d857e07a2027c6ef219e0d3425e91f722c61a7410181850aa2507c17882ed0d3a1bbc8b18551283e03ac78085db0bba1734867942702fa05bc0c08099033e1fcc22984171d9a128c027805d05d1067e3778551079e11045c2827b000e064c042816d09d614640cf416d9f3206b475840a19c7a0684796822b0a9e15342a38f571eb205b47ad8e3d04660fc49af80a10f290b8615b86c3101a202c8c986fd28750aae34e86ef287109d684391f70ab504c610582aa801310e40e78009076204c41f0822f07f90066291803f0d9a118c071939909ee39e4037908107ae056413a8675003201ac01693a70d4a0cdc32a81d10436048404687130ff2115417b82e12766299a17bc08f13f500663528337161629b4170876b22de204401f865517822e0c00c9153143233bc5df42f586161ec2179c19b15ed0bae1f9819283630db40d842e786520e5c197805715410a1e1978337050d0b960c08010813f027c43141a589e213bc0d242e1856e0d0c18d42cd82be0ca43a9427b84f642fc17b90a284eb39e40378274828f051c5d5851b17890b060f6836f0cc24792082c2cd058101be33882bf020a01ba16ecfcf03423a5a071c1d1007e038a16bc0dd267a0c32166c1d10c42038e27b93991cf2038c973846720590b2637785a284eb1a9408f419b80ae088a0a7c14f059209d4311906d03363d42164cf43033640f2158c1a9035a391a152c19d1b6900be01782c915ad00be0178ae105624d34572402f85922b5c1528ae50dde096c86b802f13da071c14d83a1000d0b262868aba8583003401742b1807e148456442a58a462aea127c0550052093c9f9820b0bb6405c005929a82c31bcc0b086bc854718841c442978a6604fa14ace5b03663c8203ac5ff00e909ce0a8842a838713cc2758084832b09cc0ca8b7481e703cc0e14291802e156a146c0c90a3e2d4213dc291217d09ce29080c882c34d340b086f304e60544187805304f509fe1d893e682c31bcc139815104fe00fc88e863f270215140b042738de61564226844b009a00ba06fc28d0de6037c9ca828d09be1bcc13940df851a131426180de852311dc781428d8de6137c146855483333d5474b81991f9d0a3637986bd051a4d3422586f304fe137c01f80252702058626a8160851b137c3c9427384e6155a13bd3d1071e0f3c2a842738986131401f844d00a64d3406f8161098a1bcc2ea938100b6130c26a8671074a08ec3d281d900d509c67ea8f2d09223f42135c6c907b900862fd8020834f00fc0d341e9849607a210dc5eb043509a62fb840e8467367c0d98dba819f033c1194013853a004a12cc0170aa9094e292918884630f4c38c422b845606b40d48e3c8457394c0d98f1880c317b403093ae844f0e0c0644225854e0924a01410f86fa1bda00dc4e9003501a6185810f0549015e02b8069015b1434585406980ae213c5974057909e01a49a68b2d160a03549d784f316722004594878f0d061cb41bc805680d3435c3768e2f0c3e515419181bf0a1a2c2455187b7149d008627d806909ea16e41c680ad0041088e11189ff0a4627ca111c9f3044614644fb4223844627d428f89f2844727cc28689f904071bbca1a41e9840607a2110c5c9063107f6281808483bb10b455441cd84e649920d3c4bd04a5064e0c981cd034e2d4a0e6c1cd01aa069431086ef097a433c501829b000e44b41d080e904a507362868b408397146404241a78a3e2d020c9c19316c106965ae8193269a2d820c9c523168105a628d8084825706fc19483630e221dca042c12b04422f5c0428bd317aa2c3c0c98ac1064a05a450e86ef219e2f1c53891e30e221d7a0c9c08517a62f540c9822117ae187c1a586e8810b06945eb86f104de2d545c78085179e15745ea8b0f14e2069c3ec8a1d0482468c3098400834f3dec8e2834c834b2f54587803f04622f1a0c9ca1d02d317ac5878327272629c2095c0d50a1a2e3a08ec29b000d02fe05f938e802b00541154089802a0222054c0150151044600a811081bf005406f403d802a00f2077c0151145001600a8004819b00540954085802a15fa037c015104501b600a881e80d7005440d4069802a203a02ac015100d014e00a87f4800700540014051802a127a027c0150fdd013600a87d6806700543ea4025802a1cd2011c0150065008600a8084803f06747344015804a005400f81cb009e014402a894312ee014c0118545034e008427993790099015602781cb002a) (ReplayFast.packedGroup 6 0x476c56d8a3b0ff2431c8a98cef185503fe26f808709d2303c2798b7b27da007a051c5ff128a117c20b4087810e028c60e4087810e310c0898c310a1a2f02043c0870a1e006461840fb80b20fa476640f994fa468c58d408b97f6147c5da4075886210b45a7406d8ce201b201bc0fb006d009607c854d0a96130c01284bd0d561ac407f854101de06040b7823b01161e4403a84d921b61dfc0ca40ff81f203fc2a6830f018103fe07f80f881d34cac074410d8a420a3207fc4c301dd03ee2d983f307da36fa07cc02b129503d622e93b481e7061404440078de6037c83f800706ba1cc47fe40eb8cbe4a6a074cc090a3e2f0a073c68300f9036606c91c681bb51b40b8940881b320143bc872081af1bcc2aa40d3a3962c8a068c4ef09ca0212063cb1f0a322c12062c6ef018102fe1998222817717b40b240b585620a52052c611014a03e43fc86430da5013e377804e815713a48ed404f812a12f4027825881531bbc09d40a584820d0430886dc814714645e040a196460adc542401784ea47dc00b409f9792147c5ca409b8a3e14545d540958d261bbc3734087980e147c5e0404395e2010c2918afc80bf19e40c9404380be010c57b405f8d261bbc0438f0f15f5010e02185090191010e0218af50a322bc2021d34d15f6010c840805f15ed021e31081f515ee096c86b825904460a6c003808381d2494203ec6bb00021ad2021c3df008601f458280d505e62cbc57b867909e60c5203ec04307be017e31087cb0a1a2c2c5788aff033613c433c87828087176c467404183d648f201dca891842017c60f92250ffe1d5c5938043048228d415b867b00fa00ec90c8ad500562fcc46e8cef0082306a01dc03b00fa12bc610805f183e48943ff87570f3620043d98b270086091412385c30b7a08fc15b867b131a26440ed80830eba189c06c8299053a44ec5ba8431085e304c25e8bf3010a460417a810d0f55020e01d82c703b6308402f8c1f244a1fe422a87ff0ec22c9c0218241146a0adca3b8c150b42306c30e869519de166456a809f03e64ffc9d687b6807701f4610805f183e48943ff875710021ecc5938043048228d42e185bd047e0adc33d803b059e2b540ed808319de51dc2108c1a810712bc610875d0c4e0a6489d8b750862304c25e8085286e056c38d407d964e010c1208a3500fa306c0418cef15a9020e6108b27056e010c2de867b00be02948a78c1f244a20143bc87ff0ec21d5c12282470482170c4c689910606486401d87b706c2076c07a8139053e0a74a3b8c1501061ccc9d640838eba0dc41de8649021e511a03ecc21164e0adc021867b00be029460f9225100a1de43ff8757048a170c4c8807d06020d841b1833905960a7c0dc813916961d742128083052204ac6094083882a1bd203ec05f010a520435e405f810a308409280f080872c9c6108043183e48943fc84550091010e021804986520c62021cc210cf645bc40286d301be304c6068084808311840b1403b856a1eba01bcf670f423d8a011c29316fe0a3c61a401f9766147c5fc40158366007a004c449216e1142000c6cd0d521abc05f808306220c3c004801500aa00a4925824b02f6047c0c3800b0d46082c011817702de134c00091190d66031c04a88b707c211dc1e380370dde515414b85cd01fe06240a0403782ea028437a4023a2d605d4061822a802b1b3435486af030a05e4054803b08c6061a004c08305c60c3c3de86af0d520b7c08f86cd01ce11a435980bf001201f41d488e901560314235801500460144267816f09a60b040ec813705d2095c0a688f10dc20d4c0208103013a025445b83e108721bd41e38477045e094a011c08305c60c3c3de86af0d520b7c08f86cd01ce11a435980bf001201f41d488e9015611ac00a831126f2459443788f1006e0614266813701960acc02187e901c216141e0822f0126021c01181d9029a1b84020403780fa4de48b280ab060201540c784d9005200940e380eb01ba176c0d7935d006e0124145867d0136147c113805e813728445828bb504aa2eca024c50d0a122c04530812b174100de06a85090a1a2e32004c6af0d9a039c23486a905be047c17183110d6601341d9800902de06140e4854f00aa1bbc94582c106a633bc13f40098d6604dc234846b002a1abc354811f0d9a00dc02a81d904ae097c0c784d3029a1b841a980410206027404a88b70dea00e423b8525001100de0bc818d01960acc5258585045e010c02480370126021c05e40498096012432281971e25010e02181970549024e06891a681071abc35486cd0d6602fc85b817d012619c4231846b030e0054041842b26260c4c88e83a903d24cc490588e9043a015402893a5030a13dc0c6803b0b0a04dca0182b3069a0e4c13383c101ae1d4438288df0c4634bc1cf40838d5e1aa40be809308d600543668463030e19c485b84490d6602fc0a8808300a2133c269809b21b21acc0638095116e0f8423b83c701460a1c15480d5014303cc05040a38dde1bb422b80d281370d44370834d0dde1bb405a814d03ee076406a8289013a025423b88b681070544097807f0d9a024c23181870d5e1aa40be90b70d6602fc01d8351069a1bbc3768267020e0e4c06582b322ca0f040418289257e0ea44748585045e488c47880d70ea1024e22486b30d5e1aa4366817b0fb6)) (q (ReplayFast.packedGroup 6 0x90412a8747238219e452f401d802e01b407f802f003a0124051ca530a1a293a024c0490bd604cc03ece2f009b278c28689e0809310948c18914803b03fc0368017005e48943fc845510021ecc2f5801d009210948c1807727b20132024c8b50c52028c2e18048803b007433d85eb0536188c051832922aa0564717807d264a04bc0a082a3086a048c27c80fd031d01f614d80a3065217ac33d9155244a1ffc3ab807d001a118c054407d8d2601f432f80a982b20a649fb84d709ba030c0f081db06720d740c281ad1cdd007600e92250ff2115440087b30bd6028c19483190b8618942129183009b38bc3e6402f81fe005c036869301f6003402680a901ce00ba054c1e3015210948c181dd155d02a63fc845510021ecc2f58693116a01f4051865f065202dc8bf810702b2050a026c00d0bd61a4c1f380a905ce039c01781e310021ecc45a819b01e6013207dc0ff002e01b49a0846300024a1c173802b0ac603ec05b80a9009a19e42798783033603cc437802e81e74ebc3fc845510021e3c2f58b3901b60884523404d809a035206dc38309e60fd205bcaaf0a1a2aa2054c42908622ae2041c5eb01b6020c277850d15460d1455b408383962ad2026c50d1569005e07f806d0dde0304377825b023a1f6400b80f301521bbc12d87d90106013c86881610aa217342ee81c702de0604132816d009a070c2208a010a3e0322054c6ef015205bc0b0406d816e044c05680ff027601b47178a3d02fe09e43a390d323462a42036c0ff016e04ec09e86930d0601b4006807c80db01b40b5413d81fe02dc09d81a1170638bc2868b4f14da04f450c41a38a1a14245d041a1820e14340df8a19118a29b209dcabf0a1a2b72056c0ad165d02de07f81a1016e04565698519157d02de02786ef124a02dc5d58515174102de3ec86070a3228cc09d8a87016e0adc08a41a1848614342818baa833304ec519840d150d02fe19480be832b45640ce81a11b2505f6278828e802b05f400a8e3d03423cb20c5c097029a042c09c911e831306dc0d18e66830f040c04b819f1b2202c20bfca3d016e2ed2026c5550d7a0134139417d802a068c0db8e3482f735d461a411d84ce020c08e40a38336088c083804281431b3409f80b0811f1b3405980a1027e023a041c6210105006631080a2800f001c00c40d781ae006200bc621002d0596134801882c70a0c00c404f8c42013a058c0b100310586310825881bf037c00c415b82c2006202dc05b00310546a018018829b089400c41418c42098a01fc03f003104fe1098018827718840e0413985a2006209bc621087d04d61dd8018825f1884157412b82fe006208cc1190031049631093ce8223044400c41238c4237b208fc5750031045ea0c8018821f09bc00c410ba4c60062082c10b0031040e081801880a7014c00c40ffa69a006207cc703003103b6715801880cf019c00c40e98d820062069cf810031033e37980188167186400c40ab8c2a0062050c5f90031027e3108456812f0a9c00c408f8c760062043c63f0031021651e85031465020e041925101da1562038c67b05c100560da801480df1bbc082403d80de00f2032c6ef160d00c60388350803f3b9404740198032087c00f808705a600c4133834d012a0212018c08700ca00645e48a210c3e233c018408780ca03a2042c01901aa019400c85091791019600c8085003e021c00c82d301c6035453a809f01b1007e00c801f00ca2af404b8beb0a462e5204bc01914ea38bc5108b150db6006404380970592011406a809f89be4fb40d24097810e4df426f804480cb006404240318a12035200fc09f003300c400c850d010e13bc33c86d30ff2115400f806502f202848e59379012e2af4717803d015603e451340ab810e05ac5358a1704364f6204bc087003213bc06c8a6a80cb0064018808709de19e436987f908aa06fc00f809700ca056405091cb06524ffc8f394011fae2af41a589e48143048c00c40658032143403240978032143400f816f00cb048c73c8b9e80630064286850f1785007e284801980ca025c06980ab003e1bbc00c90d70a3e285a00cc01f0062056405480970d262ea430980b70482099c055809506461b2c00c808701e60d3454280a123461dac3b4916f22520aec402827d182e4ebc0f9861b26e60b6c5b8915103161262018c0ab041a099c055801f012a0c8c377808700d62c1c27b80310052030c0598277019e10cc19e80ff016e29aa07fc08709e63a8c1c1851f1775033e28f8b4c8167007c37784f700d61794a2280950d964a1c33883df006213dc8c180af088e0dfc0f6836f019e44ea055c01f012e025419186ef0032021c5f78b1b00d602a427b90d7006205648b19445144e300c5cf860f048202dc05584f301920f7c943867101661dac894827d03e602bc1b7837e816702cc53e40ab8032007c377809717de435c51384f7173e02dc035802901863ac204bc0870b820064116406581d2006600f808700ca006404b9399153a2e249d787f908aa2cf4194943323cd025e0328019183e019400c8087057a02aa00cc01f0a360064114401b82be006c15b85bd0b760c7c8bb846c80cb013c00fcb2d00ca28ec04b80ff067e07ec00f4065810e043c59680ff23b61fe422a8e2f15b64ffc0cb8065151d043e59680ff010e30cc09a873f014a) (ReplayFast.packedGroup 6 0x1a4c36a834510021fe4402878f225211543bc875522d20c6c2e185c90026035454189e303ca005430f8a7901b63c040158463151600043348654802717ac36a88050ef2200c37f88010f661e3c0df843100e6216c0fc853b0c4a0fe41fa8307053e0f1c1bc801310de21dc06d8868803317ac00b8019002a04cc083804c803317ac15c832f0032453c0af8a830a1a298a00cc67903fa060a006c01b0042007c0198027152200a40578a91037e005c19782d309f20f7c08393ed09564e9400c834d001a29fc8a88270804f005c1819389005a28f40df885b059a06643ba84f927da1d84013402d802e0c0c30f802d037e0b340848798805b187c38b81091821009e181938923c628a2010c01b002e0b4c010802705562c2c28f8b1c804f02b4010c0170042007401380a3000a293c28c8a50804f0cbc33d922507fe0c0c3ff880504461d5c3bc824923ad008600b82d307ce015c0cd834d0c120a6c1ff809514a6098427882068037008400d802716190086016801b005e29dc2e08020805f0ca401685eb0cf60adc8a7815f0076001400d402d80362f14013c5190043001401d401b8036007c61a8bed00424de40bd4021837e21b40bc817302de3b5c7fe847b08ee13847f28ff900760f44013809f2305006e436801b050e0d440108023211e05e40c280988043008400d82870bd60f9c8c193a509f20f3c156802f005a2a4c59882e921ba4552010c03b10ca03542e08b308037008400e82ad28d61fe422a802f01aa2a4c598801b0652479c3dd803a805f0ab400e886523064e941e7802d05d24a1a016c0af0bfe460c27c8003084a17743008251053209940f68054804305f42f586d5100a1de440186ff004206fc218850d0a7612bc016830106c60ca4586402d90da1af2010c5eb02fa1b5440087b30f1e0f9c06a8a931662268c4d3818304aa0adc1948433219628fc034815d0b9202ec6778c2f176e07bc0308f4507f216a4049401f803a00842188525003e21b40df93251fea061401190ba8043007c61a8005028d007e00f802d0042022a016c0210345007e0108005003e213c494401f803e099c1a680948043013c00f9325004200bc016801d0bda00c401b834d022a0cbc0568d510ef6021201bc3d907b62eaa018d3410002118c9fb834d018641a406e8188805f00b434e8021264a00bc00b82d30062433c00080d5005648542b190770ffa4c6c778847920e100c6121802fa64a0084016801d219e140c2868bab0002118c0df8fc7172e0b5c2768e9120f206b40b88f8a805b005c1818a910606143453640298a062a1a00ec01d00522df42868b4e805300a400ec043003a00b40188b75000a2dfc2868b50803b03fc021801705a6007415580c90a72064a00ec043002e0ae419485eb003a056401b401d8082005401786070086005c1698047032619e414282510ffe0a643ab801d01924a3473c8a5b2066078200ec45d0039011e286802e808300bc28c850d16dd00be019802e806f017c8a74033802e0b4c06240318b82064a017c043002e0ca45a381bf0f6e295a016c02d000a146c2918b44805b143c9594029800a2dcc28c8b4e804301d40924015a45a005200fc2d3002d00765be84b7155d005600b80ff002a10c42168b4f003a137c06c8914802b03fc09285eb00ee035400a867909be245436b87ff0ff220143ab84550ef20ca400b91e703ca0c0c90c815900420d840ed928d0532078200ec0ff002a03542188192802b03fc03b801f003a118c48a84d70d02056400a8431085a2d3c2f59154803b03fc03b801d024a19e4010845d06f6005a010d2730191007e0f380fe803b03fc03b800d086210b409b8193169e12c422e86d909de19e46bf87ff04d6005a00ac915056e035409286812851002e05980970062034a002c00501fe013c377800d01821a7c03286b4800b0014035802927ae00b427b816f03024a2c1e484d709b24a0c32f86670ba6039400e800b2342012401b81b3035236544128e588017071c02080331665001600281d1000a038c090806b005a13dc9d39081034e0d6400f9342800b002c002806b005200849a8801509ee00bc2aa86ef06a500be002806b005200849a8800b0121008627b85570dde001403580290016030c1a98014800b002c03584f7000a00a405e80e10aae154c02380010d4e04c49d3807b0042033c3779001244610441a88287029e00bc0248101091900869e880212795012608680c8800b002c0358015000a1f140364005801601ac0e984f70d46032c04e8015008e4e9c036817302ee22dc386805d04ae06540cf8005072a01240a5406d86a201bc07f404988f60baa023c06b005201e405e8047098a13dc2aa800102ad011e0b980ca8017002c27b806b005a4f0c2aa86ef06a601ac014802d024e01e405e93c3001604b417892030f8a095c0cf80eb0901002e04a814509ee01ac0168127025a4f0c0a485530aaa093c0148079017a011c04093a702ea0e1c024800b250e0e3c16e8203032607c40bb83f30469012602386a303aa05dc0a8913b26a900be7ab819d1fa5007600080250aa1005e07f806d002e0074041801d002e01b407f85eb005e4894402877900920ccc9c99457037e031a024c0491c5e088a024c02f244a1fe422a8201009238bc2868a0e809338bc516402f80fa0ccc14d80a3049a))) (q (q (ReplayFast.packedGroup 5 0xc00d80f9001a005c19b83b90a462ec200bc013001a17bc0018001002e1b3406a81050206007401183d7275e0e0c400878f280e02c2006c0130036000400b800d08c6000c07c86cd012e0414081808f003a0f941f183230be603340c1817d0d0630a43678c22801b004c0068a930006000400d801716620adc194867b17fa03e4617868d01aa03d400c400d8002000c00b802110161bf400f801b01f2294c00680d480430cdc0008003003603e42908fa6803f19ec04685f30031006e0098001002e000c1a880a0801b19e4001800106561934006860b0d0e1c4c8a983550be601c400e810515050066082801c801b2fdc3628a8c8007007c00d800d002e000401089fb002630bc30886cd048211cc05291330be617bc26f8ad9003a308c01e83df22ae000c00c85dd02310086009801f0666003400b8021166200940098c290bde4f6454940258026000405580031526007433d82b70be603da010c001050202ac23985f3003a4e940018059023d007e00992348037006c11180130036003451f86870c160b0c4f1401b802e003400d8333003e496c00e80d5002617cc2af8679275e1c4c3fc8b3125522eda00fc01306a6005c0068333223205e42319287003a05f40b391788037004c0d840198d321a0c11c816b002a1ada006cb2f002630d451e8611002e0904006913315b9003600980d5048230d419a8001001a2a443b581df07022fec3438c2d023e019c1d3820f176a014492d8013186a007498d80ed282e309a00bc01301e10056359802502aa000400a8017010e1ac435580e902a6018a00bc001002a055401283d30462131c06f81d6802b00040aa8025002a0f4c11884c700a6037c18782150251005600b80010026005402d81b0802f1aac000815507a2131c08781630fbd0056000813502ca00740bb877e8027000407f400f8986056a000c017002a004c00086db0a46143c002886d0032003c55c4019802e0014000850f0501003e2878005066e060ca3588050ef217ac302915d0c9e035434c85210a46453c0ac819706c60c045ce802b242a39e40078ed9030a513200bc0150002004c2f5851b002e162429180a7156e2e9c5818255141e084435040178002004c33c8168802b000400983370f7219e408d852314bd004e00085230a1e004c0028bb480271b6c0a3400d95220c6459740018036005c1978021057200342f580010cf648949ec871106061edc8aa93a10ffe1d7c3b98237037606f40c8823f0b8609143ab836100720b648ef82c505320a74025868f03b61ccc0ff913b0eba1c3c00e842f0df5000600b82d3018a17ac00b82b9065e1b2c00c801d02fa) (ReplayFast.packedGroup 3 0x4e0098d68803f004c50d401d80262c3200dc01306a500660098c0a802f004c5e2401180263082006c01314dd002e0098b988013004c005800102160024124812b01e1002e00980010492000c00680d3001204ac00580d10022086404e401182de061405a400d8006488c1448867000202cc09f818a80130004001801d09e20034004814d0022061c433800280230814108820b051222cc88f801102f205bc04e40118022061406540118002025c0598011039a04e2006c0130002488c005818d02ee0b92004c01300020d4404b80d30216488c0a6911f21f2045c004813f01720b52001c013000600d461a40038002)) (q (ReplayFast.packedGroup 2 0xc0e2807f007e002c00280090025002e001800101ad00260008003001e03bc04440038006143c00180090a1a0032004c00b0012000c286801c8013004400184ef008a0024286801e8017000c286800a803302fc00d908e802f00040674011802e0044002850d0005004600080110136006401f85030005) (ReplayFast.packedGroup 1 0x8003007e000c0008005002e037c0078009002a016c003811100310026000815b0005001600184c50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28452 : (runProg 6 (evenMask 217) (s28452,get4 s28452 0) p28452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h86 h94 h96 h103 h106 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u86 (R u78 Z1534 78) 86) 94)
  have u90 := (R u94 (R u86 (R u78 Z1543 78) 86) 94)
  have u126 := (R u94 (R u86 (R u78 Z1546 78) 86) 94)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28452 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,Z7492,(R u1 Z4 1)⟩,⟨Z941,(R Z5247 u103 103),Z941,Z941⟩,⟨Z1954,Z5806,Z1954,Z1954⟩,⟨Z2806,Z6830,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z172 68),(R Z4300 u90 90),(R (R Z7732 u64 64) u116 116),(R u68 Z172 68)⟩,⟨Z1160,(R Z5389 u90 90),Z1160,Z1160⟩,⟨Z2158,Z6078,Z2158,Z2158⟩,⟨(R u57 Z2956 57),Z6965,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4490,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R (R Z5533 u93 93) u103 103),Z1394,Z1394⟩,⟨(R u47 Z2404 47),Z6350,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3339,(R Z7150 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4629,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1726,Z5694,Z1726,Z1726⟩,⟨(R Z2608 u116 116),Z6674,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3637,(R Z7331 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3970,(R Z7562 u116 116),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z5273 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u47 Z1995 47),(R Z5837 u126 126),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2859,Z6884,Z2859,Z2859⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4346,(R Z7810 u116 116),(R (R Z253 u14 14) u22 22)⟩,⟨(R Z1205 u22 22),(R Z5419 u93 93),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2235,Z6145,Z2235,Z2235⟩,⟨(R u121 Z3039 121),Z7010,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z529,(R Z4522 u103 103),Z529,Z529⟩,⟨Z1473,(R Z5561 u93 93),Z1473,Z1473⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6418,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3385,Z7184,Z3385,Z3385⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4668 u126 126),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1789,(R (R Z5723 u103 103) u126 126),Z1789,Z1789⟩,⟨Z2667,Z6723,Z2667,Z2667⟩,⟨Z3725,Z7402,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4230,Z7639,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),Z5302,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2067,(R Z5868 u126 126),Z2067,Z2067⟩,⟨(R Z2911 u116 116),Z6910,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4378 u93 93) u103 103),(R (R Z7848 u64 64) u116 116),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1277 121),(R Z5465 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2278 124),Z6214,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3105,Z7053,Z3105,Z3105⟩⟩,⟨⟨(R u4 Z564 4),(R Z4554 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1568,(R (R Z5653 u103 103) u106 106),Z1568,Z1568⟩,⟨Z2493,Z6498,Z2493,Z2493⟩,⟨Z3501,(R Z7226 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u32 Z777 32),(R Z4702 u126 126),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1834 4),(R (R Z5748 u103 103) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),Z6760,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3780,(R Z7432 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4270 u90 90) u103 103),Z7678,(R u4 Z156 4)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R (R Z5364 u90 90) u103 103),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨(R u57 Z2095 57),Z6002,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),Z6932,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4405 u93 93),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1370,Z5495,Z1370,Z1370⟩,⟨Z2349,(R Z6290 u64 64),Z2349,Z2349⟩,⟨Z3246,Z7091,Z3246,Z3246⟩⟩,⟨⟨Z618,(R Z4585 u106 106),Z618,Z618⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5671 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6610,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3575,Z7266,Z3575,Z3575⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5197 u90 90) u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1907 117),(R Z5778 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),(R Z6792 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3828,Z7464,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7511 u64 64),(R u1 Z12 1)⟩,⟨Z952,Z5251,Z952,Z952⟩,⟨Z1965,Z5813,Z1965,Z1965⟩,⟨(R u53 Z2810 53),Z6848,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4309 u90 90),(R Z7786 u64 64),(R u1 Z176 1)⟩,⟨Z1172,(R Z5396 u90 90),Z1172,Z1172⟩,⟨Z2189,(R Z6098 u64 64),Z2189,Z2189⟩,⟨(R u57 Z3011 57),Z6973,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z436,Z4498,Z436,Z436⟩,⟨(R u32 Z1405 32),(R (R Z5538 u93 93) u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6370,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3353,(R Z7166 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z696 78),(R Z4642 u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1736,Z5704,Z1736,Z1736⟩,⟨Z2622,(R Z6694 u116 116),Z2622,Z2622⟩,⟨Z3645,(R Z7342 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4192 u90 90),(R Z7576 u116 116),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z5283 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2033,Z5842,Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z6889,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u86 Z264 86),Z4356,(R (R Z7817 u64 64) u116 116),(R u86 Z264 86)⟩,⟨Z1215,(R Z5443 u103 103),Z1215,Z1215⟩,⟨Z2239,(R Z6162 u116 116),Z2239,Z2239⟩,⟨(R u124 Z3085 124),Z7023,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z543,(R Z4534 u103 103),Z543,Z543⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5566 u93 93),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u47 Z2456 47),Z6430,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3418,Z7190,Z3418,Z3418⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4672,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R Z1813 u103 103),(R Z5728 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2673,Z6733,Z2673,Z2673⟩,⟨Z3732,(R Z7409 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4238,Z7656,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5325 u90 90) u126 126),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2072,Z5954,Z2072,Z2072⟩,⟨(R u57 Z2918 57),(R Z6915 u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4384 u93 93) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1310 u30 30),Z5475,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u47 Z2299 47),Z6234,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7071,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4560 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1572 15),(R Z5657 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2497,Z6510,Z2497,Z2497⟩,⟨Z3539,Z7234,Z3539,Z3539⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4713 u126 126),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1848 68),(R Z5757 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),Z6767,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3786,Z7440,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4275 u90 90) u106 106),Z7699,(R u68 Z160 68)⟩,⟨Z1130,(R (R Z5368 u90 90) u103 103),Z1130,Z1130⟩,⟨(R u121 Z2126 121),(R Z6022 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),Z6937,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4414 u93 93) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1375,Z5502,Z1375,Z1375⟩,⟨Z2354,Z6302,Z2354,Z2354⟩,⟨(R Z3261 u111 111),Z7112,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4592,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u1 Z1663 1),Z5676,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6628 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,(R Z7282 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u86 Z891 86),(R Z5207 u90 90),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1928,(R (R Z5784 u106 106) u126 126),Z1928,Z1928⟩,⟨(R u53 Z2754 53),Z6800,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3833,Z7470,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R Z7521 u64 64),(R u1 Z16 1)⟩,⟨Z961,(R Z5261 u103 103),Z961,Z961⟩,⟨Z1972,(R Z5821 u126 126),Z1972,Z1972⟩,⟨(R u53 Z2821 53),Z6863,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4322,(R (R Z7796 u64 64) u116 116),(R u65 Z212 65)⟩,⟨Z1178,(R (R Z5401 u90 90) u126 126),Z1178,Z1178⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨(R u57 Z3015 57),Z6986,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4510,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1430 124),(R (R Z5544 u93 93) u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u47 Z2412 47),Z6382,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3372,Z7173,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z706 15),Z4647,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1761,(R (R Z5710 u103 103) u106 106),Z1761,Z1761⟩,⟨Z2639,(R (R Z6712 u64 64) u116 116),Z2639,Z2639⟩,⟨Z3677,(R Z7376 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4206,(R Z7587 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z5288,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2044,(R Z5848 u126 126),Z2044,Z2044⟩,⟨Z2899,(R Z6900 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z281,Z4365,(R (R Z7832 u64 64) u116 116),Z281⟩,⟨(R Z1233 u96 96),Z5448,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2243,Z6170,Z2243,Z2243⟩,⟨(R u124 Z3094 124),(R Z7033 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4540 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1560 32),(R Z5571 u93 93),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 Z2463 47),Z6450,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3430,Z7195,Z3430,Z3430⟩⟩,⟨⟨(R u15 Z722 15),(R Z4685 u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1817 u103 103),(R Z5733 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2691 u60 60),Z6742,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3741,Z7417,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4248 u126 126),Z7662,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u94 (R u86 Z1104 86) 94),(R (R Z5332 u90 90) u93 93),(R u94 (R u86 Z1104 86) 94),(R u94 (R u86 Z1104 86) 94)⟩,⟨(R Z2078 u103 103),Z5974,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2926 57),Z6920,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4389 u93 93),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1314 u30 30),Z5484,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2330,Z6250,Z2330,Z2330⟩,⟨(R (R Z3180 u30 30) u64 64),Z7077,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4566 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),(R Z5662 u103 103),(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨(R Z2501 u111 111),Z6577,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3550,(R Z7246 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),Z4718,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),(R Z5763 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z6780,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3795,Z7454,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4286 u90 90),Z7706,(R u68 Z164 68)⟩,⟨Z1136,(R (R Z5374 u90 90) u106 106),Z1136,Z1136⟩,⟨Z2143,Z6034,Z2143,Z2143⟩,⟨(R u121 Z2944 121),Z6941,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R Z4469 u103 103),Z387,Z387⟩,⟨Z1384,(R (R Z5521 u93 93) u103 103),Z1384,Z1384⟩,⟨Z2362,Z6318,Z2362,Z2362⟩,⟨Z3298,Z7122,Z3298,Z3298⟩⟩,⟨⟨(R u78 Z682 78),Z4605,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1698 65),Z5683,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z6646 u116 116),Z2576,Z2576⟩,⟨Z3614,Z7294,Z3614,Z3614⟩⟩,⟨⟨(R Z914 u90 90),Z5221,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1939,(R Z5794 u126 126),Z1939,Z1939⟩,⟨(R u53 Z2759 53),(R Z6817 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3854,Z7475,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3958,Z7546,(R u65 Z21 65)⟩,⟨Z968,(R (R Z5266 u103 103) u126 126),Z968,Z968⟩,⟨Z1976,(R Z5830 u126 126),Z1976,Z1976⟩,⟨(R u117 Z2836 117),(R Z6873 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z225,(R Z4330 u106 106),Z7803,Z225⟩,⟨Z1182,(R Z5411 u90 90),Z1182,Z1182⟩,⟨Z2223,Z6134,Z2223,Z2223⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7003,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z493,(R (R Z4516 u103 103) u106 106),Z493,Z493⟩,⟨(R Z1469 u30 30),(R Z5554 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z6400 u64 64),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3378,Z7179,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z710 15),Z4656,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1765,(R (R Z5716 u103 103) u106 106),Z1765,Z1765⟩,⟨(R Z2661 u116 116),Z6717,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,(R Z7394 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4220,(R Z7622 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z5293,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2052,Z5859,Z2052,Z2052⟩,⟨(R Z2907 u116 116),Z6905,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z304,(R Z4373 u93 93),(R Z7838 u116 116),Z304⟩,⟨(R u57 Z1248 57),(R Z5457 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u60 60),Z6186,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3101 124),Z7042,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4550 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1564,(R Z5580 u93 93),Z1564,Z1564⟩,⟨Z2472,Z6474,Z2472,Z2472⟩,⟨Z3493,(R Z7200 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨(R u4 Z1827 4),(R Z5738 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),Z6752,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3763,Z7425,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4256 u90 90),Z7673,(R u4 Z147 4)⟩,⟨(R u86 Z1114 86),(R Z5354 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2082,Z5986,Z2082,Z2082⟩,⟨(R u121 Z2930 121),Z6926,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4396 u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1362,Z5489,Z1362,Z1362⟩,⟨(R Z2345 u111 111),Z6270,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7082,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z599,(R Z4574 u106 106),Z599,Z599⟩,⟨(R u32 Z1612 32),(R Z5666 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2505 u111 111),(R Z6598 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3568,Z7260,Z3568,Z3568⟩⟩,⟨⟨Z859,(R Z4730 u126 126),Z859,Z859⟩,⟨(R u53 Z1874 53),(R Z5769 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),Z6785,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3806,(R Z7459 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4293 u90 90),Z7719,(R u68 Z168 68)⟩,⟨Z1153,(R Z5383 u90 90),Z1153,Z1153⟩,⟨Z2151,Z6054,Z2151,Z2151⟩,⟨(R u57 Z2952 57),Z6951,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4479,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R Z5527 u93 93),Z1390,Z1390⟩,⟨(R u78 Z2383 78),Z6334,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3321,Z7140,Z3321,Z3321⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4618,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1712,Z5688,Z1712,Z1712⟩,⟨Z2584,Z6658,Z2584,Z2584⟩,⟨Z3619,Z7301,Z3619,Z3619⟩⟩,⟨⟨Z930,(R Z5228 u93 93),Z930,Z930⟩,⟨Z1948,Z5798,Z1948,Z1948⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6823,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3873,(R Z7482 u64 64),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R Z7499 u116 116),(R u1 Z8 1)⟩,⟨Z945,(R Z5248 u106 106),Z945,Z945⟩,⟨Z1955,Z5807,Z1955,Z1955⟩,⟨(R u53 Z2807 53),Z6831,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4305 u90 90) u126 126),Z7771,(R u68 Z173 68)⟩,⟨Z1161,(R Z5390 u90 90),Z1161,Z1161⟩,⟨Z2159,Z6082,Z2159,Z2159⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6967,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4493,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1395 32),(R (R Z5534 u93 93) u103 103),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6354,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3341,(R Z7151 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z693 78),Z4632,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1729,(R Z5696 u126 126),Z1729,Z1729⟩,⟨(R Z2609 u116 116),(R Z6682 u116 116),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3641,Z7332,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3971,(R Z7563 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R (R Z5275 u106 106) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2000,Z5838,Z2000,Z2000⟩,⟨Z2878,Z6885,Z2878,Z2878⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4350,(R Z7811 u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1209 86),(R (R Z5420 u93 93) u103 103),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2236 u111 111),Z6146,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3040 121),Z7012,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z535,(R Z4524 u103 103),Z535,Z535⟩,⟨Z1553,(R Z5562 u93 93),Z1553,Z1553⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6422,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3413,(R Z7186 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4669,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1790,(R Z5724 u103 103),Z1790,Z1790⟩,⟨Z2669,Z6724,Z2669,Z2669⟩,⟨Z3726,Z7403,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4233,(R Z7641 u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1039 53),Z5309,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2068,(R Z5871 u126 126),Z2068,Z2068⟩,⟨(R u57 Z2914 57),Z6911,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4380 u93 93) u103 103),(R (R Z7851 u64 64) u116 116),(R (R Z333 u79 79) u103 103)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5466 u106 106),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u124 Z2285 124),Z6218,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7056,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4556 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1569 15),(R Z5654 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2494,Z6502,Z2494,Z2494⟩,⟨Z3505,Z7227,Z3505,Z3505⟩⟩,⟨⟨(R u32 Z778 32),(R Z4704 u126 126),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1836 4),(R Z5749 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),Z6764,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3782,(R Z7433 u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4272 u90 90) u103 103),(R Z7681 u64 64),(R u4 Z157 4)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5365 u90 90) u103 103),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u121 Z2121 121),Z6006,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2935 121),Z6933,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4406 u93 93),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1372,(R Z5497 u126 126),Z1372,Z1372⟩,⟨Z2350,(R Z6292 u64 64),Z2350,Z2350⟩,⟨(R Z3258 u111 111),(R Z7093 u116 116),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z619,(R Z4586 u106 106),Z619,Z619⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5673,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6614,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3585,Z7268,Z3585,Z3585⟩⟩,⟨⟨(R Z887 u22 22),(R Z5201 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1914 117),(R Z5779 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2749 117),Z6793,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3829,(R Z7466 u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,Z7514,(R u1 Z13 1)⟩,⟨Z954,Z5257,Z954,Z954⟩,⟨Z1966,(R Z5816 u126 126),Z1966,Z1966⟩,⟨(R u53 Z2817 53),Z6857,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4310 u90 90),Z7787,(R u1 Z180 1)⟩,⟨Z1175,(R Z5397 u90 90),Z1175,Z1175⟩,⟨(R u47 Z2194 47),(R Z6100 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3012 57),Z6976,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z440,(R Z4505 u126 126),Z440,Z440⟩,⟨(R u32 Z1406 32),(R (R (R Z5540 u93 93) u103 103) u126 126),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u47 Z2409 47),Z6374,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3355,(R Z7168 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4644 u126 126),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1744,(R Z5707 u126 126),Z1744,Z1744⟩,⟨Z2623,(R Z6698 u64 64),Z2623,Z2623⟩,⟨Z3649,Z7347,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4196,(R Z7577 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z5284,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2036,Z5843,Z2036,Z2036⟩,⟨Z2893,Z6893,Z2893,Z2893⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4361 u126 126),(R Z7822 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1218,Z5445,Z1218,Z1218⟩,⟨(R Z2240 u111 111),(R Z6163 u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3088 124),(R Z7025 u116 116),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4536 u103 103),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1557 32),(R Z5567 u93 93),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2458 47),(R Z6442 u116 116),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3420,Z7191,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z719 15),Z4674,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1814 u103 103),(R (R Z5730 u103 103) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2678,Z6734,Z2678,Z2678⟩,⟨Z3733,(R Z7410 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4240,(R Z7658 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5326 u90 90),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2073,Z5962,Z2073,Z2073⟩,⟨(R u57 Z2920 57),(R Z6916 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4385 u93 93),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1311 u30 30),Z5477,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2320,Z6238,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7073,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4562 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1597,(R Z5658 u103 103),Z1597,Z1597⟩,⟨Z2498,Z6518,Z2498,Z2498⟩,⟨Z3540,(R Z7237 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z811,(R Z4714 u126 126),Z811,Z811⟩,⟨(R u68 Z1851 68),(R Z5760 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),Z6768,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3787,(R Z7442 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4278 u90 90),Z7701,(R u68 Z161 68)⟩,⟨Z1132,(R (R Z5369 u90 90) u103 103),Z1132,Z1132⟩,⟨(R u121 Z2128 121),(R Z6026 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),Z6938,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4416 u93 93) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1378,(R Z5504 u126 126),Z1378,Z1378⟩,⟨Z2356,Z6306,Z2356,Z2356⟩,⟨(R Z3263 u111 111),Z7113,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z679 78),Z4596,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1689 65),(R Z5678 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6630,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,(R Z7286 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z894,(R Z5208 u93 93),Z894,Z894⟩,⟨Z1929,(R Z5785 u106 106),Z1929,Z1929⟩,⟨(R u53 Z2755 53),(R Z6804 u116 116),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3835,(R Z7472 u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3926,Z7540,(R u1 Z17 1)⟩,⟨Z964,(R Z5262 u103 103),Z964,Z964⟩,⟨Z1973,Z5822,Z1973,Z1973⟩,⟨(R u53 Z2822 53),(R Z6868 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4326 u103 103),Z7797,(R u65 Z214 65)⟩,⟨Z1179,(R Z5402 u90 90),Z1179,Z1179⟩,⟨(R u47 Z2207 47),Z6118,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6988,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4512,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5546 u93 93) u106 106),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u47 Z2413 47),Z6386,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3373,Z7175,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z707 15),Z4648,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1762 u106 106),(R (R Z5712 u103 103) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z6714,Z2658,Z2658⟩,⟨Z3684,Z7384,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4210 u103 103),Z7597,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z5290 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2046,Z5849,Z2046,Z2046⟩,⟨Z2901,Z6901,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z289 15),Z4366,Z7833,(R u15 Z289 15)⟩,⟨Z1235,Z5453,Z1235,Z1235⟩,⟨Z2255,Z6174,Z2255,Z2255⟩,⟨(R u124 Z3097 124),(R (R Z7036 u64 64) u116 116),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4545 u103 103) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5576 u93 93),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2465,Z6462,Z2465,Z2465⟩,⟨Z3488,Z7196,Z3488,Z3488⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4686 u126 126),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1818,(R Z5734 u103 103),Z1818,Z1818⟩,⟨(R Z2692 u60 60),(R Z6746 u116 116),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3756,(R Z7421 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4250,Z7663,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R (R Z5333 u90 90) u93 93),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R Z2079 u103 103),Z5975,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2927 57),Z6923,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4390 u93 93),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1341,(R Z5486 u126 126),Z1341,Z1341⟩,⟨Z2339,Z6258,Z2339,Z2339⟩,⟨(R (R Z3181 u30 30) u64 64),Z7078,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4567 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),(R Z5663 u106 106),(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96)⟩,⟨(R Z2502 u111 111),Z6578,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3563,(R Z7247 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),Z4719,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),(R Z5764 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z6781,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3799,Z7455,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4288 u90 90),Z7708,(R u68 Z165 68)⟩,⟨Z1137,(R (R Z5375 u90 90) u106 106),Z1137,Z1137⟩,⟨Z2145,Z6038,Z2145,Z2145⟩,⟨(R u121 Z2945 121),Z6942,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4470 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R Z5523 u93 93),Z1387,Z1387⟩,⟨Z2365,Z6322,Z2365,Z2365⟩,⟨(R u124 Z3307 124),Z7124,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4613 u126 126),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u65 Z1700 65),(R Z5685 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,(R Z6650 u64 64),Z2579,Z2579⟩,⟨Z3615,Z7295,Z3615,Z3615⟩⟩,⟨⟨Z917,(R (R Z5224 u93 93) u103 103),Z917,Z917⟩,⟨Z1942,Z5795,Z1942,Z1942⟩,⟨(R u53 Z2761 53),Z6818,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3861,(R Z7477 u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3959,Z7553,(R u65 Z22 65)⟩,⟨Z969,(R Z5267 u103 103),Z969,Z969⟩,⟨(R u47 Z1982 47),Z5831,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2843 117),(R Z6876 u116 116),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,Z4334,Z7804,Z228⟩,⟨(R u32 Z1191 32),(R (R Z5413 u90 90) u126 126),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2224,Z6138,Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z7005,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4517 u103 103),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1470 u30 30),(R Z5555 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6402,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3380,Z7180,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z711 15),Z4658,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1782,(R Z5717 u103 103),Z1782,Z1782⟩,⟨(R Z2662 u116 116),Z6718,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3710,(R (R Z7397 u64 64) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4224,(R Z7629 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z5294,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2053,(R Z5862 u126 126),Z2053,Z2053⟩,⟨(R Z2908 u116 116),Z6906,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4374 u93 93),(R Z7839 u64 64),(R Z328 u79 79)⟩,⟨(R u57 Z1253 57),(R Z5458 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2268 u60 60),Z6202,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R Z3102 u116 116) 124),Z7047,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4551 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1565 15),(R (R Z5582 u93 93) u126 126),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2480 u64 64),Z6478,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3495,(R Z7201 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4693,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u4 Z1828 4),(R Z5739 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z6755,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3775,Z7426,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4258 u90 90) u93 93),Z7674,(R u4 Z152 4)⟩,⟨(R u94 (R u86 Z1116 86) 94),(R Z5356 u90 90),(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u121 Z2931 121),Z6928,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4398 u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1363,Z5490,Z1363,Z1363⟩,⟨Z2346,Z6274,Z2346,Z2346⟩,⟨Z3211,Z7087,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4581 u106 106) u126 126),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u32 Z1614 32),(R Z5667 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2506,(R Z6600 u64 64),Z2506,Z2506⟩,⟨Z3569,Z7261,Z3569,Z3569⟩⟩,⟨⟨Z864,(R Z4731 u126 126),Z864,Z864⟩,⟨(R u53 Z1879 53),(R Z5770 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),Z6787,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3823,(R Z7460 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4296 u90 90),(R Z7722 u64 64),(R u68 Z169 68)⟩,⟨Z1154,(R Z5384 u90 90),Z1154,Z1154⟩,⟨Z2154,Z6070,Z2154,Z2154⟩,⟨(R u57 Z2953 57),Z6953,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4480,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R Z5528 u93 93),Z1391,Z1391⟩,⟨(R u78 Z2389 78),(R Z6342 u116 116),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3325,Z7141,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z689 78),Z4620,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1717,Z5689,Z1717,Z1717⟩,⟨Z2585,(R Z6666 u116 116),Z2585,Z2585⟩,⟨Z3620,Z7303,Z3620,Z3620⟩⟩,⟨⟨Z935,(R Z5230 u93 93),Z935,Z935⟩,⟨Z1949,(R Z5800 u126 126),Z1949,Z1949⟩,⟨(R u117 Z2785 117),Z6824,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3874,(R Z7484 u116 116),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,Z7501,(R u1 Z9 1)⟩,⟨Z948,Z5249,Z948,Z948⟩,⟨Z1961,Z5810,Z1961,Z1961⟩,⟨(R u53 Z2808 53),Z6833,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4306 u90 90) u126 126),Z7772,(R u68 Z174 68)⟩,⟨Z1163,(R Z5393 u90 90),Z1163,Z1163⟩,⟨Z2161,Z6086,Z2161,Z2161⟩,⟨Z2999,(R Z6970 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),Z4494,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1399 32),(R (R Z5535 u93 93) u103 103),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u47 Z2406 47),Z6358,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3351,Z7159,Z3351,Z3351⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z4634,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨Z1734,Z5701,Z1734,Z1734⟩,⟨(R Z2610 u116 116),(R Z6686 u64 64),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3642,Z7334,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4189 u90 90),Z7567,(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z5276 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2030,Z5839,Z2030,Z2030⟩,⟨(R Z2880 u64 64),Z6886,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4352,(R Z7813 u116 116),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1211 86),(R Z5423 u93 93),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2237 u111 111),Z6150,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3041 121),(R Z7015 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4526 u103 103),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1554 32),(R (R Z5564 u93 93) u126 126),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2454,Z6425,Z2454,Z2454⟩,⟨Z3415,(R Z7187 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z716 15),Z4670,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1799,(R Z5725 u103 103),Z1799,Z1799⟩,⟨Z2670,Z6725,Z2670,Z2670⟩,⟨Z3729,Z7405,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4234,(R Z7642 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5312 u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2070,Z5923,Z2070,Z2070⟩,⟨(R u57 Z2916 57),Z6912,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,(R (R Z4381 u93 93) u106 106),Z334,Z334⟩,⟨Z1296,(R (R Z5471 u106 106) u126 126),Z1296,Z1296⟩,⟨(R u124 Z2287 124),(R Z6226 u116 116),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7062,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4557 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1570 15),(R Z5655 u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2495,Z6506,Z2495,Z2495⟩,⟨Z3536,Z7229,Z3536,Z3536⟩⟩,⟨⟨(R u78 Z797 78),Z4706,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1837 4),(R (R Z5752 u103 103) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),Z6765,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3783,Z7435,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4273 u90 90) u106 106),(R Z7684 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1125 86),(R (R Z5366 u90 90) u103 103),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2123 121),Z6010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z6934,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4408 u93 93),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1373,Z5498,Z1373,Z1373⟩,⟨Z2351,Z6294,Z2351,Z2351⟩,⟨Z3259,(R Z7094 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z632 78),(R Z4587 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5674,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6622 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3589,(R Z7277 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z888,(R Z5204 u90 90),Z888,Z888⟩,⟨(R u117 Z1917 117),(R (R Z5781 u106 106) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z6794,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3830,(R Z7467 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,Z7518,(R u1 Z14 1)⟩,⟨Z956,(R Z5259 u103 103),Z956,Z956⟩,⟨Z1968,Z5818,Z1968,Z1968⟩,⟨(R u53 Z2818 53),Z6859,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4311 u90 90),(R Z7792 u116 116),(R u1 Z182 1)⟩,⟨Z1176,(R Z5398 u90 90),Z1176,Z1176⟩,⟨(R u47 Z2195 47),Z6106,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u57 Z3013 57),Z6978,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z450,(R Z4506 u126 126),Z450,Z450⟩,⟨(R Z1418 u60 60),(R (R Z5541 u93 93) u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6377,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3357,(R Z7169 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4645,(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨Z1750,(R (R Z5708 u103 103) u106 106),Z1750,Z1750⟩,⟨Z2634,(R Z6700 u64 64),Z2634,Z2634⟩,⟨Z3651,Z7364,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4198 u93 93),Z7579,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z5285,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2038,(R Z5845 u126 126),Z2038,Z2038⟩,⟨Z2894,Z6895,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z269 78),(R Z4362 u126 126),Z7823,(R u78 Z269 78)⟩,⟨(R u86 Z1221 86),Z5446,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2241 u111 111),(R Z6166 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3090 124),(R Z7026 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4537 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1558 32),(R Z5568 u93 93),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 Z2459 47),(R Z6446 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3422,Z7193,Z3422,Z3422⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4677,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1815,(R Z5731 u103 103),Z1815,Z1815⟩,⟨Z2679,Z6736,Z2679,Z2679⟩,⟨Z3737,Z7412,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4245 u126 126),(R Z7659 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5328 u90 90) u93 93),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2076,Z5966,Z2076,Z2076⟩,⟨(R u57 Z2921 57),Z6917,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4386 u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1312,Z5481,Z1312,Z1312⟩,⟨Z2326,Z6242,Z2326,Z2326⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7074,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4564 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z5659 u103 103),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨Z2499,(R Z6526 u116 116),Z2499,Z2499⟩,⟨Z3543,Z7242,Z3543,Z3543⟩⟩,⟨⟨(R u1 Z814 1),(R Z4716 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),(R Z5761 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),Z6773,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3789,(R Z7443 u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4281 u90 90),(R Z7703 u116 116),(R u68 Z162 68)⟩,⟨Z1134,(R (R (R Z5371 u90 90) u103 103) u126 126),Z1134,Z1134⟩,⟨(R Z2131 u106 106),(R Z6028 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2942 121),Z6939,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4418 u93 93),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1379,Z5505,Z1379,Z1379⟩,⟨Z2359,Z6314,Z2359,Z2359⟩,⟨(R u124 Z3295 124),Z7114,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4600,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),Z5679,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6634,Z2560,Z2560⟩,⟨Z3596,(R Z7289 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u86 Z897 86),Z5216,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1935,(R (R Z5788 u106 106) u126 126),Z1935,Z1935⟩,⟨(R u53 Z2756 53),(R Z6805 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3837,(R Z7473 u64 64),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3935 u106 106),(R Z7544 u116 116),(R u1 Z18 1)⟩,⟨Z966,(R Z5263 u103 103),Z966,Z966⟩,⟨Z1974,Z5827,Z1974,Z1974⟩,⟨(R u117 Z2833 117),Z6870,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4328 u103 103),(R Z7801 u116 116),(R u65 Z218 65)⟩,⟨Z1180,(R Z5407 u90 90),Z1180,Z1180⟩,⟨Z2217,Z6122,Z2217,Z2217⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6991 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4513 u103 103) u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1461,(R (R Z5547 u93 93) u106 106),Z1461,Z1461⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z6394 u116 116),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3375,Z7176,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z708 15),Z4650,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1763 u106 106),(R (R Z5713 u103 103) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2659,Z6715,Z2659,Z2659⟩,⟨Z3690,(R Z7387 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,(R Z4212 u103 103),Z7601,Z35⟩,⟨(R u68 Z1002 68),Z5291,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2047,(R Z5852 u126 126),Z2047,Z2047⟩,⟨Z2905,Z6902,Z2905,Z2905⟩⟩,⟨⟨Z297,Z4367,(R Z7835 u116 116),Z297⟩,⟨(R u57 Z1239 57),(R (R Z5454 u103 103) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2264,Z6178,Z2264,Z2264⟩,⟨(R u124 (R Z3099 u116 116) 124),Z7037,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4546 u103 103) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1562 32),(R Z5577 u93 93),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2467,Z6466,Z2467,Z2467⟩,⟨Z3489,Z7197,Z3489,Z3489⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4690,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u4 Z1822 4),(R (R Z5736 u103 103) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z6748,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3758,(R Z7422 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4252,(R Z7666 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5339 u90 90) u93 93),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R Z2080 u103 103),Z5978,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2928 57),Z6924,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4392 u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1349,Z5487,Z1349,Z1349⟩,⟨(R Z2342 u111 111),Z6262,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7080 u116 116),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4569 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5664 u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2503 u111 111),Z6582,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3564,Z7257,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),Z4720,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1865 u116 116),(R (R Z5766 u106 106) u126 126),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2741 117),Z6782,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3801,Z7456,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4290 u90 90),(R Z7711 u64 64),(R u68 Z166 68)⟩,⟨Z1146,(R (R Z5378 u90 90) u106 106),Z1146,Z1146⟩,⟨Z2147,Z6042,Z2147,Z2147⟩,⟨Z2946,(R Z6944 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),(R Z4472 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R Z5524 u93 93),Z1388,Z1388⟩,⟨Z2376,Z6326,Z2376,Z2376⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z7127 u64 64),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4614 u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1703 65),Z5686,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,(R Z6652 u64 64),Z2581,Z2581⟩,⟨Z3616,Z7298,Z3616,Z3616⟩⟩,⟨⟨Z924,(R Z5226 u93 93),Z924,Z924⟩,⟨Z1945,Z5796,Z1945,Z1945⟩,⟨(R u117 Z2780 117),Z6820,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3866,(R Z7478 u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3966 u126 126),(R Z7555 u116 116),(R u65 Z23 65)⟩,⟨Z970,(R Z5269 u106 106),Z970,Z970⟩,⟨Z1984,(R Z5833 u126 126),Z1984,Z1984⟩,⟨(R u117 Z2845 117),(R Z6880 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4338,(R Z7806 u116 116),(R (R Z249 u14 14) u22 22)⟩,⟨(R u32 Z1200 32),(R Z5414 u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2225,Z6139,Z2225,Z2225⟩,⟨(R u121 Z3037 121),(R Z7008 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4518 u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1471 u30 30),(R (R Z5557 u93 93) u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u47 Z2418 47),Z6406,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3382,Z7181,Z3382,Z3382⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4660,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1787,(R Z5718 u103 103),Z1787,Z1787⟩,⟨(R Z2663 u116 116),Z6719,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3713,Z7398,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4226,Z7634,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5296 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2055,(R Z5864 u126 126),Z2055,Z2055⟩,⟨Z2909,Z6908,Z2909,Z2909⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4376 u93 93),(R (R Z7842 u64 64) u116 116),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1254 57),(R Z5460 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u124 Z2274 124),Z6206,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R Z3103 u116 116) 124),Z7048,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4552 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1566,(R Z5583 u93 93),Z1566,Z1566⟩,⟨Z2491,(R Z6486 u116 116),Z2491,Z2491⟩,⟨Z3498,Z7209,Z3498,Z3498⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4696,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u4 Z1831 4),(R Z5742 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),Z6756,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3776,Z7428,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4265 u90 90),(R Z7676 u116 116),(R u4 Z153 4)⟩,⟨(R u94 (R u86 Z1117 86) 94),(R Z5362 u90 90),(R u94 (R u86 Z1117 86) 94),(R u94 (R u86 Z1117 86) 94)⟩,⟨(R u57 Z2086 57),Z5998,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2932 121),(R Z6930 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4402 u93 93),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1364,(R Z5492 u126 126),Z1364,Z1364⟩,⟨(R Z2347 u111 111),Z6278,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3233 u64 64),Z7088,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z4582 u106 106) u126 126),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u32 Z1623 32),(R Z5668 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6602,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3570,(R Z7263 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z873,(R Z4732 u126 126),Z873,Z873⟩,⟨(R u117 Z1903 117),(R (R Z5772 u106 106) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z6789,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3826,Z7461,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4297 u90 90),(R Z7728 u116 116),(R u68 Z170 68)⟩,⟨Z1155,(R Z5386 u90 90),Z1155,Z1155⟩,⟨Z2156,Z6074,Z2156,Z2156⟩,⟨(R u57 Z2954 57),(R Z6958 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4486,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R Z5531 u93 93),Z1392,Z1392⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6346 u64 64),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3331,Z7146,Z3331,Z3331⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4622,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1720,(R Z5691 u126 126),Z1720,Z1720⟩,⟨Z2606,(R Z6670 u64 64),Z2606,Z2606⟩,⟨Z3633,(R Z7305 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z938,(R (R Z5233 u93 93) u126 126),Z938,Z938⟩,⟨Z1950,Z5801,Z1950,Z1950⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6825,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3875,(R Z7485 u64 64),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R Z7510 u116 116),(R u1 Z11 1)⟩,⟨Z950,Z5250,Z950,Z950⟩,⟨Z1963,(R Z5812 u126 126),Z1963,Z1963⟩,⟨(R u53 Z2809 53),(R Z6837 u116 116),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z175,(R (R Z4308 u90 90) u126 126),(R Z7775 u64 64),Z175⟩,⟨Z1164,(R (R Z5395 u90 90) u126 126),Z1164,Z1164⟩,⟨Z2162,(R Z6094 u116 116),Z2162,Z2162⟩,⟨(R u57 Z3010 57),Z6971,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4497,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1400 32),(R (R Z5537 u93 93) u103 103),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u47 Z2407 47),Z6366,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3352,(R Z7162 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4641 u126 126),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1735,(R Z5703 u126 126),Z1735,Z1735⟩,⟨Z2611,(R Z6693 u116 116),Z2611,Z2611⟩,⟨Z3644,Z7339,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4190 u90 90),Z7574,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z5281,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2032,(R Z5841 u126 126),Z2032,Z2032⟩,⟨(R Z2881 u64 64),Z6887,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4354,(R Z7814 u64 64),(R u78 Z263 78)⟩,⟨(R u86 Z1212 86),(R Z5430 u93 93),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2238 u111 111),Z6154,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3084 124),(R Z7021 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4528 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1555 32),(R Z5565 u93 93),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 Z2455 47),Z6426,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3417,Z7189,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z717 15),Z4671,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1805,(R Z5727 u103 103),Z1805,Z1805⟩,⟨Z2672,(R Z6729 u116 116),Z2672,Z2672⟩,⟨Z3730,Z7407,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4236,Z7654,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5316 u90 90) u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2071,Z5935,Z2071,Z2071⟩,⟨(R u57 Z2917 57),Z6913,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4382 u93 93) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,(R Z5472 u106 106),Z1302,Z1302⟩,⟨(R Z2290 u106 106),(R Z6230 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7070,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4559 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1571,(R Z5656 u103 103),Z1571,Z1571⟩,⟨Z2496,Z6509,Z2496,Z2496⟩,⟨Z3538,Z7232,Z3538,Z3538⟩⟩,⟨⟨(R u78 Z799 78),Z4708,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1838 4),(R Z5753 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z6766,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3784,Z7438,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4274 u90 90) u106 106),(R (R Z7687 u64 64) u116 116),(R u68 Z159 68)⟩,⟨Z1129,(R (R Z5367 u90 90) u103 103),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6014,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z6935,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4413 u93 93) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1374,(R Z5501 u126 126),Z1374,Z1374⟩,⟨Z2353,Z6298,Z2353,Z2353⟩,⟨(R Z3260 u111 111),Z7110,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4588 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5675,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,Z7279,Z3591,Z3591⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z5206 u90 90) u126 126),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1924,(R Z5782 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z6798,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3832,Z7468,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R Z7520 u116 116),(R u1 Z15 1)⟩,⟨Z958,(R Z5260 u103 103),Z958,Z958⟩,⟨Z1971,Z5819,Z1971,Z1971⟩,⟨(R u53 Z2819 53),(R Z6862 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4312 u90 90),(R Z7793 u64 64),(R u65 Z202 65)⟩,⟨Z1177,(R Z5399 u90 90),Z1177,Z1177⟩,⟨(R u47 Z2196 47),Z6110,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3014 57),(R Z6981 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z456,Z4509,Z456,Z456⟩,⟨(R u124 Z1429 124),(R (R Z5543 u93 93) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6378,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3359,(R (R Z7172 u64 64) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z700 78),Z4646,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1760 u106 106),(R (R Z5709 u103 103) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,(R (R Z6710 u64 64) u116 116),Z2635,Z2635⟩,⟨Z3675,(R Z7369 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4200 u93 93),(R Z7586 u116 116),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z5286,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2042,Z5846,Z2042,Z2042⟩,⟨Z2895,(R Z6899 u116 116),Z2895,Z2895⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4364 u126 126),(R Z7829 u64 64),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1224 86),Z5447,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2242,(R Z6168 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3091 124),(R Z7030 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z546,(R Z4538 u103 103),Z546,Z546⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5570 u93 93) u126 126),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u47 Z2461 47),(R Z6448 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3424,Z7194,Z3424,Z3424⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4678,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R Z1816 u103 103),(R Z5732 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2690 u60 60),Z6740,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3738,Z7416,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4246 u126 126),Z7661,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5329 u90 90) u93 93) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2077 u103 103),Z5970,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2922 57),Z6918,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4388 u93 93),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1313 u30 30),Z5483,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2328,Z6246,Z2328,Z2328⟩,⟨(R Z3179 u64 64),Z7076,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4565 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5661 u103 103) u126 126),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2500,Z6570,Z2500,Z2500⟩,⟨Z3547,Z7244,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),Z4717,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),(R Z5762 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),Z6779,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3794,Z7453,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4282 u90 90),(R Z7704 u64 64),(R u68 Z163 68)⟩,⟨Z1135,(R (R Z5372 u90 90) u103 103),Z1135,Z1135⟩,⟨Z2141,Z6030,Z2141,Z2141⟩,⟨(R u121 Z2943 121),Z6940,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z384,(R Z4420 u93 93),Z384,Z384⟩,⟨Z1381,(R Z5508 u126 126),Z1381,Z1381⟩,⟨Z2360,Z6316,Z2360,Z2360⟩,⟨(R u124 Z3296 124),(R Z7117 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4604,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u65 Z1694 65),Z5680,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2573,Z6638,Z2573,Z2573⟩,⟨Z3613,(R (R Z7292 u64 64) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u86 Z903 86),Z5218,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1937,Z5792,Z1937,Z1937⟩,⟨(R u53 Z2758 53),Z6809,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3841,Z7474,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3938,(R Z7545 u64 64),(R u65 Z20 65)⟩,⟨Z967,(R Z5264 u103 103),Z967,Z967⟩,⟨Z1975,Z5828,Z1975,Z1975⟩,⟨(R u117 Z2834 117),(R Z6872 u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4329 u106 106),(R Z7802 u64 64),(R u65 Z219 65)⟩,⟨Z1181,(R (R Z5410 u90 90) u126 126),Z1181,Z1181⟩,⟨Z2219,Z6126,Z2219,Z2219⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7001,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4514 u103 103) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1468 u30 30),(R (R Z5550 u93 93) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u47 Z2415 47),(R Z6398 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3376,Z7177,Z3376,Z3376⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4652,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R Z1764 u106 106),(R (R (R Z5715 u103 103) u106 106) u126 126),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2660 u116 116),Z6716,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,(R Z7393 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4214 u106 106),(R Z7604 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z5292,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,⟨(R Z2906 u116 116),Z6904,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u15 Z301 15),Z4368,(R Z7836 u64 64),(R u15 Z301 15)⟩,⟨(R u57 Z1242 57),(R Z5456 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u60 60),Z6182,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R Z3100 u116 116) 124),Z7038,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4548 u103 103) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5579 u93 93) u126 126),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2469,Z6470,Z2469,Z2469⟩,⟨Z3491,Z7198,Z3491,Z3491⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4691,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u4 Z1825 4),(R Z5737 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z6749,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3762,Z7423,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4254 u90 90),(R Z7672 u64 64),(R u4 Z145 4)⟩,⟨(R u94 (R u86 Z1113 86) 94),(R (R Z5352 u90 90) u103 103),(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,⟨(R Z2081 u103 103),Z5982,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2929 57),Z6925,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4394 u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨(R Z2344 u111 111),Z6266,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3183 u30 30),(R Z7081 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z595,(R Z4573 u106 106),Z595,Z595⟩,⟨(R u32 Z1611 32),(R Z5665 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2504 u111 111),(R Z6594 u116 116),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3566,Z7259,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),(R Z4729 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5767 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z6784,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3803,Z7457,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4291 u90 90),Z7718,(R u68 Z167 68)⟩,⟨Z1151,(R (R Z5381 u90 90) u106 106),Z1151,Z1151⟩,⟨Z2149,Z6050,Z2149,Z2149⟩,⟨(R u57 Z2951 57),(R Z6945 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4477,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R Z5525 u93 93),Z1389,Z1389⟩,⟨(R u78 Z2378 78),Z6330,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3317,Z7137,Z3317,Z3317⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4616 u126 126),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1706,Z5687,Z1706,Z1706⟩,⟨Z2582,Z6654,Z2582,Z2582⟩,⟨Z3617,Z7300,Z3617,Z3617⟩⟩,⟨⟨Z926,(R Z5227 u93 93),Z926,Z926⟩,⟨Z1946,Z5797,Z1946,Z1946⟩,⟨(R u117 Z2782 117),Z6821,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3868,Z7479,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3967 u126 126),(R Z7559 u116 116),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z5270 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u47 Z1986 47),Z5834,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2847 117),(R (R Z6883 u64 64) u116 116),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4342,(R Z7807 u64 64),(R Z250 u14 14)⟩,⟨(R u32 Z1202 32),(R (R Z5417 u90 90) u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2230,Z6142,Z2230,Z2230⟩,⟨(R u121 Z3038 121),Z7009,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z517,(R Z4520 u103 103),Z517,Z517⟩,⟨(R Z1472 u30 30),(R Z5559 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6414,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3384,Z7182,Z3384,Z3384⟩⟩,⟨⟨(R u15 Z713 15),(R Z4666 u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1788,(R Z5721 u103 103),Z1788,Z1788⟩,⟨Z2665,Z6722,Z2665,Z2665⟩,⟨Z3715,Z7399,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4228,Z7637,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5297,Z1023,Z1023⟩,⟨Z2056,Z5865,Z2056,Z2056⟩,⟨(R Z2910 u116 116),Z6909,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4377 u93 93) u103 103),(R Z7845 u64 64),(R Z330 u103 103)⟩,⟨(R u121 Z1276 121),(R (R Z5462 u103 103) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2276 124),Z6210,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R Z7052 u64 64),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4553 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1567 15),(R (R Z5586 u93 93) u126 126),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2492,(R Z6490 u64 64),Z2492,Z2492⟩,⟨Z3500,Z7220,Z3500,Z3500⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4701 u126 126),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u4 Z1833 4),(R (R Z5745 u103 103) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),Z6758,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3778,Z7430,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4266 u90 90),(R Z7677 u64 64),(R u4 Z154 4)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R (R (R Z5363 u90 90) u103 103) u106 106),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R u57 Z2089 57),Z5999,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),(R Z6931 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4404 u93 93),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1368,Z5493,Z1368,Z1368⟩,⟨Z2348,(R Z6286 u116 116),Z2348,Z2348⟩,⟨Z3244,Z7089,Z3244,Z3244⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4584 u106 106) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R (R Z5670 u106 106) u126 126),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6606,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3574,(R Z7264 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z879,(R Z5193 u90 90),Z879,Z879⟩,⟨(R u117 Z1905 117),(R Z5773 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),(R Z6791 u116 116),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3827,Z7462,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4298 u90 90),(R Z7729 u64 64),(R u68 Z171 68)⟩,⟨Z1157,(R (R Z5388 u90 90) u126 126),Z1157,Z1157⟩,⟨Z2157,Z6077,Z2157,Z2157⟩,⟨(R u57 Z2955 57),Z6964,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4488,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R (R Z5532 u93 93) u103 103) u106 106),Z1393,Z1393⟩,⟨(R u47 Z2403 47),(R Z6348 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3337,Z7148,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z691 78),Z4624,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1723,Z5692,Z1723,Z1723⟩,⟨(R Z2607 u116 116),Z6673,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3635,(R Z7306 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z940,(R Z5234 u93 93),Z940,Z940⟩,⟨Z1952,Z5802,Z1952,Z1952⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6828 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3876,(R (R Z7488 u64 64) u116 116),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28452 ok28452)
