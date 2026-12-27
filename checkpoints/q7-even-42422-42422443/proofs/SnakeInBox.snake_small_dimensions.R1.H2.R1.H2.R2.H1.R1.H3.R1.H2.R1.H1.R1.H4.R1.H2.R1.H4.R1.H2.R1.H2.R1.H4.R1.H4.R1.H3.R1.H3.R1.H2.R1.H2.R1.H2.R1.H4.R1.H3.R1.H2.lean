import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s41700 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16443580633) (lf 990888685111476246) (lf 90117)) (node (lf 10773132748219717271556) (lf 819754097153851444) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 140200551833775) (lf 9372026952319524274228) (lf 140200551833775) (lf 140200551833775)) (node (lf 8523604055) (lf 140752723378208) (lf 8523604055) (lf 8523604055))) (node (node (lf 1384601) (lf 3383707) (lf 8191147090228696973344) (lf 1384601)) (node (lf 1532075) (lf 1144016568389681159) (lf 1532075) (lf 1532075)) (node (lf 7047028805) (lf 8412697184591615311930) (lf 7047028805) (lf 7047028805)) (node (lf 65427989127239) (lf 138003609010270) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 12013723795) (lf 3244349) (lf 1153022671488221232) (lf 12013723795)) (node (lf 132503030849705) (lf 1144031962022789206) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040845455) (lf 9298140915524447191126) (lf 16040845455) (lf 16040845455)) (node (lf 1859787) (lf 990888684440387596) (lf 1859787) (lf 1859787))) (node (node (lf 14698373275) (lf 3457387) (lf 1153049060572987452) (lf 14698373275)) (node (lf 135802505339063) (lf 9371783754641110941742) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 1022399588717477908) (lf 119311441748119) (lf 119311441748119)) (node (lf 958547) (lf 1153043559927758862) (lf 958547) (lf 958547)))) (node (node (node (lf 1204359) (lf 1007707) (lf 8191237156723686408214) (lf 1204359)) (node (lf 56628003282983) (lf 1035926879402246196) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441184869865881632) (lf 963870381587464246) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 17248805073) (lf 1022418281623388198) (lf 17248805073) (lf 17248805073))) (node (node (lf 1155085) (lf 3195157) (lf 140750240350240) (lf 1155085)) (node (lf 12685025421) (lf 1035940073407561804) (lf 12685025421) (lf 12685025421)) (node (lf 6107537483) (lf 1026932871938080844) (lf 6107537483) (lf 6107537483)) (node (lf 1908841) (lf 1044959921408114758) (lf 1908841) (lf 1908841))) (node (node (lf 5838675991) (lf 3342663) (lf 7969930285327948841008) (lf 5838675991)) (node (lf 12282388627) (lf 1144034161046044762) (lf 12282388627) (lf 12282388627)) (node (lf 16174948557) (lf 9298194960918998990938) (lf 16174948557) (lf 16174948557)) (node (lf 1974509) (lf 1153035863212032012) (lf 1974509) (lf 1974509))) (node (node (lf 14832378005) (lf 3252619) (lf 1044957172092174430) (lf 14832378005)) (node (lf 3825655849) (lf 9298140893534214635566) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 1022401787874983958) (lf 1777753) (lf 1777753)) (node (lf 2023635) (lf 7674638249566820237332) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1220741) (lf 9445872513899808129212) (lf 6493974574551758274586) (lf 1220741)) (node (lf 8486322024707362447494) (lf 1026920779524898870) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 55531042086981) (lf 9298140897932261146678) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153043565163184288) (lf 124809335144496) (lf 1153043565163184288) (lf 1153043565163184288))) (node (node (lf 1187857) (lf 3260709) (lf 6789194542823244169252) (lf 1187857)) (node (lf 61026184060967) (lf 119855693643860) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 8486529206778466173004) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 127558584336488) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5972893719) (lf 3424599) (lf 936853188446388280) (lf 5972893719)) (node (lf 93091568007182266614972436) (lf 1135033558256893959) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839151171) (lf 1022398488668962828) (lf 5839151171) (lf 5839151171)) (node (lf 1974511) (lf 5903651735997144842254) (lf 1974511) (lf 1974511))) (node (node (lf 6375612443) (lf 3506559) (lf 8560262142076933308496) (lf 6375612443)) (node (lf 11585104750433446281258) (lf 8043618184630142189620) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 52232909905947) (lf 1022405086678351898) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072821) (lf 990899680093700116) (lf 2072821) (lf 2072821)))) (node (node (node (lf 335897) (lf 141304359002353) (lf 120959031001114) (lf 335897)) (node (lf 15637749927) (lf 102260219002885) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 8486421110491804434490) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930162274341) (lf 124807321976892) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11879456909) (lf 3506485) (lf 855785095410679846) (lf 11879456909)) (node (lf 131404458746023) (lf 139646433132549) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 1080983764853276756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007727) (lf 5903633720499123699724) (lf 1007727) (lf 1007727))) (node (node (lf 14563942553) (lf 3391845) (lf 990899682778054716) (lf 14563942553)) (node (lf 9002857884217955877012) (lf 1144052852273938439) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 140754333827084) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312604388730732592) (lf 1153018271159943182) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1335331) (lf 918829990421299246) (lf 1335331) (lf 1335331)) (node (lf 8389107771) (lf 1144013269855010868) (lf 8389107771) (lf 8389107771)) (node (lf 9224362949183415074970) (lf 140754333941786) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023607) (lf 8559982887014198624278) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 548871) (lf 17248886969) (lf 8191183113528157863958) (lf 548871)) (node (lf 10773348927599102173188) (lf 918833288956182580) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 139650796044462) (lf 8043618185729653817398) (lf 139650796044462) (lf 139650796044462)) (node (lf 1827031) (lf 1022418281489170468) (lf 1827031) (lf 1827031))) (node (node (lf 1138699) (lf 3260681) (lf 8191183119025716002848) (lf 1138699)) (node (lf 11745452171) (lf 112155823800327) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 9371927876426256826426) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 1022425980218163268) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7748434236364146507923) (lf 3440961) (lf 8560136023695180660784) (lf 7748434236364146507923)) (node (lf 1080961229026295952) (lf 1026940570868416602) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1071978771065159822) (lf 9298185951520720978006) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1663147) (lf 7231970430594467725324) (lf 1663147) (lf 1663147))) (node (node (lf 10805797013) (lf 3408241) (lf 999906882167226436) (lf 10805797013)) (node (lf 105015642742935) (lf 8855355985369596788782) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 1022418280415428628) (lf 135804250415255) (lf 135804250415255)) (node (lf 974899) (lf 6936651393026784149524) (lf 974899) (lf 974899)))) (node (node (node (lf 1335435) (lf 2056411) (lf 1153030366324899862) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 1135006070465789959) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13356277955) (lf 1080963973643927606) (lf 13356277955) (lf 13356277955)) (node (lf 17248788697) (lf 1022424878693253158) (lf 17248788697) (lf 17248788697))) (node (node (lf 1207006482650996740) (lf 3326229) (lf 990906277968871456) (lf 1207006482650996740)) (node (lf 15906349221) (lf 1080976068271767559) (lf 15906349221) (lf 15906349221)) (node (lf 13758980291) (lf 1144026463994544204) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243913) (lf 124809335406672) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 100615582834835) (lf 3490125) (lf 1153040263674527792) (lf 100615582834835)) (node (lf 1482805) (lf 1035953267547095140) (lf 1482805) (lf 1482805)) (node (lf 1712273) (lf 9372081016405773746266) (lf 1712273) (lf 1712273)) (node (lf 16980484301) (lf 140752253452300) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684796045) (lf 3375485) (lf 7969930296323065118788) (lf 12684796045)) (node (lf 11511025036863824265240) (lf 9298194936729743179822) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691760790363645214744) (lf 1022413882503069718) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056371) (lf 990893083023835156) (lf 2056371) (lf 2056371)))) (node (node (node (lf 188423) (lf 1720444884832141422) (lf 990879889286758426) (lf 188423)) (node (lf 3288670247) (lf 1080963975053443126) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115943860034904068) (lf 9298185933928534933558) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827491) (lf 140754334122032) (lf 827491) (lf 827491))) (node (node (lf 5435957263) (lf 3309863) (lf 7231952429390097743908) (lf 5435957263)) (node (lf 11142328842871013425166) (lf 125351037140999) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12249124497688531386380) (lf 9371981929517390020684) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789388489) (lf 140754334498910) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3825475609) (lf 3277145) (lf 140750240546872) (lf 3825475609)) (node (lf 101716973740181) (lf 1144040757645852679) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134467) (lf 1022407284762116108) (lf 14430134467) (lf 14430134467)) (node (lf 16040911023) (lf 990876589946519566) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127759) (lf 102263641554949) (lf 999920078051590232) (lf 1812127759)) (node (lf 11585104749883086422042) (lf 9371783757939645825076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696388194831515674) (lf 1022413882771505178) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980549813) (lf 140752253517844) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1106053) (lf 17249067249) (lf 1153035864151556122) (lf 1106053)) (node (lf 12416589993) (lf 981886979388424197) (lf 12416589993) (lf 12416589993)) (node (lf 14430036163) (lf 963872580610719802) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076771388835266596) (lf 124809335242812) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14027202705) (lf 3473719) (lf 1153024869840420902) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 981902372551442437) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027415751) (lf 1080989262411497556) (lf 14027415751) (lf 14027415751)) (node (lf 811051) (lf 8191048000041778364428) (lf 811051) (lf 811051))) (node (node (lf 3959644179) (lf 3539301) (lf 8191246184813662093372) (lf 3959644179)) (node (lf 30239992635415) (lf 9371756733043346669614) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775721043) (lf 1022407284896333838) (lf 52232775721043) (lf 52232775721043)) (node (lf 141303419314385) (lf 990895281644470286) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422871587) (lf 963865986829303854) (lf 3422871587) (lf 3422871587)) (node (lf 12685107381) (lf 8412697181293080428596) (lf 12685107381) (lf 12685107381)) (node (lf 1810651) (lf 1022418281220735008) (lf 1810651) (lf 1810651)) (node (lf 16577781975) (lf 6789122477532624715798) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 286739) (lf 1153056760913526968) (lf 990895282181341206) (lf 286739)) (node (lf 15369281699) (lf 98961684070407) (lf 15369281699) (lf 15369281699)) (node (lf 4094107681) (lf 918834385179476022) (lf 4094107681) (lf 4094107681)) (node (lf 17114587355) (lf 1022424878559035428) (lf 17114587355) (lf 17114587355))) (node (node (lf 9597722763) (lf 3195149) (lf 990895282852429856) (lf 9597722763)) (node (lf 12685025451) (lf 963882476215304199) (lf 12685025451) (lf 12685025451)) (node (lf 14027399365) (lf 8855473085556978401338) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 1022439174357893188) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182836929063844724740) (lf 3359043) (lf 999903582692818992) (lf 10182836929063844724740)) (node (lf 3557187603) (lf 1035947770123173978) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418185) (lf 9298239994716249522262) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389533805) (lf 1153024868095590412) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094669) (lf 3506545) (lf 120960239255632) (lf 10403094669)) (node (lf 7010591510958326464662) (lf 1080959575597416494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 1022425976996937748) (lf 135804653068439) (lf 135804653068439)) (node (lf 111830139851395718072385586) (lf 7231844334202947633172) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597603) (lf 14020088513050675347516) (lf 990910675344359446) (lf 1597603)) (node (lf 127005875314855) (lf 1144013269854748679) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161600707) (lf 8412679167994082541622) (lf 14161600707) (lf 14161600707)) (node (lf 17248788641) (lf 1044959919260631078) (lf 17248788641) (lf 17248788641))) (node (node (lf 1187981) (lf 3408153) (lf 1153040262600785952) (lf 1187981)) (node (lf 1062952877965000868) (lf 1144026463994478597) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1794251) (lf 8855401037858544992332) (lf 1794251) (lf 1794251)) (node (lf 108807456308923179341512744) (lf 140754334384208) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 963853893275631750) (lf 3244369) (lf 1153043562209460272) (lf 963853893275631750)) (node (lf 33538661834773) (lf 1135032459349426276) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432081) (lf 9372026978707803340900) (lf 14027432081) (lf 14027432081)) (node (lf 7584211047) (lf 5903633721598635327502) (lf 7584211047) (lf 7584211047))) (node (node (lf 846764701211852940) (lf 3473789) (lf 1044956072983199812) (lf 846764701211852940)) (node (lf 12416639145) (lf 7527091336166825705524) (lf 12416639145) (lf 12416639145)) (node (lf 1549287205720621080) (lf 1022425977131155478) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 9224480056518695862450) (lf 990895282047123476) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1237127) (lf 141304358887615) (lf 8191147086930162090010) (lf 1237127)) (node (lf 3825541157) (lf 1135007170581987382) (lf 3825541157) (lf 3825541157)) (node (lf 918844288368394372) (lf 9371981917422762115126) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876195) (lf 1022425979412856888) (lf 1876195) (lf 1876195))) (node (node (lf 3288604689) (lf 3408175) (lf 140750240383012) (lf 3288604689)) (node (lf 97318524477583) (lf 126452897726548) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 981902372551442516) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145161) (lf 7674485122781442850828) (lf 16175145161) (lf 16175145161))) (node (node (lf 10268893333) (lf 3391835) (lf 999920075904106552) (lf 10268893333)) (node (lf 101716973625493) (lf 1135039055815114759) (lf 101716973625493) (lf 101716973625493)) (node (lf 981902380672499858) (lf 1022424876948422668) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 855771899660337166) (lf 1974385) (lf 1974385))) (node (node (lf 1288081172622163990) (lf 138547525812229) (lf 1044957174105440350) (lf 1288081172622163990)) (node (lf 105015911211163) (lf 8855355988668131672116) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439179) (lf 1022424877887946778) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523800663) (lf 6125012669280108625942) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1646727) (lf 2105585) (lf 8560289133987883630618) (lf 1646727)) (node (lf 3154468899) (lf 1026922978682372154) (lf 3154468899) (lf 3154468899)) (node (lf 8486466154191170060422) (lf 1080966172667183162) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 140752723607612) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812111379) (lf 3309881) (lf 1153029267886997542) (lf 1812111379)) (node (lf 1450033) (lf 1026938371845161046) (lf 1450033) (lf 1450033)) (node (lf 16040730823) (lf 1135033558256894036) (lf 16040730823) (lf 16040730823)) (node (lf 1941731) (lf 990879888347234316) (lf 1941731) (lf 1941731))) (node (node (lf 6107389979) (lf 3211625) (lf 1153035866433257532) (lf 6107389979)) (node (lf 11437512781245968695318) (lf 9297978763947629002798) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 48934106488855) (lf 1022424877082640398) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107210014928) (lf 999903580411117582) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11476967587) (lf 1026916381612605486) (lf 11476967587) (lf 11476967587)) (node (lf 16980091067) (lf 9371927873127721943092) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 138001461280800) (lf 16980353229) (lf 16980353229)) (node (lf 17249001689) (lf 7969714098252183502870) (lf 17249001689) (lf 17249001689))))) (node (node (node (node (lf 1204357) (lf 1153055660596461752) (lf 120959030968342) (lf 1204357)) (node (lf 15369412773) (lf 981883683873701940) (lf 15369412773) (lf 15369412773)) (node (lf 175925887434800) (lf 8486421108292781178934) (lf 175925887434800) (lf 175925887434800)) (node (lf 14967087265) (lf 1044959919126413348) (lf 14967087265) (lf 14967087265))) (node (node (lf 13624270987) (lf 3326221) (lf 882809991307231264) (lf 13624270987)) (node (lf 12684976269) (lf 981896878013235276) (lf 12684976269) (lf 12684976269)) (node (lf 15638077641) (lf 9372026955618059157562) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 1022431477910601798) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12147925139) (lf 3342661) (lf 8191237171017337569328) (lf 12147925139)) (node (lf 12148170915) (lf 1135026961791287386) (lf 12148170915) (lf 12148170915)) (node (lf 1513271052884082704) (lf 8855464095949909688410) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 8389501005) (lf 1044939576550686732) (lf 8389501005) (lf 8389501005))) (node (node (lf 14832328845) (lf 3424627) (lf 140751985426520) (lf 14832328845)) (node (lf 9076653869361651826838) (lf 8855401021365870575662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 1022439171136667668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007251) (lf 1153009475469443092) (lf 2007251) (lf 2007251)))) (node (node (node (lf 172037) (lf 1711436585663037500) (lf 140752253534230) (lf 172037)) (node (lf 127005875364007) (lf 100061195714565) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412128323) (lf 9371909859828724056118) (lf 46734412128323) (lf 46734412128323)) (node (lf 17248690337) (lf 1022420481317765168) (lf 17248690337) (lf 17248690337))) (node (node (lf 9961448974183116652550) (lf 3457315) (lf 8560289137286418513952) (lf 9961448974183116652550)) (node (lf 1062952877964951692) (lf 117653516222469) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1679437) (lf 8486484170782192386124) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 140752723837016) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1253401) (lf 3473749) (lf 8191201146618365050936) (lf 1253401)) (node (lf 31339638464533) (lf 1080990361923141637) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 9372081023002843512934) (lf 5839167571) (lf 5839167571)) (node (lf 7449927727) (lf 7674521152677973508110) (lf 7449927727) (lf 7449927727))) (node (node (lf 990895282450497676) (lf 3383707) (lf 999920076843630662) (lf 990895282450497676)) (node (lf 833265998702641304) (lf 9371765743541136310324) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384921) (lf 1022439171270885398) (lf 14564384921) (lf 14564384921)) (node (lf 8389566517) (lf 999903580813770772) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 598023) (lf 9445881521099734106302) (lf 990895282449776666) (lf 598023)) (node (lf 7046897705) (lf 1144014369366392839) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878649892996) (lf 918836584202731578) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876069) (lf 1044959920468590648) (lf 1876069) (lf 1876069))) (node (node (lf 10805715087) (lf 3309873) (lf 6789194543922755797030) (lf 10805715087)) (node (lf 131403519221903) (lf 138546787287045) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 1135024762163740756) (lf 130306960629957) (lf 130306960629957)) (node (lf 893027) (lf 7231790286609372577804) (lf 893027) (lf 893027))) (node (node (lf 10805780629) (lf 3539291) (lf 120959031279676) (lf 10805780629)) (node (lf 6936804533563976614036) (lf 1144046255204073479) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 124809334849548) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577312605488510992432) (lf 1153009475066789902) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 270361) (lf 810743599498428462) (lf 270361) (lf 270361)) (node (lf 9224218816401005428890) (lf 981883680853753908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 120410684874907) (lf 138003474497562) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986667575) (lf 7231817313704694988822) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1646725) (lf 3260675) (lf 7969741125347505913888) (lf 1646725)) (node (lf 3959775243) (lf 1135009369605242938) (lf 3959775243) (lf 3959775243)) (node (lf 5973286983) (lf 8486466146488078221370) (lf 5973286983) (lf 5973286983)) (node (lf 9003056068993060733092) (lf 124809066823768) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403094675) (lf 3440955) (lf 7674674293757002055728) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 1080981567239487574) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 13624729743) (lf 1144052852273938516) (lf 13624729743) (lf 13624729743)) (node (lf 1958115) (lf 855780695619272716) (lf 1958115) (lf 1958115))) (node (node (lf 12550627475) (lf 3342697) (lf 999920076172542012) (lf 12550627475)) (node (lf 101717107957927) (lf 7896044228741662457902) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 138003474399246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818464106941382832) (lf 1153035863346249742) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8338730055520019054755) (lf 1135002771930857477) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 2072765) (lf 8855473082258443518004) (lf 2072765) (lf 2072765)) (node (lf 1826911) (lf 1022431475360464928) (lf 1826911) (lf 1826911)) (node (lf 16577667257) (lf 1153009475603660822) (lf 16577667257) (lf 16577667257)))))) (node (node (node (node (node (lf 90119) (lf 16443580601) (lf 8191147084731138834454) (lf 90119)) (node (lf 10773348921001831055364) (lf 837768490630152197) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105015844192430) (lf 9372080995515052818484) (lf 105015844192430) (lf 105015844192430)) (node (lf 14967070935) (lf 140754333990944) (lf 14967070935) (lf 14967070935))) (node (node (lf 1646745) (lf 3178761) (lf 1153018272367902752) (lf 1646745)) (node (lf 1400971) (lf 1144016568994218042) (lf 1400971) (lf 1400971)) (node (lf 5973352521) (lf 8486484160886587736122) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 127558584090728) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 3350935) (lf 7674692308155511570480) (lf 14161207443)) (node (lf 132503030849681) (lf 1144031961552699399) (lf 132503030849681) (lf 132503030849681)) (node (lf 1071978771065159878) (lf 9371927891819419615318) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1859755) (lf 1153018271025725452) (lf 1859755) (lf 1859755))) (node (node (lf 120409073868947) (lf 3506539) (lf 936856487383924804) (lf 120409073868947)) (node (lf 101717107859607) (lf 918829987132964910) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 1022405086275698708) (lf 122610110881943) (lf 122610110881943)) (node (lf 958515) (lf 1153049057485979662) (lf 958515) (lf 958515)))) (node (node (node (lf 1335431) (lf 1007675) (lf 8560172038198548529174) (lf 1335431)) (node (lf 56628540203047) (lf 1080962875541815348) (lf 56628540203047) (lf 56628540203047)) (node (lf 1597507) (lf 981884780365381686) (lf 1597507) (lf 1597507)) (node (lf 14966988961) (lf 1022420480646676518) (lf 14966988961) (lf 14966988961))) (node (node (lf 1206973497100812292) (lf 3227925) (lf 990899680899006496) (lf 1206973497100812292)) (node (lf 15906349233) (lf 1035940073541779532) (lf 15906349233) (lf 15906349233)) (node (lf 6107521091) (lf 1035940071327039564) (lf 6107521091) (lf 6107521091)) (node (lf 62129454243941) (lf 140752723689542) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5838659603) (lf 3375437) (lf 990906279042613296) (lf 5838659603)) (node (lf 12550824099) (lf 1144034160575987719) (lf 12550824099) (lf 12550824099)) (node (lf 1712329) (lf 9371981937213971415130) (lf 1712329) (lf 1712329)) (node (lf 16980484325) (lf 990910674673270796) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684894349) (lf 3449251) (lf 140752388079710) (lf 12684894349)) (node (lf 3825655833) (lf 9371927869829187059758) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603593) (lf 1022405086409916438) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023603) (lf 990888684977258516) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1351813) (lf 9335178535360133824700) (lf 6936696432321592819738) (lf 1351813)) (node (lf 8486322024707295297670) (lf 1035927978779656246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926090784102505085681668) (lf 9371927874227233570870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153043564894748832) (lf 1022439173015715888) (lf 1153043564894748832) (lf 1153043564894748832))) (node (node (lf 1140973581) (lf 3309861) (lf 990888686051000356) (lf 1140973581)) (node (lf 11142049619144025096206) (lf 119855827861588) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12249124497688531386436) (lf 9298185946023162839116) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15638257865) (lf 17181728988) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214797333) (lf 3178841) (lf 120959031246904) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 1135033558995271782) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586627) (lf 1022399588180606988) (lf 6107586627) (lf 6107586627)) (node (lf 16175194287) (lf 855768601125404686) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214780943) (lf 3539327) (lf 999920077514719312) (lf 2214780943)) (node (lf 11585104750433446281242) (lf 8412553066105004310580) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12765696389844703002698) (lf 1022407285701640218) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2007269) (lf 1153029266679037972) (lf 2007269) (lf 2007269)))) (node (node (node (lf 598041) (lf 17249067261) (lf 999903581216423962) (lf 598041)) (node (lf 11879653541) (lf 102263507550266) (lf 11879653541) (lf 11879653541)) (node (lf 12027736550504451858438) (lf 8855355991966666555450) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 107598678076773038304280644) (lf 1022424880169648188) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14026940557) (lf 3522869) (lf 7231952430489609371686) (lf 14026940557)) (node (lf 131404458745999) (lf 139646903238740) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 1135026961187029076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 8191029985643268849676) (lf 909387) (lf 909387))) (node (node (lf 14564139161) (lf 3424613) (lf 8560172059089269456956) (lf 14564139161)) (node (lf 9002857885867424645268) (lf 1144052852877934716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308434414017740820) (lf 1022399588314824718) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192074417) (lf 990893082621181966) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2617548835) (lf 95663149137925) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 8043744285419708792884) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 1022407286104293408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783975) (lf 1153006177068728342) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 155659) (lf 17248755897) (lf 855787293360226326) (lf 155659)) (node (lf 11342749859) (lf 918833289090400308) (lf 11342749859) (lf 11342749859)) (node (lf 139650796011694) (lf 8855274924974350483510) (lf 139650796011694) (lf 139650796011694)) (node (lf 17114587351) (lf 1022420480512458788) (lf 17114587351) (lf 17114587351))) (node (node (lf 1006739467) (lf 3293449) (lf 1153022670414479392) (lf 1006739467)) (node (lf 12550758563) (lf 112159246417996) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 8855464078357723643962) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777095) (lf 1022431477776384068) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1220629) (lf 3473729) (lf 1153024870511509552) (lf 1220629)) (node (lf 1466419) (lf 1035947767908483077) (lf 1466419) (lf 1466419)) (node (lf 1071978771065127054) (lf 9371972927815693402198) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9224444023323630321834) (lf 7674692288364302270476) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805797005) (lf 3441009) (lf 140750643249220) (lf 10805797005)) (node (lf 135802505322663) (lf 9298077843139431333934) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 1022420479438716948) (lf 122609976631447) (lf 122609976631447)) (node (lf 811091) (lf 7969669061156398088212) (lf 811091) (lf 811091)))) (node (node (node (lf 1597579) (lf 2056379) (lf 990906277297782806) (lf 1597579)) (node (lf 100616656707747) (lf 1135006071204577332) (lf 100616656707747) (lf 100616656707747)) (node (lf 13624713411) (lf 1135007169977679926) (lf 13624713411) (lf 13624713411)) (node (lf 14832836769) (lf 1022425978204897318) (lf 14832836769) (lf 14832836769))) (node (node (lf 9731940491) (lf 3162391) (lf 1153035864554209312) (lf 9731940491)) (node (lf 15906152589) (lf 1135019264605519877) (lf 15906152589) (lf 15906152589)) (node (lf 14698520779) (lf 8043744298613848326220) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243881) (lf 1022439175163199568) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 118209782161559) (lf 3539277) (lf 999920075367235632) (lf 118209782161559)) (node (lf 33538930286643) (lf 1080989262411497477) (lf 33538930286643) (lf 33538930286643)) (node (lf 16174948497) (lf 9298194966416557129828) (lf 16174948497) (lf 16174948497)) (node (lf 2072813) (lf 1153043559793541132) (lf 2072813) (lf 2072813))) (node (node (lf 14832279693) (lf 3391869) (lf 8560226106682844512324) (lf 14832279693)) (node (lf 101717107974313) (lf 9298239972726016966702) (lf 101717107974313) (lf 101717107974313)) (node (lf 1549287205854937112) (lf 1022420479572934678) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1859795) (lf 1153022669609173012) (lf 1859795) (lf 1859795)))) (node (node (node (lf 319495) (lf 1720444884832141406) (lf 8191075029336124031002) (lf 319495)) (node (lf 3825541159) (lf 1080963973643681799) (lf 3825541159) (lf 3825541159)) (node (lf 112713432342723) (lf 9371972910223507357750) (lf 112713432342723) (lf 112713432342723)) (node (lf 843875) (lf 1022420481854636088) (lf 843875) (lf 843875))) (node (node (lf 2214731789) (lf 3326247) (lf 8560118002699601379364) (lf 2214731789)) (node (lf 105015240155307) (lf 125353386082388) (lf 105015240155307) (lf 105015240155307)) (node (lf 12249124496039062568972) (lf 9298239989218691383372) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789388457) (lf 140753059471464) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5972959257) (lf 3293529) (lf 990899682509619256) (lf 5972959257)) (node (lf 99517816152213) (lf 1144040758250029158) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1022408384273760268) (lf 14430134419) (lf 14430134419)) (node (lf 2089199) (lf 8191048001141289992206) (lf 2089199) (lf 2089199))) (node (node (lf 6375563287) (lf 9060384773) (lf 1044956074325377112) (lf 6375563287)) (node (lf 105016045559987) (lf 918833285667848244) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825607806998102042) (lf 1022418280818081818) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443547829) (lf 1153043560330412052) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1187975) (lf 17249050865) (lf 1153040262198132762) (lf 1187975)) (node (lf 15637815465) (lf 981886982274367546) (lf 15637815465) (lf 15637815465)) (node (lf 15503777987) (lf 981886979388637242) (lf 15503777987) (lf 15503777987)) (node (lf 130307766132933) (lf 138003474776124) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7674638256168252850316) (lf 3522871) (lf 882809991709884454) (lf 7674638256168252850316)) (node (lf 8781505959783715651726) (lf 981902375437156438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966989003) (lf 1135032458745249876) (lf 14966989003) (lf 14966989003)) (node (lf 614443) (lf 6493974566855176880140) (lf 614443) (lf 614443))) (node (node (lf 6107127827) (lf 3408231) (lf 1153030368875036732) (lf 6107127827)) (node (lf 65424633159703) (lf 7527091332868290822190) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 1022408384407977998) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419314353) (lf 8191201123528620867598) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3422904355) (lf 981880382318559237) (lf 3422904355) (lf 3422904355)) (node (lf 12685107381) (lf 8486484157588052852788) (lf 12685107381) (lf 12685107381)) (node (lf 139103053766861) (lf 1022420480244023328) (lf 139103053766861) (lf 139103053766861)) (node (lf 16577781943) (lf 6936696430122569564182) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 548883) (lf 1153056760913395896) (lf 8191201127926667378710) (lf 548883)) (node (lf 125906229436579) (lf 963869282075574277) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094042145) (lf 7896125297933001785398) (lf 4094042145) (lf 4094042145)) (node (lf 14967087321) (lf 1022431475628900388) (lf 14967087321) (lf 14967087321))) (node (node (lf 10403029131) (lf 3244301) (lf 8191201133424225517600) (lf 10403029131)) (node (lf 11879669901) (lf 963882479503720524) (lf 11879669901) (lf 11879669901)) (node (lf 14564270277) (lf 9298194943326812946490) (lf 14564270277) (lf 14564270277)) (node (lf 131407143297191) (lf 1044959921273897028) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182981044251920580612) (lf 3457347) (lf 140750240481328) (lf 10182981044251920580612)) (node (lf 3959873587) (lf 1080983766262743130) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418129) (lf 9372026971011221946454) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194637) (lf 882809989965053964) (lf 7584194637) (lf 7584194637))) (node (node (lf 12684845205) (lf 3539313) (lf 999913479236993104) (lf 12684845205)) (node (lf 9076653869361651925158) (lf 1135002771931168814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1022431474555158548) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023669) (lf 7674566191972782178324) (lf 2023669) (lf 2023669)))) (node (node (node (lf 7158066364012550996100) (lf 1711436586065756220) (lf 1153040261929697302) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 1144013270459334708) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161633475) (lf 8486466144289054965814) (lf 14161633475) (lf 14161633475)) (node (lf 17248755921) (lf 140752723427366) (lf 17248755921) (lf 17248755921))) (node (node (lf 13758505101) (lf 3162395) (lf 999920074293493792) (lf 13758505101)) (node (lf 1062946280492531852) (lf 1144026464464650316) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1663115) (lf 9298122895628379537484) (lf 1663115) (lf 1663115)) (node (lf 13282128667113555558440) (lf 124809335472216) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7896026202252887867526) (lf 3342673) (lf 1153049059767681072) (lf 7896026202252887867526)) (node (lf 29140480991253) (lf 1135032459483644004) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 9372081021903331885156) (lf 16174948553) (lf 16174948553)) (node (lf 8523751535) (lf 6936651389728249266190) (lf 8523751535) (lf 8523751535))) (node (node (lf 990879889287708812) (lf 3506557) (lf 140752253911108) (lf 990879889287708812)) (node (lf 12416639129) (lf 8043600170231632674868) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 1022431474689376278) (lf 14564384969) (lf 14564384969)) (node (lf 2007157) (lf 1153024868632461332) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1368199) (lf 141304358756543) (lf 1153018271965249562) (lf 1368199)) (node (lf 7046766629) (lf 1135007169977434119) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 9298239977124063477814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 1022431476971077688) (lf 1892579) (lf 1892579))) (node (node (lf 5436088337) (lf 3440943) (lf 1153029267752779812) (lf 5436088337)) (node (lf 131403519221927) (lf 131948912214021) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301381) (lf 1026938369496236116) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145129) (lf 1152999579327774732) (lf 16175145129) (lf 16175145129))) (node (node (lf 10805780631) (lf 3440987) (lf 140752253812792) (lf 10805780631)) (node (lf 134702591025317) (lf 1135039056553410672) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369429) (lf 1022425976460066828) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856913489) (lf 7674566188674247294990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1288081172622163982) (lf 138547391594503) (lf 140752388325470) (lf 1288081172622163982)) (node (lf 9224227824150620029098) (lf 9298077846437966217268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 1022431474957811738) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800631) (lf 6493947550754970746902) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1187973) (lf 3162371) (lf 1153043560733065242) (lf 1187973)) (node (lf 3959808043) (lf 1035930177802911802) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 1135009369000935482) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 140754334220348) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5570207763) (lf 3326265) (lf 999920074696146982) (lf 5570207763)) (node (lf 7583703087) (lf 1035945568885194757) (lf 7583703087) (lf 7583703087)) (node (lf 14027382927) (lf 1144040757645852756) (lf 14027382927) (lf 14027382927)) (node (lf 2056429) (lf 8191075021639542636556) (lf 2056429) (lf 2056429))) (node (node (lf 50031738707987) (lf 3228009) (lf 990910677894496316) (lf 50031738707987)) (node (lf 11437512781245968597014) (lf 9371765740242601426990) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 65427317907527) (lf 1022425976594284558) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445818464107210014896) (lf 140750240202766) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013838499) (lf 1035923578652311557) (lf 12013838499) (lf 12013838499)) (node (lf 1548469) (lf 8855464075059188760628) (lf 1548469) (lf 1548469)) (node (lf 1810637) (lf 1022424878290599968) (lf 1810637) (lf 1810637)) (node (lf 17249001657) (lf 990879889018322966) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1335429) (lf 2056315) (lf 999903580947988502) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1026919680013271092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175925887434784) (lf 8855355989767643299894) (lf 175925887434784) (lf 175925887434784)) (node (lf 14967054545) (lf 140752723410980) (lf 14967054545) (lf 14967054545))) (node (node (lf 11476885643) (lf 3162383) (lf 936853186835775520) (lf 11476885643)) (node (lf 12685025445) (lf 1026932871938015237) (lf 12685025445) (lf 12685025445)) (node (lf 15638143177) (lf 9372080998813587701818) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 1022435875957178438) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12147957909) (lf 3162439) (lf 1153029268558086192) (lf 12147957909)) (node (lf 12148170899) (lf 1135026961187028999) (lf 12148170899) (lf 12148170899)) (node (lf 1513271052884049936) (lf 9298185953719744233562) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175177957) (lf 140750240186380) (lf 16175177957) (lf 16175177957))) (node (node (lf 14832607387) (lf 3473779) (lf 122060556189790) (lf 14832607387)) (node (lf 9076653868811560468630) (lf 9298122879135705120814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 1044959918052671508) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007219) (lf 6789140490831622602772) (lf 2007219) (lf 2007219)))) (node (node (node (lf 303109) (lf 9445872513900345131228) (lf 8560289131788860375062) (lf 303109)) (node (lf 6715398561535624495238) (lf 100064484294710) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 55530505150531) (lf 8412697182392592056374) (lf 55530505150531) (lf 55530505150531)) (node (lf 1153043565163249872) (lf 1022424879364341808) (lf 1153043565163249872) (lf 1153043565163249872))) (node (node (lf 11745239183) (lf 3178789) (lf 1153043561135718432) (lf 11745239183)) (node (lf 1433647) (lf 117656670355540) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 8855419052257054507084) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257893) (lf 140754334449752) (lf 15638257893) (lf 15638257893))) (node (node (lf 1677910037) (lf 3490133) (lf 8560136028093227171896) (lf 1677910037)) (node (lf 33538661720085) (lf 1080990363332509798) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 9372081028500401651824) (lf 6107603027) (lf 6107603027)) (node (lf 8523735087) (lf 990874390923231246) (lf 8523735087) (lf 8523735087))) (node (node (lf 990895282853150860) (lf 3408255) (lf 140752253927494) (lf 990895282853150860)) (node (lf 1531963) (lf 7527109350565335220276) (lf 1531963) (lf 1531963)) (node (lf 1777865) (lf 1130525562327777302) (lf 1777865) (lf 1777865)) (node (lf 7852564565) (lf 140750240251924) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 204817) (lf 9445881521099733975230) (lf 8191201130125690634266) (lf 204817)) (node (lf 11342766245) (lf 1144014369970962486) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 7896125300132025040954) (lf 1630279) (lf 1630279)) (node (lf 59930430971973) (lf 140752723574840) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 11879456911) (lf 3375413) (lf 990888686185218086) (lf 11879456911)) (node (lf 96218744414351) (lf 138547391594580) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 1144031961552699476) (lf 121509793800333) (lf 121509793800333)) (node (lf 893003) (lf 7674512144379207122956) (lf 893003) (lf 893003))) (node (node (lf 12416393365) (lf 3318163) (lf 999903583498125372) (lf 12416393365)) (node (lf 9002857885867424759972) (lf 1144046255808168048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308436063486623812) (lf 1022439170599796748) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 111225344864161882050265136) (lf 1153011674090078222) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 270353) (lf 819750798618968110) (lf 270353) (lf 270353)) (node (lf 9224227823600260169882) (lf 1026919677798547508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1022439171539320858) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089207) (lf 7674539171474529533974) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1253521) (lf 3416479) (lf 1153012774809681952) (lf 1253521)) (node (lf 10994520702000933650442) (lf 1135009369739460666) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7047028807) (lf 8855401027962940342330) (lf 7047028807) (lf 7047028807)) (node (lf 9003074083391570215076) (lf 16846127294) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013707411) (lf 3473723) (lf 990893084902883376) (lf 12013707411)) (node (lf 11879702697) (lf 1080981567373705302) (lf 11879702697) (lf 11879702697)) (node (lf 14966939791) (lf 8412697199984778100822) (lf 14966939791) (lf 14966939791)) (node (lf 2056431) (lf 7231916387398939181068) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 3359083) (lf 1044956072446328892) (lf 14698111123)) (node (lf 101717107957911) (lf 8043618181331607306286) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 1044959917650018318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445818463007429755056) (lf 1153040261392826382) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1351717) (lf 1135002772535476270) (lf 1351717) (lf 1351717)) (node (lf 105015911309487) (lf 9298194940028278063156) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451415) (lf 1022435873407041568) (lf 69825364451415) (lf 69825364451415)) (node (lf 17248985321) (lf 990882088041611286) (lf 17248985321) (lf 17248985321)))))) (node (node (node (node (node (lf 155655) (lf 16443449529) (lf 1153018271696814102) (lf 155655)) (node (lf 88255274414891845003001860) (lf 837768495663366196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019321196298414) (lf 7527109351664846848054) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1827035) (lf 1022408385884373028) (lf 1827035) (lf 1827035))) (node (node (lf 1646761) (lf 3211529) (lf 7674674284960909033504) (lf 1646761)) (node (lf 11745452195) (lf 112155823800325) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 8855419042361449857082) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 17181728958) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013756563) (lf 3375425) (lf 990895283926171696) (lf 12013756563)) (node (lf 16174686377) (lf 1144031962157006934) (lf 16174686377) (lf 16174686377)) (node (lf 999913480043151502) (lf 8486529212276024311894) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056395) (lf 7231952416195958210572) (lf 2056395) (lf 2056395))) (node (node (lf 120409073868939) (lf 3285391) (lf 972885284402954308) (lf 120409073868939)) (node (lf 135802102669463) (lf 7896125293534955274286) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 1022407285298987028) (lf 135804250415303) (lf 135804250415303)) (node (lf 974947) (lf 5903633724897170210836) (lf 974947) (lf 974947)))) (node (node (node (lf 1597575) (lf 2072827) (lf 990900779739562006) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1135006070465789957) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4765294659) (lf 1026920777310175286) (lf 4765294659) (lf 4765294659)) (node (lf 17248805025) (lf 1130506871703568422) (lf 17248805025) (lf 17248805025))) (node (node (lf 9887797105876965343236) (lf 3277077) (lf 1153029267484344352) (lf 9887797105876965343236)) (node (lf 15906250893) (lf 1080976068271767557) (lf 15906250893) (lf 15906250893)) (node (lf 6107521035) (lf 1080976068271833164) (lf 6107521035) (lf 6107521035)) (node (lf 57731273498697) (lf 140754334302278) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5838921751) (lf 3440973) (lf 1153035865627951152) (lf 5838921751)) (node (lf 12550824083) (lf 1144034161180262490) (lf 12550824083) (lf 12550824083)) (node (lf 16174948553) (lf 9298239996915272777818) (lf 16174948553) (lf 16174948553)) (node (lf 15906676941) (lf 1153040261258608652) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832377997) (lf 3187075) (lf 140753059168360) (lf 14832377997)) (node (lf 3825639465) (lf 9298185929530488422446) (lf 3825639465) (lf 3825639465)) (node (lf 48934106603545) (lf 1022407285433204758) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056419) (lf 1153018271562596372) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1613957) (lf 2089087) (lf 855771900465643546) (lf 1613957)) (node (lf 1384489) (lf 1035927976698888199) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 8486529194683838267446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153042465383121056) (lf 1044959919931719728) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 2214731791) (lf 3162407) (lf 8560081973902582349860) (lf 2214731791)) (node (lf 11142328842871013457958) (lf 125351037140997) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12248998395249496195084) (lf 9371972922318135263308) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638257833) (lf 17181925596) (lf 15638257833) (lf 15638257833))) (node (node (lf 3825410069) (lf 3211609) (lf 999903583229689912) (lf 3825410069)) (node (lf 93091568025198314593222676) (lf 1144040757645852677) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107586579) (lf 1022401787203895308) (lf 6107586579) (lf 6107586579)) (node (lf 17114718439) (lf 7231817309306648477710) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375612439) (lf 98965106622469) (lf 140752254009424) (lf 6375612439)) (node (lf 11585104750433446215706) (lf 8855274923874838855732) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12765696389844703002650) (lf 1022408385213284378) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2007221) (lf 999920073488187412) (lf 2007221) (lf 2007221)))) (node (node (node (lf 598057) (lf 17249067249) (lf 140750240301082) (lf 598057)) (node (lf 12416524453) (lf 963872580610506757) (lf 12416524453) (lf 12416524453)) (node (lf 14430052551) (lf 9298077849736501100602) (lf 14430052551) (lf 14430052551)) (node (lf 107598678076773038304280612) (lf 1130512370738184252) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11879587985) (lf 3408183) (lf 8560118003799113007142) (lf 11879587985)) (node (lf 7010555477762724118670) (lf 139646433132551) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 1144034160575987796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 1153003977374351372) (lf 909355) (lf 909355))) (node (node (lf 7969822190145161576596) (lf 3457381) (lf 1153029269363392572) (lf 7969822190145161576596)) (node (lf 1499191) (lf 6862999539014284247086) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486509076) (lf 1022401787338113038) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141303419363505) (lf 1153022669206519822) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2885984291) (lf 95666437783598) (lf 2885984291) (lf 2885984291)) (node (lf 8389107765) (lf 9298122882434240004148) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 1022408385615937568) (lf 14832853197) (lf 14832853197)) (node (lf 17114783959) (lf 6125039690877872898070) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 286731) (lf 15638143161) (lf 7305757412386998288406) (lf 286731)) (node (lf 99517145063587) (lf 98961684070405) (lf 99517145063587) (lf 99517145063587)) (node (lf 1144019321196298414) (lf 9297996782744185028662) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 2089183) (lf 124807321780260) (lf 2089183) (lf 2089183))) (node (node (lf 1812045835) (lf 3326217) (lf 855787294031314976) (lf 1812045835)) (node (lf 12550758539) (lf 963882476215304197) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 9298185936127558189114) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 1022435875822960708) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801122323) (lf 3522881) (lf 882809992380973104) (lf 46732801122323)) (node (lf 3691421747) (lf 1035947769988956250) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 8855473100950141190230) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941613) (lf 990895281510252556) (lf 1941613) (lf 1941613))) (node (node (lf 12684894363) (lf 3457393) (lf 120959568166982) (lf 12684894363)) (node (lf 135802505322647) (lf 9371864819434403758126) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 124807321649172) (lf 118211661586583) (lf 118211661586583)) (node (lf 811059) (lf 990874391325884436) (lf 811059) (lf 811059)))) (node (node (node (lf 1335443) (lf 2072701) (lf 8191291199919214952470) (lf 1335443)) (node (lf 100617059377319) (lf 1144013269854748677) (lf 100617059377319) (lf 100617059377319)) (node (lf 14161584323) (lf 1144014369366638646) (lf 14161584323) (lf 14161584323)) (node (lf 17248788689) (lf 1022431475763118118) (lf 17248788689) (lf 17248788689))) (node (node (lf 1155211) (lf 3211543) (lf 990910676015448096) (lf 1155211)) (node (lf 15906349197) (lf 1135019265209892940) (lf 15906349197) (lf 15906349197)) (node (lf 13758980235) (lf 8412679180088710447180) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227529) (lf 1044959922079203408) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 118209782145171) (lf 3178833) (lf 1044956071641022512) (lf 118209782145171)) (node (lf 31339638579221) (lf 1080989263820882020) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432137) (lf 9371981942711529554020) (lf 14027432137) (lf 14027432137)) (node (lf 1941709) (lf 1153002877996924942) (lf 1941709) (lf 1941709))) (node (node (lf 14832607381) (lf 3416479) (lf 8560262135479863541828) (lf 14832607381)) (node (lf 101717107974297) (lf 9372026949020989390894) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691760790363645214744) (lf 124807321665558) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1859763) (lf 855787293226008596) (lf 1859763) (lf 1859763)))) (node (node (node (lf 581639) (lf 1720444884832075870) (lf 8560009910810986151962) (lf 581639)) (node (lf 7046766631) (lf 1080963975187660854) (lf 7046766631) (lf 7046766631)) (node (lf 125907571876035) (lf 8855473083357955145782) (lf 125907571876035) (lf 125907571876035)) (node (lf 811075) (lf 124807321944120) (lf 811075) (lf 811075))) (node (node (lf 3288473613) (lf 3309867) (lf 1153024869706203172) (lf 3288473613)) (node (lf 97318524510351) (lf 126450682986501) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531337228) (lf 9372026965513663807564) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15638241481) (lf 140754334580840) (lf 15638241481) (lf 15638241481))) (node (node (lf 5973155865) (lf 3342681) (lf 990906279579484216) (lf 5973155865)) (node (lf 103916265447589) (lf 1135039055815114757) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569923) (lf 1022413881831981068) (lf 14698569923) (lf 14698569923)) (node (lf 17114718383) (lf 1153006176531857422) (lf 17114718383) (lf 17114718383))) (node (node (lf 6375563279) (lf 119855827861509) (lf 140752254074968) (lf 6375563279)) (node (lf 105016045559963) (lf 7896125296833490157620) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350227) (lf 124807321698330) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023543) (lf 1153049057888632852) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1253511) (lf 2105597) (lf 999920073890840602) (lf 1253511)) (node (lf 15637881001) (lf 1026922976333217797) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044291) (lf 1026922976333430842) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132901) (lf 1044959920737026108) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1204243) (lf 3178809) (lf 140750240399398) (lf 1204243)) (node (lf 8781505959783715618958) (lf 981902375571374166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415695) (lf 1144039658134208596) (lf 14027415695) (lf 14027415695)) (node (lf 109412288176133264657432618) (lf 7674566187574735667212) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3959644171) (lf 3424615) (lf 990906279847919676) (lf 3959644171)) (node (lf 11437233557518980268054) (lf 8043600166933097791534) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 65427317923927) (lf 1022413881966198798) (lf 65427317923927) (lf 65427317923927)) (node (lf 132506789224625) (lf 1153024868229808142) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 87650737709102135901454371) (lf 981880385204600878) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1548475) (lf 8855419039062914973748) (lf 1548475) (lf 1548475)) (node (lf 14832853197) (lf 1130506871300915232) (lf 14832853197) (lf 14832853197)) (node (lf 16577650871) (lf 855771900197208086) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1108019664322756792) (lf 1153024868766679062) (lf 77978150488493595035746308)) (node (lf 12148088997) (lf 981883680853491717) (lf 12148088997) (lf 12148088997)) (node (lf 3825606689) (lf 8043699250522946633782) (lf 3825606689) (lf 3825606689)) (node (lf 14967087313) (lf 1022435873675477028) (lf 14967087313) (lf 14967087313))) (node (node (lf 10403045515) (lf 3260685) (lf 8560136014899087638560) (lf 10403045515)) (node (lf 12684976293) (lf 981896874993221637) (lf 12684976293) (lf 12684976293)) (node (lf 15638012101) (lf 9371981919621785370682) (lf 15638012101) (lf 15638012101)) (node (lf 135805189808295) (lf 140752723673156) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 83418980840614172431630340) (lf 3227973) (lf 7969876242132420296752) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 1080983766396960858) (lf 12282405043) (lf 12282405043)) (node (lf 1513271052884082760) (lf 9372081014206750490710) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 8389501029) (lf 936853185493598220) (lf 8389501029) (lf 8389501029))) (node (node (lf 14832328853) (lf 3359091) (lf 140751448555600) (lf 14832328853)) (node (lf 9076653869361651925142) (lf 1144009971320127534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 1022435872601735188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056437) (lf 7969714097152671875092) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1089541) (lf 1711436586065690684) (lf 999920073622405142) (lf 1089541)) (node (lf 127005338427555) (lf 837769595174993974) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 8855401025763917086774) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14564335777) (lf 140754334040102) (lf 14564335777) (lf 14564335777))) (node (node (lf 1679501) (lf 3490079) (lf 1044956070567280672) (lf 1679501)) (node (lf 1062952877965000844) (lf 1144026463994478599) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14698504387) (lf 9371909871923351961676) (lf 14698504387) (lf 14698504387)) (node (lf 13282160193960348811304) (lf 1022439175700070488) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 963870386017198214) (lf 3375445) (lf 7674692312553558081592) (lf 963870386017198214)) (node (lf 33538930286629) (lf 1144039658604183652) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948497) (lf 9298240003512342544486) (lf 16174948497) (lf 16174948497)) (node (lf 7584210991) (lf 855766402102116366) (lf 7584210991) (lf 7584210991))) (node (node (lf 990895282853200020) (lf 3539325) (lf 1153043563551637572) (lf 990895282853200020)) (node (lf 12416622761) (lf 8855256909476329340980) (lf 12416622761) (lf 12416622761)) (node (lf 1777879) (lf 1022435872735952918) (lf 1777879) (lf 1777879)) (node (lf 8389566565) (lf 882809990501924884) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1630343) (lf 140204310257855) (lf 990893083426488346) (lf 1630343)) (node (lf 3825606697) (lf 1144014369366392837) (lf 3825606697) (lf 3825606697)) (node (lf 1026930679425286276) (lf 9372026953419035902006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859779) (lf 1022435875017654328) (lf 1859779) (lf 1859779))) (node (node (lf 5436219409) (lf 3457327) (lf 999920074561929252) (lf 5436219409)) (node (lf 105015240155279) (lf 131950321729620) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323589) (lf 1035945568885194836) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 5903624713299868942348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12416393367) (lf 3473755) (lf 1153043562746331192) (lf 12416393367)) (node (lf 134702591025301) (lf 1144046255204073477) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 1022431474018287628) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129454063665) (lf 990879888481452046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1288081172219478030) (lf 139646903238663) (lf 140753059414120) (lf 1288081172219478030)) (node (lf 9224227824150620029082) (lf 9371864822732938641460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066907) (lf 1022435873004388378) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986798679) (lf 6936669408524805292054) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1253509) (lf 3195139) (lf 1153049058291286042) (lf 1253509)) (node (lf 3154468875) (lf 1035930177937129530) (lf 3154468875) (lf 3154468875)) (node (lf 4899528773) (lf 1144016568389894202) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 124807724646468) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812127763) (lf 3359035) (lf 140752253665318) (lf 1812127763)) (node (lf 7583703081) (lf 1035945570965700694) (lf 7583703081) (lf 7583703081)) (node (lf 14966988943) (lf 1135039055815114836) (lf 14966988943) (lf 14966988943)) (node (lf 1941707) (lf 6493992581253686394892) (lf 1941707) (lf 1941707))) (node (node (lf 50031738707979) (lf 3260777) (lf 8191327249606954909756) (lf 50031738707979)) (node (lf 11437512780695877238806) (lf 7527109347266800336942) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 1022431474152505358) (lf 52232641372183) (lf 52232641372183)) (node (lf 8892402629997261095088) (lf 1153029266276384782) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476983971) (lf 1035923580733145134) (lf 11476983971) (lf 11476983971)) (node (lf 16980091061) (lf 9298185932829023305780) (lf 16980091061) (lf 16980091061)) (node (lf 2072797) (lf 882793496149786656) (lf 2072797) (lf 2072797)) (node (lf 16577798361) (lf 8191075027137100775446) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 1597573) (lf 1024123) (lf 140750240268310) (lf 1597573)) (node (lf 1368103) (lf 1026919677798285319) (lf 1368103) (lf 1368103)) (node (lf 175925887369248) (lf 9298077847537477845046) (lf 175925887369248) (lf 175925887369248)) (node (lf 17248805081) (lf 140754334023716) (lf 17248805081) (lf 17248805081))) (node (node (lf 13624369291) (lf 3211535) (lf 120959031050272) (lf 13624369291)) (node (lf 11879620749) (lf 1026932874152804428) (lf 11879620749) (lf 11879620749)) (node (lf 8560262142083443769540) (lf 963882476215369804) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076843046387410583718) (lf 124809335324742) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 810731505810817156) (lf 3211591) (lf 990900781484392496) (lf 810731505810817156)) (node (lf 12550856883) (lf 1135026961925505114) (lf 12550856883) (lf 12550856883)) (node (lf 12396716465226405969936) (lf 9371972930014716657754) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980517101) (lf 990899679556829196) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805747853) (lf 3506547) (lf 127558114328680) (lf 10805747853)) (node (lf 1515577) (lf 9371909855430677545006) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 140752723279892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056439) (lf 1153011674492731412) (lf 2056439) (lf 2056439)))) (node (node (node (lf 565253) (lf 9445872513900345131196) (lf 1153043560464629782) (lf 565253)) (node (lf 8486285992611741450374) (lf 963870384741597238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042021443) (lf 8486484158687564480566) (lf 55531042021443) (lf 55531042021443)) (node (lf 999920078052524192) (lf 1022431476434206768) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 11745222795) (lf 3195173) (lf 1153049058693939232) (lf 11745222795)) (node (lf 26941189349415) (lf 117656804573268) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921869) (lf 9298140910026889052236) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145191) (lf 124809469722718) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214797335) (lf 3539285) (lf 1153024871048380472) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 1135033558256893957) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933443) (lf 124807724097604) (lf 5704933443) (lf 5704933443)) (node (lf 16175194343) (lf 8191029986742780477454) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214813719) (lf 3441023) (lf 1153043563685855302) (lf 2214813719)) (node (lf 33539064487979) (lf 837768492375031860) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777817) (lf 1044959918186889238) (lf 1777817) (lf 1777817)) (node (lf 7852564533) (lf 7674728321559367811092) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 335889) (lf 9408965512754617893054) (lf 1153024869035114522) (lf 335889)) (node (lf 11879653543) (lf 918836583665713157) (lf 11879653543) (lf 11879653543)) (node (lf 12027664485213765386246) (lf 8043699252721969889338) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 59930430971941) (lf 140754334187576) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14026940559) (lf 3391797) (lf 8560081975002093977638) (lf 14026940559)) (node (lf 105015105904783) (lf 138546787287047) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132676) (lf 1026940568519524436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 990873291277369356) (lf 892971) (lf 892971))) (node (node (lf 14563877013) (lf 3514795) (lf 1044939579771912252) (lf 14563877013)) (node (lf 9002857885867424759956) (lf 1144052852273938437) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544182333624451366932) (lf 1044959917515800588) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13577312605488510795824) (lf 1153012773601722382) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1319065) (lf 819750798753185838) (lf 1319065) (lf 1319065)) (node (lf 1548349) (lf 1080962874132299828) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 1044959918455324698) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023655) (lf 990876590483390486) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1384593) (lf 3514795) (lf 7674638256163890004000) (lf 1384593)) (node (lf 1433771) (lf 1144016568389681157) (lf 1433771) (lf 1433771)) (node (lf 5436416069) (lf 9298122885732774887482) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 122058542178398) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3506491) (lf 8191183127821809025072) (lf 14161191059)) (node (lf 11879702673) (lf 1135024762163740677) (lf 11879702673) (lf 11879702673)) (node (lf 14966907023) (lf 8486484176279750525014) (lf 14966907023) (lf 14966907023)) (node (lf 1958091) (lf 7674638245168773726220) (lf 1958091) (lf 1958091))) (node (node (lf 12550627467) (lf 3391851) (lf 140752253845564) (lf 12550627467)) (node (lf 105015777091751) (lf 8486340039101441851438) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 140752723230734) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974965) (lf 999920073085534222) (lf 974965) (lf 974965))) (node (node (lf 55528894275619) (lf 1144009971790233646) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551866551) (lf 9371981916323250487348) (lf 140200551866551) (lf 140200551866551)) (node (lf 6376087639) (lf 124809335013408) (lf 6376087639) (lf 6376087639)) (node (lf 17248985305) (lf 7305658333195195957270) (lf 17248985305) (lf 17248985305)))))) (node (node (node (node (node (lf 286727) (lf 17248887001) (lf 990893083158052886) (lf 286727)) (node (lf 10773348927598900822020) (lf 837768495797583924) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 139650796044470) (lf 837769591886659638) (lf 139650796044470) (lf 139650796044470)) (node (lf 17114587355) (lf 1022413883442593828) (lf 17114587355) (lf 17114587355))) (node (node (lf 7379454317793767374980) (lf 3227913) (lf 990893083829141536) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 112159112200268) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 9298140900131284402234) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 17181925566) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161240211) (lf 3408193) (lf 8191201142220318539824) (lf 14161240211)) (node (lf 16174686353) (lf 1026940570734198874) (lf 16174686353) (lf 16174686353)) (node (lf 1071971074081079438) (lf 8855464093750886432854) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056363) (lf 990893082486964236) (lf 2056363) (lf 2056363))) (node (node (lf 981886983751221386) (lf 3375473) (lf 120959433949252) (lf 981886983751221386)) (node (lf 100617327796375) (lf 8043699246124900122670) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 1022408384810631188) (lf 119311441649815) (lf 119311441649815)) (node (lf 974931) (lf 6789077440436839301140) (lf 974931) (lf 974931)))) (node (node (node (lf 1204363) (lf 2089211) (lf 8191246163922941165590) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1135006071070359604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97322144410151951708749891) (lf 1035927976699134006) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832836817) (lf 124807321796646) (lf 14832836817) (lf 14832836817))) (node (node (lf 1207006482449645572) (lf 3293461) (lf 7969885240535582031904) (lf 1207006482449645572)) (node (lf 12684927117) (lf 1080976069681348684) (lf 12684927117) (lf 12684927117)) (node (lf 1679563) (lf 1135019264605585484) (lf 1679563) (lf 1679563)) (node (lf 57731273498665) (lf 1022435876628267088) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 84023517546404981246148614) (lf 3457357) (lf 990910677089189936) (lf 84023517546404981246148614)) (node (lf 6863008549520194945170) (lf 1035953265466703877) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1974481) (lf 9372026973210245202010) (lf 1974481) (lf 1974481)) (node (lf 1941733) (lf 999920072951316492) (lf 1941733) (lf 1941733))) (node (node (lf 14832607393) (lf 3219847) (lf 8560181070686570725444) (lf 14832607393)) (node (lf 3825639449) (lf 9371972905825460846638) (lf 3825639449) (lf 3825639449)) (node (lf 1549287205854937160) (lf 1022408384944848918) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2056403) (lf 7231952420594004721684) (lf 2056403) (lf 2056403)))) (node (node (node (lf 122887) (lf 14093884496544902529118) (lf 7674566195271317061658) (lf 122887)) (node (lf 2751782949) (lf 1080963973643681797) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115941660810297348) (lf 8855464076158700388406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 140752723509296) (lf 1859683) (lf 1859683))) (node (node (lf 3288473615) (lf 3211559) (lf 1153018272636338212) (lf 3288473615)) (node (lf 11142328842871013457934) (lf 125353251864660) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 100344827885064449117683724) (lf 9298194953222417596492) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145189) (lf 140752723886174) (lf 16175145189) (lf 16175145189))) (node (node (lf 5972893717) (lf 3227993) (lf 1044939579503476792) (lf 5972893717)) (node (lf 101716973740197) (lf 1144040758115811430) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698602707) (lf 1022405085738827788) (lf 14698602707) (lf 14698602707)) (node (lf 1958119) (lf 7674539167076483022862) (lf 1958119) (lf 1958119))) (node (node (lf 6375612431) (lf 100064618266629) (lf 1153043564356943952) (lf 6375612431)) (node (lf 94905178115550791936065562) (lf 9297996781644673400884) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844702937114) (lf 1130494776270176282) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980549861) (lf 1044956069761974292) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 79791760605869320014184452) (lf 2105599) (lf 8191291202118238208026) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 963872583764852794) (lf 15637749925) (lf 15637749925)) (node (lf 15503794375) (lf 9371864826031473524794) (lf 15503794375) (lf 15503794375)) (node (lf 107598678058756990325784612) (lf 1022435875286089788) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14027071633) (lf 3424567) (lf 1153022670817132582) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 139647037456468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 1035953265466703956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 5903651734897633214476) (lf 811083) (lf 811083))) (node (node (lf 1269787) (lf 3506533) (lf 7969885255928744820796) (lf 1269787)) (node (lf 31339772698647) (lf 9297969756748374245422) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1022405085873045518) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 855787292823355406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2886000675) (lf 963865986695086126) (lf 2886000675) (lf 2886000675)) (node (lf 1423205656064114740) (lf 9371909858729212428340) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 16980353243) (lf 1022413883174158368) (lf 16980353243) (lf 16980353243)) (node (lf 17114783927) (lf 6493974572352735019030) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 548875) (lf 1153056760913527000) (lf 7969840199041750106134) (lf 548875)) (node (lf 12148056227) (lf 98964972666932) (lf 12148056227) (lf 12148056227)) (node (lf 4094107697) (lf 9371783759039157452854) (lf 4094107697) (lf 4094107697)) (node (lf 14967070935) (lf 138001461313572) (lf 14967070935) (lf 14967070935))) (node (node (lf 2885787659) (lf 3178765) (lf 7674692299359418548256) (lf 2885787659)) (node (lf 11879669925) (lf 963882479369502796) (lf 11879669925) (lf 11879669925)) (node (lf 15638012103) (lf 9371972912422530613306) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288167) (lf 124809335308356) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 46732801155093) (lf 3547567) (lf 120959031181360) (lf 46732801155093)) (node (lf 3959857203) (lf 1035947767908483079) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 9298194958719975735382) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 8560136003903971360780) (lf 7584194661) (lf 7584194661))) (node (node (lf 14832378011) (lf 3482023) (lf 140750777466950) (lf 14832378011)) (node (lf 135801968320663) (lf 981880382318870574) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 1022424877485293588) (lf 122609976533143) (lf 122609976533143)) (node (lf 679987) (lf 6789122476433113088020) (lf 679987) (lf 679987)))) (node (node (node (lf 1597587) (lf 1711436586065756268) (lf 1153035863883120662) (lf 1597587)) (node (lf 127005338443943) (lf 1144013270325116980) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624729795) (lf 8043744286519220420662) (lf 13624729795) (lf 13624729795)) (node (lf 14832771233) (lf 1022435873809694758) (lf 14832771233) (lf 14832771233))) (node (node (lf 13758472331) (lf 3277079) (lf 8560262115688654241824) (lf 13758472331)) (node (lf 846773498378748044) (lf 1135019265344110668) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1663171) (lf 8486466156383682871372) (lf 1663171) (lf 1663171)) (node (lf 62129454227497) (lf 140752723771472) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 819738705199775878) (lf 3211601) (lf 140752253747248) (lf 819738705199775878)) (node (lf 33538661834789) (lf 1135032458745249797) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948557) (lf 9298240002412830916708) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 5682272792713718054926) (lf 1957999) (lf 1957999))) (node (node (lf 14832607373) (lf 3441021) (lf 999920076709412932) (lf 14832607373)) (node (lf 12416639157) (lf 9372080992216517935150) (lf 12416639157) (lf 12416639157)) (node (lf 1549287205854838808) (lf 1022424877619511318) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1728691) (lf 7969840197942238478356) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1171591) (lf 14093884496544902529118) (lf 1153009475872096282) (lf 1171591)) (node (lf 3288670245) (lf 1135007169977434117) (lf 3288670245) (lf 3288670245)) (node (lf 125907840311491) (lf 9298194941127789690934) (lf 125907840311491) (lf 125907840311491)) (node (lf 811043) (lf 1022424879901212728) (lf 811043) (lf 811043))) (node (node (lf 5435957261) (lf 3359023) (lf 120959031083044) (lf 5435957261)) (node (lf 105015240155303) (lf 126452763508820) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793849541) (lf 9372081008709192351820) (lf 121509793849541) (lf 121509793849541)) (node (lf 15638241449) (lf 5903597691702104670220) (lf 15638241449) (lf 15638241449))) (node (node (lf 84628054252200188107210772) (lf 3359067) (lf 990910677626060856) (lf 84628054252200188107210772)) (node (lf 103916265447573) (lf 1135039056419192944) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 1022418279878557708) (lf 14698569875) (lf 14698569875)) (node (lf 1958063) (lf 6936696425724523053070) (lf 1958063) (lf 1958063))) (node (node (lf 6375530511) (lf 126452897726469) (lf 1153043564893814872) (lf 6375530511)) (node (lf 105015911276699) (lf 8043699249423435006004) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 138001461231642) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800679) (lf 5903651740395191353366) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1384583) (lf 17249050865) (lf 140752253567002) (lf 1384583)) (node (lf 1400875) (lf 1026922978548154426) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 1035930175722389562) (lf 15503909063) (lf 15503909063)) (node (lf 134705812644005) (lf 1130531062436134972) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1543675923) (lf 3277113) (lf 990899681301659686) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 1026938371710943318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966988999) (lf 1080990361923141716) (lf 14966988999) (lf 14966988999)) (node (lf 1958125) (lf 7969714092754625363980) (lf 1958125) (lf 1958125))) (node (node (lf 6107127819) (lf 3457383) (lf 8560226102284798001212) (lf 6107127819)) (node (lf 11437512781245968695334) (lf 8855256906177794457646) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 52232775720983) (lf 124807321600014) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419117745) (lf 120959030902798) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11208532131) (lf 1026916381478387758) (lf 11208532131) (lf 11208532131)) (node (lf 16980091067) (lf 9298140896832749518900) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 124807321747488) (lf 16980353243) (lf 16980353243)) (node (lf 17249001705) (lf 7674566193072293806102) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1138821) (lf 1153056760108089528) (lf 936853186164686870) (lf 1138821)) (node (lf 15369314469) (lf 981883683739484212) (lf 15369314469) (lf 15369314469)) (node (lf 1441184869865881632) (lf 8412634131997808754742) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 17248805085) (lf 124809335046180) (lf 17248805085) (lf 17248805085))) (node (node (lf 11476787339) (lf 3293453) (lf 1153024869437767712) (lf 11476787339)) (node (lf 11476967565) (lf 981896877879017548) (lf 11476967565) (lf 11476967565)) (node (lf 14564335817) (lf 9298239979323086733370) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 140754334285892) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10182981059645284720644) (lf 3260741) (lf 990899681972748336) (lf 10182981059645284720644)) (node (lf 12550840499) (lf 1135026961187028997) (lf 12550840499) (lf 12550840499)) (node (lf 1513254010118275088) (lf 8486529214475047567450) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7315693645) (lf 120959030886412) (lf 7315693645) (lf 7315693645))) (node (node (lf 12684845197) (lf 3391859) (lf 120960776126552) (lf 12684845197)) (node (lf 9076626847213796245654) (lf 8043744282121173909550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 124809334915092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007267) (lf 990879888884105236) (lf 2007267) (lf 2007267)))) (node (node (node (lf 106501) (lf 14020088513050675347516) (lf 1044956069896192022) (lf 106501)) (node (lf 127005875298467) (lf 918834388467810358) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 9298122883533751631926) (lf 1613893) (lf 1613893)) (node (lf 17248755873) (lf 1022418282294476848) (lf 17248755873) (lf 17248755873))) (node (node (lf 1171471) (lf 3522847) (lf 140752253616160) (lf 1171471)) (node (lf 1062952877562298508) (lf 1144026464598868044) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14698504331) (lf 8412697194487219961932) (lf 14698504331) (lf 14698504331)) (node (lf 13282160193960214593576) (lf 1044959922616074328) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 963870385950048390) (lf 3424597) (lf 990895284463042616) (lf 963870385950048390)) (node (lf 33538930286613) (lf 1144039658738401380) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 9372026979807314968678) (lf 1728595) (lf 1728595)) (node (lf 8523735143) (lf 7231799294908138962958) (lf 8523735143) (lf 8523735143))) (node (node (lf 990895282853200012) (lf 3359103) (lf 990910678565584966) (lf 990895282853200012)) (node (lf 12416622745) (lf 9297978767246163886132) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 124809334931478) (lf 14564384969) (lf 14564384969)) (node (lf 8389566549) (lf 120959030951956) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 204807) (lf 9445881521099734106334) (lf 855787293628661786) (lf 204807)) (node (lf 7046832169) (lf 1144014369836744758) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878448541828) (lf 9372080996614564446262) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859747) (lf 124809335210040) (lf 1859747) (lf 1859747))) (node (node (lf 9731956877) (lf 3211569) (lf 140752253648932) (lf 9731956877)) (node (lf 131404458762415) (lf 131950455947348) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724033677) (lf 1080981565829988436) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 6493920523659648335884) (lf 909421) (lf 909421))) (node (node (lf 14563877015) (lf 3490139) (lf 972881985733853244) (lf 14563877015)) (node (lf 103915996881045) (lf 1144046255673950320) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 1022435872064864268) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992464) (lf 8191075022739054264334) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1318945) (lf 810743599364210734) (lf 1153049062854688862) (lf 1318945)) (node (lf 9224227824150619963546) (lf 963869282075836468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 124809334964250) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798647) (lf 855768601662275606) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1384581) (lf 3227907) (lf 1153011675298037792) (lf 1384581)) (node (lf 3959775267) (lf 1080966174076698682) (lf 3959775267) (lf 3959775267)) (node (lf 5436416071) (lf 8043744288718243676218) (lf 5436416071) (lf 5436416071)) (node (lf 8707908163813707907236) (lf 124808529952848) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10134659219) (lf 3391803) (lf 855785096081768496) (lf 10134659219)) (node (lf 7583703057) (lf 1035945571099918422) (lf 7583703057) (lf 7583703057)) (node (lf 16040730767) (lf 1144046255204073556) (lf 16040730767) (lf 16040730767)) (node (lf 1941675) (lf 1153011673955860492) (lf 1941675) (lf 1941675))) (node (node (lf 10404369013426299748362) (lf 3309929) (lf 1153040264479834172) (lf 10404369013426299748362)) (node (lf 105015777091763) (lf 837765193840148526) (lf 105015777091763) (lf 105015777091763)) (node (lf 65427317907479) (lf 124809334865934) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445818464107209818288) (lf 1153030365788028942) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013854883) (lf 1080959577006932014) (lf 12013854883) (lf 12013854883)) (node (lf 16980091061) (lf 9371972909123995729972) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1022425977802244128) (lf 16980353229) (lf 16980353229)) (node (lf 16577798329) (lf 8560009908611962896406) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1138823) (lf 1040507) (lf 990899680227917846) (lf 1138823)) (node (lf 25841275035683) (lf 1035926877187244037) (lf 25841275035683) (lf 25841275035683)) (node (lf 175925618933792) (lf 9371864823832450269238) (lf 175925618933792) (lf 175925618933792)) (node (lf 14967054497) (lf 1022413883576811558) (lf 14967054497) (lf 14967054497))) (node (node (lf 7453250302387237781643) (lf 3178773) (lf 999903581619077152) (lf 7453250302387237781643)) (node (lf 15906250917) (lf 1035940071326973957) (lf 15906250917) (lf 15906250917)) (node (lf 1663051) (lf 981896874993287244) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1022439174492110918) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1237015) (lf 3227975) (lf 1153030368069730352) (lf 1237015)) (node (lf 12282388643) (lf 1144034160575987717) (lf 12282388643) (lf 12282388643)) (node (lf 1712333) (lf 8855473103149164445786) (lf 1712333) (lf 1712333)) (node (lf 16175177933) (lf 1153030365653811212) (lf 16175177933) (lf 16175177933))) (node (node (lf 12684894357) (lf 3539315) (lf 17181671614) (lf 12684894357)) (node (lf 3825655861) (lf 8486484154289517969454) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 140754333892628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023651) (lf 7231916391796985692180) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1155205) (lf 9445872513900345000124) (lf 1153049058022850582) (lf 1155205)) (node (lf 8486322021408760414342) (lf 981884780365135877) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 8855419040162426601526) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153043565163249824) (lf 1022435874480783408) (lf 1153043565163249824) (lf 1153043565163249824))) (node (node (lf 783705509597364358) (lf 3227941) (lf 855775199671664676) (lf 783705509597364358)) (node (lf 26941189316623) (lf 119852807913477) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 9371927886321861476428) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 138003609256030) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3825410071) (lf 3408215) (lf 882809992917844024) (lf 3825410071)) (node (lf 93091568025198314593337364) (lf 1135033558861054054) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 1022395190134030348) (lf 6107619411) (lf 6107619411)) (node (lf 17114734831) (lf 1153003977508569102) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214813711) (lf 3473791) (lf 990910679236673616) (lf 2214813711)) (node (lf 32439015923739) (lf 7896044232040197341236) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 140754333909014) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 7969876226739257507860) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 598033) (lf 17249067261) (lf 882809990904578074) (lf 598033)) (node (lf 12416524455) (lf 918836587491065914) (lf 12416524455) (lf 12416524455)) (node (lf 12027736542807803314182) (lf 8412634134196832010298) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731139018789) (lf 104466221916220) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10805715085) (lf 3424565) (lf 1153018272770555942) (lf 10805715085)) (node (lf 105015105872015) (lf 138547525812308) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 1035947767908483156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 5682272791614206427148) (lf 909411) (lf 909411))) (node (node (lf 12416458905) (lf 3375461) (lf 140750240579644) (lf 12416458905)) (node (lf 9002839869819446395028) (lf 1144052852743716988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623764) (lf 140752723214348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13577312605488242360368) (lf 990888684574605326) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1319057) (lf 837765197128482862) (lf 1319057) (lf 1319057)) (node (lf 4094124085) (lf 1135006070466052148) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 140752723329050) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023639) (lf 8191048005539336503318) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1646737) (lf 3547567) (lf 990888685782564896) (lf 1646737)) (node (lf 1400995) (lf 1144016568860000314) (lf 1400995) (lf 1400995)) (node (lf 5973286981) (lf 9371909862027747311674) (lf 5973286981) (lf 5973286981)) (node (lf 65428391796839) (lf 124809469476958) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 10403111059) (lf 3522875) (lf 8560118009296671146032) (lf 10403111059)) (node (lf 16174686383) (lf 1135024762768031830) (lf 16174686383) (lf 16174686383)) (node (lf 16040648847) (lf 8855419057754612645974) (lf 16040648847) (lf 16040648847)) (node (lf 1958059) (lf 7969786150348663422988) (lf 1958059) (lf 1958059))) (node (node (lf 14698111115) (lf 3441003) (lf 1153043563014766652) (lf 14698111115)) (node (lf 105015777091735) (lf 9297996778346138517550) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748167) (lf 140754333843470) (lf 119311441748167) (lf 119311441748167)) (node (lf 958563) (lf 140752253468686) (lf 958563) (lf 958563))) (node (node (lf 55528894308389) (lf 1144009971924451374) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866543) (lf 9298239976024551850036) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523604059) (lf 1044959918857977888) (lf 8523604059) (lf 8523604059)) (node (lf 17248985273) (lf 8191102048734865047574) (lf 17248985273) (lf 17248985273)))))))
set_option maxRecDepth 524288 in
private def p41700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d3c0cb819b26a6204435e8d2b0e6e1f3c293884f09c626ec66189ad0942254447b85cb0f1e0f0a9a9cb3316623a1c41387070df620ac204840707620ecc1be82ff0eee1dcc17486d126a30374043534f905632344148d1b02e237829a6d1e908314d2e0b18086a6930bfc3a182eaa68f04fc0a6857aa68b47bc3db86db105d4d0e1e293370b954d061cd839301fe0554098528989624a2299fd31b0bc21c2c2a7854d05064cf613f8032a3ef0fb48fb533b864a0c8c961533990420c4c0b892190b8a4cde47f890f12b10dd63ec8374a66b04944a9857d2667268c4a051f18e6617ec3e891f0a663058c13480e9010d4cbe48788fea65b23a4995c98f12dd4ca62378696a64f26dc47a9325903e21243c483c0a64748b44d453218eb20bc4173528f90464a3a91dc82302e247ac1e186eb24754c7e3e78737108d4c7611c82e8a6371c043d585e086eb04941ba52eda5da489a98cc6a30eb14c5e2908506a62b129c26e5313892a021a8efc82b23be0f648f08323064a4b1a459c9a511654c4693c8066a3bf20ac384828b051a477a478c95b11e14c3e29f857aa61b1c7c3b848818e662202985c733108d4c264c086eca60f1cfc42b53058e4212c497153038e860b9a980c5e7107e1e642ed52ff8fca215a97ec81d0fa2212a962c82b0f5e0c8c19292c50bc54bee41585e90302177c2ee87090f5e0f6a43dc87b13554aae41084a10e324aaa97cc7b52481220641092ed1102489a970d2e11281253e396894ea5ef0a041f6894f816a0ad2440c94f108e22043be89a9105d4ae64dc894ea44f20842e385c50dc64ae20c2c82b030a12dc91392f6909b207c42652f790560a340c283d8a5eb11bc8ed52f3883a4bc64d589ad120d4bbe3a0925ea5db20744db89bb110221ec4d489510b8e171436d8781105d4bae07f8136a5d31edc2cec71925b9165e2ce87a10b2d4b9e39d92e5903e1f4c42452e38e821c2a970c9a313794b7e25984af00654b7640f882f25b74a7c96b52d988de1fa434f850d0a060b7c06e80bea5af207c3e7873710914b563258688a5a7194c3a3846f0fd21a7a968c4a7255920e638c87b710714b3e2008858a59b098412d8674a51b1c04042826104b64a32965c6530cae08f28f8d1f1108d25ee440897b0dd9478e37689a9137225ea4abc95723c648d243ec87d12ad4b264d68950a58f12dc962c4b500654b0e25684a900654b064239229a452254295fc09d0866041c01952bd8e5a0fb494852bba53626f295cc787108d4ade32a865700654ad64d88927931e249a959c759256326ac4d68988a55f479c4c352ad8e5a497a955c9bb10f625444db8881135220bc3c085c2a5531ccc953c81f10914a3637a84a7095e4a32952c3ed05614a8e328872724bd4a8605a82b2a53f4a0c4db529d91a64a6e4d1896c92fb25f437652998a1e1d7294bc2b7252b0384184527f909e49fc16252938dda25544c78980a52302d415b528f86260f02946c4510ced4a2e0ab812ea513151c2ed4847903e211a943c27305e60b12942c94f250726e44d45281931e235293fc8d5131e26fa93ec23b0e9208fa93dc0f7023949e64c28888a4ef0c843d8810307291a36029868d05a608f293ac04304b607bc10d436386fe0ee21acc3590f360d8a939c05304ba0b3c11d52718a8e177207dc0fd01f61ec2937c31707a549b609787ed026149ae18a8394a3b71fac8ed52698f461ebc2ca52678082056c04352598d22123c92c52658f8a0d72931d25f0e1620a40c3526184ba096c158525f90560a04385525d894e1c2a92bc27d24ad49660299258a4b7014c12f8086a4b308fc0188470a4af1d2417450bd80aa123c04350aba17a1d5485552558772494e3e28360a4a306240c68360a49f06740d18360a49b269c45e524b84b6014c0f7823ea4930b3c923c05304ba0902000c00f00060004033845d1106246e4d2891aa48b14b40435243903a48f42e383c3129e1e0c920c881247f26a441b523d903a23d447e888110fa26a44ab85c50b8e1e0436d8836a4771e3c2e4523985020adc0cc83d8a46f209439187c7107948d640f87d3109d48ce24c8086a46348c441b89a9110223d44ca83c10dd21e42918c6d90dba1e441e08999134623e2905c8290c0a482a917c74f0a1948b64dc88f4a457207c18987d30792480c424522990f626ea913c7af0bc547768ee85e2a44b26dc4dd888110f626a447b88330f064842911c39f0835488618b8360a43f1944339521d8fda1ec28f9c82923e5484e3e088250bde484a486c9c3083a21fe43f890ca437124c407521982e20f2290bc12503a148563e0882524271cac4215211906a1b741e0520f842a021a906c8290a8e183c905c4b10bb5482641485470c1e12c42f1520790560a041ec5205903e48128ffc81f23fe22044d491fb11ee21ec4dd9205909621343be86d7106147ee1e1878323f5480e4dd9201935a23da8ffc81f11ea26dc1e18789109547f618783c0a3f70f1436e8830a3f3207c4a78951110221ec4d489bb105e1b5c42351f785020f5a8fac31d081547ce25885470bc547c637689bb12fb26b44be51ef904214ec2e151ed885212243e18454a3d720840b883c4a3d324148f3c9b9136d47963e9884aa3c721f44e051e18bc21ebc1ec51df8bc247762a6854f0065476e329874904721a7a8ecc7e710b9) (q (ReplayFast.packedGroup 6 0x26e44af86630e2e48929c8c2471c614dce9b98066a71f019c9b980a8a71b00fc021826f04e64e0415b538b86720cec20b538980860114869538187da29e29afc03f00860a0440d535b89da1c2a912c52115593aee39f88589d4b1d0429387709cbb00fc02187731c6b1bfc1594e1d8e7a1a626b0c39d07fa10041d78a7913f6289c4118273061e0f7c20b83c114e348b448248918fbe16d440748378ca21f0c363867290370fb415b451d8e0e29c44488043007e147470e803f008a1c142708d6115591476448803f008a29c435e86a10a3a209c40d870510561c543da8e3509c220dc6b092dd154120de3da87150c9229fc5598ae307c2110441b93830cc538d6448803f008629c43838e1d8eda0aca6dfc98f12c935867588e97098235826cfc82710560b5420449dd8e6e1a12443c9a1110e019a4a3c51b26b6019a448c7950f3a4d7c53886d30df627743bb851d244a4d9435e87511d62380c448880d128e021c2dc815702ba367c9c08ea508ee00e46df80491cba052475880d30df61ddc17f8e3503c23aec70e8251067222f603388bd04013aee72e829b1d754e1e3da87150c920d7c1ae81fb07ba4e1633288312707258c4d189aea70311c401882ff1c6b209c3d4879d105608f41cb8e34928f0c0c4a34ebb882239ca4a3c8271056102474348919d621e543ce93651c06034c4098ebb0906052c28d8931125e26844d38947112216c42d78567270211c42148e97007a11042ab8d9f1d8a499c0d580db1ac235fc04580a4a7031c1437d8ea50ae236fc0aa808701b6141a9bfc155010d4df6167823ca6f70ecc04353659cde27a440948ab934a22aa732c5bd010d27a60af8e64932f26b44cb879093bb1474538935f0a6a1e743ca89dd10261db435e86d30cb2392475d89e9010e499c09c83b702be05541d98d9f1c0636fc01c80ef01a201249bd9365047e49d40188e1d08aa093c74b847f0aae22264448066a6f7209c4158e35880a3a1a4f4cebb1c921e9c3ce87070df60144027805300aa36fc6bf8e3505d23a942cd82bf0ae227a29bcd37702262514450c9a711414dde23f85b0a6eb019c05193739d9a22124eec76d101a27740738e5d26e639224eec80d0eda1b4c72e8e4913ba021c0b09373882a380a4eec6fb009e1c1c02982e900a21e743d483971cba39246df8d7f1c6a0d9c15f89dca6e314d4043536f8f9e1f5c62b536d861e0c4c5db48e79346239a9b5c7bd26d3268c4ccc9990f2123764d688dca6cf26844a3489b934a226a9b2c8270e0e1bec4159363880e0b9a9a9c7cf0e6e142428385f908b6213c95d8684a4f34cac47d52258e0a1bec7124ecd934e2242737c1611ccb03940434e25809e01542834a718a3a4d7c3d2879d0df61e543b987711022489413480e91c4a3994043925b00aa1a645388b429c4b3894732c043008a3b3470e865f1d2d389607487950f3a204413482f1244a021c92d86fb0f4a1e7434c80550f6a1c543ca8811073a206c4158a7114ea0f8420c92f1106129c67668e350d063a9228ed35f0f4a1e7437d87950a3a4d4c53886c70ee61dc433988110cea09a40748045010e496c712882b1ce60f941f08219140d389637d87a50f3a1a6402a882b168629ec71283df043228aa712ce6f1c4a1a0c7324a71a6be1bec93c8a7126c309a43698772a6bf1e7437d87950da21dc49abc497101d29c69a9851d0e0e1bec9ab877714e22cc4599808701c60ad2538c82b1ce639241f0841314e229bc701935981ce021a9abd3530a3a20ac9ab8e7307c229c45379358a6af4d4c5988b3326b149e69a9851d0f3a1e5440886d30da239cc72e8411081e380c724876d24f14d4e28e879d10561e549128e7326a6204c72e81610822380a9a9c6c7076e4d4c64683df17e94d4e1db86c7269f0f941f08bc2a44b1e743ca880f02c6204228ec51d244949e638286fb0eee4d5c07293608a3b1e543ce851d10221b44369881326a61bec72e9279269e1ddc9ab87050df64d7c9b0c087217a013c283535f8e0a1bec06d8ec50c2614229a7c76d082a392293cc7950f3a14742de8812a48f2c24583808699cf019c10188bda49a221228ec8bd0d7a1b449a9851d19ce39243b6935705fe0c1c14d8e1d048e38d492d83b3248d339e124824f1c6a38741a692748a3b22f440686bd0da24d4c9a7851d19cd489670181a71d89339e37d87771d76339c76281ad1b3e155c74b804509a61162673c3dd104e206c4158c6d19da339c91292d6911322240898985114933062d8806724f2252228ec51d035e3b1228ed353117a1db49ab880d1d763ac424182f10d7a1b441ce934f07ba206c38287511ac200dc0678cc108b212e4271935f0f6e1154419842913563a944d6804d120e10840a580670a3a4d6e9ad8886a6bf12e49af81a71c054d7e241814b0b6214749aec94726b726844985359860e021a660cd611d62209c38284e11d2e13046608cc5269a4b5a9abceb10e0a011401f84e11d2e35842608a9c917b1e7437d87950ea21dcc3b8880f04d203a424b81631d9a0a8414d8d611c3a00dc12993570d6e25c44d388bd0412080c19481e3077238d41be8e86a6af11ec2408ea51d2e01540228086917f268445f5355966a2cdc04353538f4a1bec3ca86c70ee60a6c33a534f87ba20a4413881b0f3a1c1441587951a66346c64685ff02e2) (ReplayFast.packedGroup 6 0x9cc32f928f24f21a1a870d0e10fb63c2a83bc041008641dc50050e18082010c51790778f8a48927e6c7e111a623567858a2e8ec7105c022883700d2006c03b88d5047623d43b18fcd20ed434e8f4841aa0ef211403a832900ee0ee420287b907ca3f0c1cf91489f9b01d4194807707720f943dc8fc3073e0fb489e4fc39482290c38a857e8ec701a403b801b11aa08ec47a807506520ee428e935f1f3a295c20289fd0ec62d1a7cec7db08063aea4e9c273251d20ce40e883292cb09cc8fe48f58d7a1f7470e48d58652105c40e8045106e1f844b289d326be23d44f78a6f269e235247ac1d7082e1c543dc881d007e010c1f2857f106226a44d589b9135a23d4483841d05e20acc4c0826f23fa29ca4e9c51d0fc23c2c0228837166a14743f08f0b13a50a46148870a93a7105c1f2935f13a525963f08417103a011441b851d12ca27bc1f28f0b166a23549af8a6e91ab1cec022883704e60c3c1e088fb11fe263c48788d513864b5c59486bd1c3a260472ec21d05e20b126fac7410a4e1dda4c0c6bd0e7a1dca4b2c417130237d438a86490f722074020803f006a010c022875107ca15fc83b90d31f3a3bdc4188143019626c44d5898f135a259448386650d42120472e82f108320e9435a897312ee26844ad88931116028c00180669beb147420b898126be1f841f289d3260e0f9438a86490f7220746fa86a1270937d66fa873f1cba1dc414884eb0e153efe29f85fb0b893ef61398fb590624a0c9934d618bf6211a4c0c4170e2a1ee440e89810d7a3ed44fa83e526be35845394fb5882e1c543f087b90a3a0f942bf935f13a63c2e30693069c6b0ce420c4df5808200fc00c8017037606c42e7818693a71c543dc881d14fe35844fe4981882e274c32f8e5d05e21c5402083e50f7220744c08fcc9ac309cc18783c1248223d24e9ce5d05e21c54020804507ca1ee440e8fc3130320c419c8661936a21fc20c457f903a4b6c41844bf8aae4de225dc57f0f61105e8c284171d4a1af459f86a1008a20dc59886490cc2289c4fd87390e021c0c350803f0086011415982b70eda0f742708aad27021c5c3de8649104609cc18783c111ea23ec4dc898f12be260433186ed097e12ec6aa4417a30a105a4b6c3270f61234e3e28e34919f208c13983c0882f233c20b8045106e2cc475286a113f6192435e8b3f0cc2289c3de803f00864d7c53c882304e60c3c1ef83c111ea26e44af86650e2e2ab446982b305721c240d384e491a70114752803f00861db427084e70e12069c15b476384460e7c8704417808a20dc59886491d4a1a8435e8b3f082e19864fd87390f8a38d452887d704461a1c4b5896d135a268c47b88d321e1105e4fd8ea50d7a2cfc39c86a1008a20dc5988649144e105c52887d704461a1c99690e2882f011441b8b31144e1ef44fd8ea5119e1a84324803f00864d7c53c882304e60c3c1ef83c111ea26e44af841705660ae438481a709ca2ab438b8df50cc5105e28e89fb14f2208c1398a2707be0c3c1e088fb131e260446a88f5137224140228837166207fc3de8ea50d7a2cfc39c807700d2006c11e88cf03ae1a84324803f05e21d8c3b6938b058e105c1ce83a713a63ed43308f0a93a727ec53c882304e6289c1ef830f078223d44dc895f008a20dc59887bd1d4a1a8432489d3008200fc01a88011ac2198c7df8ed91f7a1c5c24180c3271d233e8c288cea44b0c5c1f58360a30b00fc02182ff04fa0aca467c8cf1ac24e22878d39913f600fc02182f1058a09bc13982b707d229e2871c30d073e0dba7c8c6ff0eed3c2e376849f09c21c2c5568291097e12ec7854f13a50223ea6fac44115b5233e4678d61808a20dc5988adb08822ab44ccc045007e14849ca48cf8a3a01dc0348ea50d7a006c11e8b3f008a20dc59888cf21c643c44cc87410eed26664fd82f11ac238d44cc87bd144d3586022922514a126663508649008201143f08e35144e07fc7da8f131f2237d484c8d6127160ccc1bb8b5f12121ec43e789a30a6e26627dace350fc2204c5138649007e01147da830b063a29e4411827307be0f049cf88f49f6b01d400c80690f620e5c2c081309e2738d43f089d3101a3c4c1bb938d0f613c4e0628041007e00d402291831f6a3c4c8c281430116028c2419372a71b01d403b83630032007402281c70386408430286090aa143c6871807700d23a9435e801b047a27ec59f8045106e2cc4878822314a238d451387bd2719438e03b80691d4a1af400d823d13f62cfc3c9879b0f661f144018801144e438c1cb938d00ea0064034813127271824321538d9d4a1a8402288371662192401f80430eda4e4a467c8cf15b5489611190f09c6b0104021938c919f3a9435e86a1008a20dc59887bb244a233c01f80431c6a1dda9c6c315272d233e1788b3f13f61ce401f8045119e4e72871c32900ea011403b8a510772088c1cf90e2919f1eec32487170cc6257c4dc88cf27194e8629b8562a73f26e44af86630e2e4e765569395894e13829c6d38d058d489675286a1008a20dc598876d272a48949cc539b9372233a9ccc041007e010c15982b904de0a041ee8a7910464a3c1e08a5106160c3c5139397875e0d7a912c64924494e56752876d0d42011441b8b310c9200fc02187c5144e4e4e15982b904de0a041ee8a7910460c3c1e0922591ea))) (q (ReplayFast.packedGroup 6 0x253648189789267240c4a64921920624ca489c903124109ee4ad827a9223256c4bb48d992b62362464c95b1191230e4ad88c290eb269c43a4873934a21ca462c9a511891e464cf8790919b26743c848b993361e42458c9950f211bb64c186ec911b25fc37644279226109a445c911084d09ee466827a83db22e40f6414f9162053a033c88d00cd221644580669107221403348799106019a00ac879002921de43b801490eb21d400a531b88821c5c3dd84cb01420adc0fd866891ff23fc48793079386211a97fc5ff02e20f0c3c7881f078a1bac3c486e5108e25464dd89ad12a2172a1e0c82307810f2641183c88787208c1e143c790460f1a417c81d105d20d640e88348b8f20842e345cb9042172a2e1c8210b85171641085c48b9320842e446658c921992333c6490ccd19a63248668a1c31c84870528b80a24a2a46ac82711a938763298e1ca507148494150f18e3e43c297bc72d25ed1476412851ca3ef20ac8fb528990524a22975c27d26914b364139306a597209c97f526d80a249b2346c25d0d1949f6029927ca51b1944966527b808249ea938c05125d549be4149270a4b320ac93751fd84c2496211dc053047508f6029823c847f014c11f424380a6090a238c05508e1216e413885a90b3209c42c4857904e215a42ec82710b9476641391d88483014c12045df9052177a2eec8290bb90f6e41583da8bc720a42f145db9052176a2f0c8290bc120fe412883e83f3195c0fc44358caa10d234fc6530d3d04c6028813082670144099413780a204da09ac051026902fe02780be823b010408e412f80a204ba33ac6510ce919e632886788d3b194c34e469b8ca61a6a34cc6530d311a5e32986968437010c10d4453808a114a228c04508a1115e022845688ab011422a4459808a11621e9c82b07a50f5641583d487af20ac1eb43d990560f6233bc6510ced19ee328867a908720944214841904a210241ec825107920ee412883aa3db20749cc5185808647f241bc71b106d292e3909184948f20a498d49b780a64b2a4a0c04523d91a26629868912821bcc37793bc92df18349da93b90a0525066268c35103a2dbc62a928d136e26e44d4870d103a1c9c62387b5105d1a266268c350faa314c09a86890e96315430092d7137a268c4a0896f0d42205c2d093c10e964f1409a8c4d186a1d2c4b782571496291c205901d232a04849e34689989a314c34493bf026a30d44b7cb6f18aa192c3ea92d7137e263c4b793a704421ce434293bb14924f0c62386cf010e03045258a47081640748ca812101314f0e38a87b525b94eee20591a4a51b1804427507b8e32306a344cc5314924f0c34490df1c92391c120924b048607d486380310e164a342538c4708a6197c88d46898d421a2403e824121ce105483d93bb27911a266268c350faa2dbc39c864b103a4efc62a8601109e26fc4c7896f0d12116c9e48243005202fc28384b1094e30fc9558c1aa793102c876487390e600529e3c0d501314f0e9e18c52a78b102c88953c38d42205c2d08c4d0d0630d43ea8b6f103a4efc62a8601109e26f44d18941278315e429c8c28a77f209c9dec7db0c1a215a9ddc817104e1f6c30f8856a77302fc0158470813311dc4a34097817e025c04c870aa76f019c08888a111094ed62858509085e11c29d9c4710caa10c43d853b18f6204249d553af8e060a3414587b1275b15242a58032a7571c0c9d544bf828e00f425f53ab8e02027c95b53a9a12e44f420a910aa74f1cdc34353a584fa037407182e924960aca9d1c7970f3e203a9cfc04f00a60ba247ac653047223d297cc7c30ca219d4408826525f14e763e186c7101d4e66410881f1a514ca63ef87410ca61af4994539780aa165a427c7390f9e213a9c6c6570e06086c159538b8c92192c69550e1860e43829c4d155082a42ea9c2c7cf0fa2343a920c3b3248147468e890d50cbe46ba9bcc3b302560e5a339c7c3243619ca93cc12b24f120663ef85990f32204a40bc8170f2620629a7c6451ccb16ec732532782ae055440952f9901e20440b183b8a5b716f432152838e82129c28452798b72165a920c3b1010d48fe3f086d3076220428fec06f0046086a8f4c05100a60e6a878c74121d714843bb50e18e8214ac3bb4fbda3ce257a7dac64b0e721f5c11186869f3b20747da4f0ba53a0b1275dc7b50e2a207491f49ab8f6a1c54418c81d106123de32988f491ab1f6c75d4069a30a01a220bd0cd1f660ce489e4069882e011441b851d00d24d7c47b879f11aa100c74248d591a63ef446a48f7882e1ee4034879f0ca6011441b851d07ca23dc4f789f50e2a15fc78589fc91ef01a43818043007e4d7c20b83e505660bc43dc881d008a20dc0208d9d1c360ce420c8907135a26ac47b883112ca1c5453748498082010c6c58e0b0672392a3b1c03f00860ada034c417008a20dc28e87631f3a4d7c4228069003601dc7de88d30476101447a90ed109227bc4ef89f50e2a1ed47e1c3e10afd212642483e114e6088c51a48498e7620747e187d30446212459489b70e2a4be27dec81d1436275c50287150f6a1cec1f08fbca17f0fa402080431f9b1f149104fc394821ed47e14f9da1c201a403b801b1f9a08ec47a8045106e3e740348077003608ec021804514ae27f459a8b47080a29fc32487390fae088c87590bf07c2) (q (ReplayFast.packedGroup 6 0x203a984c9bb10f649fc61f928927b641ea93fc9bb10f64b2498451f3a68a4e1c9a2832f0fbe16d493f8c550bfe30fc2a391f30b324ffe07f93fd82aa04ba9fdd37d268b17e462686090c1a315498f93450c0a30fa9fcc3ed080d4d164dd92c918aa30d49f689bb0bf24d12605c26d0da92ed61ee83e507c22ed46058181062e481a9fbc7c127d14fd61f583d8a7cb09a41dc5349910a232411252db850e0f4a857d3ef0b8d23fe47f92fea0f30c3c1e14689a0f21a0c857432f865e4d2496d8689270f4e1c61a5389a71244c296dcc4d065e4d243448c350faa02042de937d102e473c62a86a10daa1cdc98f93e5137e314c99586850ae240f40a992db0c7e147c60d92ab0bd230fa4b7c71712dd4ee69dc9238a7e708641ad53f1a59248e29a4c609186a17e4626860d18aa4c7c19780810b7a205c36a93e52692314a9f7d28510614f9639b87d525824a429efc5f30c894f7622091b293474b2443d89a2a79310dc2208c470e46487a99fc127115621e2526c7c7243d1a263ef80810b72205c99f8812865f31345268a490d124f7c9f08c55065e30d4300931f0e9e4f9461f84b1185214e49ee845b0a064f242948086a7cb4c7c4dd92c90a7e4f7422d8c2924724f9283dc5e520f620ba40cc27d0e150cbe9ef832f10314f7e3028689189a30fc3068c550c124f7c61a52918f8e1c8c94853df8bf24c7c4dd92c90f9e192c9ef93ed98a61f049f5c97702e2302c1f893e98bea20fa9f3c72910754f7e4dd887b259226f42fc93df1851206661f85b5103204bc07f91f2a7cb306c9f1c51f094e140a9f0c74d12d71f6c42b432f9042313432593530fbe16d462a8c29102e4e6440987cf0a761a8422d87b30f8a1f043e18983176a314c623896b0e2a258443d832f132d4f7e29f881d0f6e4da418591ef12ee1b6c0b381711062302c1ee827d07b14f763ea89bf137a4cac99989830af21a842d08816865f19941978830a7b71edc61453d98e9a4b2a9ebc65104fa4f56393870aa7a7198c2ad92cf9276259a427c719105d17ae39485eb10751a26344884f0bf24f4c62a86010bfe30d461f84b10fbe4b3a9e9c5f9268249fc3d08c350bfa30fc974c4b125d14f4662a927f18694f3e38c93c7274f4a1441752cf8a8e176c2f18627274d49fe3a592ca96df17dc3948840909f1a245b78c4d26f23154427927f259d4f2628f8c1b09624f246148459188e4f3622091b4a4ff147c60d89bb2592181493f53cb8f6e1f3c8fc92dd0db647ba9e4c7c30d9e204440b87a10c4e176a9e3c53f278b12842e153c18bca176a9dfc74b0c1a215a974c5e90bb51a26344935325d14ef63e08810a77709ac36a53b98ab624dc4a953b58a8e178c3d8859f020a4a2a9a9c7e50c164d02974c689189a31549a985f90bfe30fc25885470bb6179c2f28c2918a64ba460d53a78b324e9607f812ea733165c2ca854b025d4d4e3448b6f18aa313442789bf1b7e4d4c61487df0e1a4e6462987c10e461ca46238c1b0f76110440886a10cc54e6638687b725b94e3e30185470bb54d4e5b78c55189a213c4dd92c9271e4d4c629538f8f824a429a9c7df26a61f0c9c6c5b510254d4e62a8c4d2786311a99fc7c30da94b663dd896f8882198a344d35318a64cfc344896f26a6314c6268b6f18aa213c4dd92c925b125be61a8a4d0bf218042fe8c55187e1d2c9da84b101b625ba9a9cc3526a617e49c3c60118aa4df63ed9340a6a74d4c9bcc74b277d4d4e5b78c55189a213c4dd9345259d4d264dd934590f64b243028c3f2613268c61445058dfa1412344ca4d0d124cfc9845343885211c299fc7c10fb64cfc40953418e96215a99fc72b10761d2c3098856a6132dbc62a8c350c02313442789bb2592293434492d98f821cac96c530190e621e296ccc55186a1804948d29110754b3e20591a2a52317c42f38c1b24ff30a461f9239894247ba90cc81f26a548463a392d88133013404c51fb806e4e3a8f8c81d270d4796414933ea3c3208c9a151dd903e47c27dfc81f24fd27a6415923893bb207491849b9903a484204bc04f012d26b617e93a4934f19449c649a5a3d24d024d1c81d2689268641491dc933f20748fd46738ca219ca4cec8292601266e41591e0932b208c90c498f8c964e9a427c81f109d26363ef9378930b209c9674965904625924c1c64b13b925fe029937c92f309a44f44977903e3efa1b1c15506c525d6396929092e7207c8f243c590460f12331c6490cc5044601c81108d0b192c34242078076081a101c03b0405081601d8204840300ec1004445807a1112221c03d0885111e01e8446814f00dc05340a3806e028a052c037014902a601b80a8824f012409341158072045205cc0470171089e0258226844b012c11241178072045a224c03d0891082601d82088453012c11441138072044a22fc04d08bd1186026846088bb013422e4463809a118a425c81f10951a1e325868692c326b44b048b1937222c2445c9b9111500564c28014922f261448b48c1930a230244ac985112925764c2897490ef268443b491f934225ca48ac9a11229228e4d088a2921f268448f48eb921e23aa471c90f11c522de48788b69277257449d492992ba24a245ac95d1169258e4c79308884f263c21341ed931e07b24adc98f1319237e4d188de926f268c49b49199346258a481c9031231) (ReplayFast.packedGroup 6 0xfc49fb544ba91a519ca258c9702e21834a578d3aa93f1f84a4f548f88220dc2a33d48d28ce52343068d3b291e0cbc43e89c128fe52ac5d5547f863a0feca3f549d84720e6aa47d48d28ce1f4ca10548da91a512c4ac887d265e26cc30694b91932523c3c1923d82e248f2a47c3e1293a47aaa46d4cd291e0c742f9948d25db52e443e94c525d9533e38c8834a91f0cbca4787d32772212c95585f319495336422948ea99703fc09854c9a98a1712a63c31d07fa52eaa62c1671869530e14083daa9830e7c1868370a8ff0a1ca3f92daa8f305c4a3c54bf875e52a2a5ec31d29770a041f683d2a97327044d9884d10961b5c3be882e933f05c44cf54b7824a0dc291ec3e12479267e1f0899ea96b09cc8f5547987c251e2a59c31d0f6150662d09418a93f1f14a4f54af92b221f499789c1295d3efe39d8fbea9631d1c3f4846f0d2d51b637583c8a8971824a2585c50b8605c4250946ca8cf519c3048d10a95f213442586e50f120f22a56c3e312c952ae39d884ca9530c5493254a78f6e20caa52c7c9107926163f3874d1309528e18f823ca94309cc4ca549f875e204aa4ec6dd1061526e18a83af06b5526613e82b485d709f417554978f961ec2a4ac0cb0151524e0b883c6a92314ec2e2548f8c1a17cca46ccf7287e3332a45c4410cd1522610c8360a8b30fac18b93ed28b1521e10c89e8a90b0fac92c545987d65162a41c317275e4962911c3e5244552061f682810e5a497c3d683d8a8ff066c1ed533986264ce2a3ed2df0e154fce3e593f2a8f720bc94f884aa8f30c4c91e5477a75e0f62a3ac4a7285f1d1ca1754178f86505aa39c6e70b8551c63ed885aa8df0244019546d8be6318aa35c6710da951a63ee869ea8cf14fc2e184a10be6332aa32c73728b626f491a54638e324fbaa30c151025d4ce64ac887d265e27044ca86e52469255e0b893390b8a1b944ab545f843219d2a2ed2bb1f694cb6996836ea8b7192c3eb9368a8b30c5c1ea54578d421a62a2ac7b91065514e17892f686eb0c4c1ba5451844643b2a27c11b010d513638482b4a89714fc29d8cd6a61f04943ec930ea88b0c4c1e1523da47a0f0aa21c1570269509e0e988b712b12ed612f8240865f2ed4436832ea5134a142e34c4d8ae246e261fc21912e9306e18b835c976b306c5da879925d22ed41978c3f10ce31542ff9426986b0fb49034bb59852314c60d8c4d2886512c62a8bb50c0251125dacc1b289631549448c350f6e2ed4419929f25f9512e433832ea8930aa4385544782a604baa22d2891869510e2f48c4ca8832284441541b843247e6393867a989b30a4629832f187e14ec4338c550bfe47e43e7941b189950fe3db884f250a48e2a1ec49f284550ee0c091de9837181460d54398956508aa1ac72b286950de3a7870aa86b0fe442154338a72156aa18c28107a550a625585ed0bc14fe618b87b0a7db0f64143840aa7d71cb498a4c1b865e30fc4338c550c42185c2fc886d18a64fac60d92ab25fa182461a53eb894e508a9e4c9bb10f620ba96cc7150f6a20ba41fc28124b10cbe19793eb2852315441f87930f324b642ff8601187e30d43a384b1251211bc2ca86270a054b669f592d9187e17a48e952d9a7d620fc1979429284e315241fc32f27d650a462a92d9107d4f0610782b0a77314ec8fc483f865e4fac9dc8c3f285220fc6298bb523464fe48bf53b9907e314c19793eb28523154a0d8c28a76b12ac9e052d98bfe180461f8c3510524ed241fd3e718360cbc9f594290fba4fb496c8c3f0bce20fc41d8723188e1164614844107e2101c8c452d98e8e30a43ee93e7183614ec91c895512a636fc99992d9101e4f2434b85a10b6a116c9dc8c350efa15e2a0bc7dd282d50be2378502a85b1d1c3cc879308de1a5c4008594a76b1fa49da52d98d764b6438b8c46a8371f7429d91f928361f446238c350d7611bca0653b58962194c2a3846f276a1652a15c42d08a150a63f1874510ad4fae2fc93eb0c1a181462a8c3f284f1f043e18c2918a6506c62354258fa2212aa11c72d016a138a9f5c5f90c1a31543028c3f0c1230d4614853f0fa247e462993eb284321f44e0884aa83b1efc9b451f98f6e268c8fc85c313765072970d2e10af5507e8f385c3283b1b8c423541b8f7614ec4d18715137620bc4d492b90b861b8c42652d98d421aec96c8c46a8331a8440754178d76503634b869d0dde1d24946940d0475505694f8830a82726a48f3884ca8231d2434b540f927626caa06c1ef0ce9502e187940987c6501e4189405a6460f0a9f3c5f127cd4fb62dd86c3101d4f460de901ca79b17d441d534584c208ea93fc15b07710cbe93f832f0a464d142dd93cc9f97155c7e553cd8bd218ea93fd345187e4f4461f9345189a4f3461a937d18aa4c7c4dd927f25924fb29e6d345279a0cbaa01d2c90b854f462fe85ff27a1500640793fb8f8a0ee29edc7b7109d4f3604187df0b6e4e1e2329398a613110c4818066a5231234247880ea3e7025c28346738d9a19ca466c87d119929363918a4ca0f711049dc45eb812a02fa197d345189a47cc1978c3527f6315498f89bb259241ec62987c12522311c9f58c3f0bd630a422c93cd183541ee626931f137621ec93f8c3f18521edc83d91d2865f47cc9a2832f189a1f7c2da937d18aa4c7c4dd92c92612314c3e092911816)))) (q (q (ReplayFast.packedGroup 6 0x2522099c38700963d740268f7723fa3e0c50e8f7b1592020c0428133005a03dc349823e959328747bd804d1eee012c7ae91fd1f0604dc1c3804d1eee00bc01680f708e21a4e796804d1eee012c7ae86930f261f144a087c32bfa3dd47ad85570cbe2b2250ec04d1eee012c7ae91fd1f060e1c0ab813301ee1f144a088050f863cb47ba8f6524ea1a567ad83390cbe28721c3c04b1eba01347bb8d7f1afa49dc0ab8587091a0e1c099802f2b0a1a54238438780a20e3c1c3838310221a449d956038962142293bd6031eb2054c0258f5d009a3ddc6bf8d7d24ee581c34a9585025d581e0258f5d009a3ddc6bf8d7d288e00bc0168101047e164c0428470a4ef580c7ac815300963d740268f771afe35f41c4838f070e0e0c93b859302610b4e1698308ac07012c7ae804d1eee35fc6be96070b26580cb0483891ee558260268f771afa581c6bf804b1eba1a54ac281370b2716342c987b0ac0f012c7ae9607009a3ddc1c381f72bfe08fab03c25d04be58167b084151ec9580e0258f5d009a3ddcb0291fd2c06055440b5605871e0e0c4095603826647f401688172c03097c11f55ff8d221a54407553ba4da54ec097527b82a249eaafec21b24ea099c34c55fb8f461e6c90f8429281957e6191828b07a54d1634f93450d2d57de33d8267243d57d6392844f0cf557ce39682b6abe3038407484e0abdf1fcc3ff87b0abdb03642f555eb895617942ef52c58f5e4b12af4c70905160a344d055e78a7e172aaf2c125206956de22095b6abc71cf435e8770abc31f841ca5463a8c64f1a3bdd415108d1de63bd86ef0ef1577e38f852f0ee157760a98130abb74a142e455d9861a1f6445855d788de52c4ae7859f0d3e4a2c130802d047555c61299570abab055409a55d39362256c3ab52c58bc612dc96255d18a8e1652ae7c46f0fd216526b0c7d11ac157362ea91dea9671f84a5955cb8e4e0ad27e5d1b51f96473aa59c82b2965572699789c3254d49be301926e90c3218441e55c78c064ed2ae2c31b01f60d82ae1d2a72b831b941e055bf863a0f4aadec73f259556eea15845108521652adccdbf12a956de33184c32b6b24a44b3521b88b2125490d46078c0e215aad9c49508b156c624a8452ab5f05c4a6a4a7194e21062ad6c8270fce56ae18a87b0ab531a841788758ab4f1fac3d855a583de08eaad1c51f2629568610c8727056125864b08988ab3f479c953559d863604641ae559b85720ad41078283006556663518662ab2f1e8440a4c3f850230faacac7e1075e49aaac9c7b92b230f8c418558fa55e211aac6c1fb0561517e393945ea90720aca41558b8f6e20baac4c6d300d2021a3fac8010fea1ec2ac3c3390401561608181010f61560e253874f2ad1560614282350e920b9aabfc02d005203640a980bf046604baabbd57710f155060ab9540aafb1bbc37e84e0aaf751a436a44e789ce1bd426f557986320c7c1dc491386460a2c1ec48cb819600dc0a18117114a225498880030149089e341822708c6244c465525d88aa1144392925caaef231411282bb017d19ae01b80cf10f1135633584d508a555d60658037009203bc44455738dee1c24271450b86a20472282c5050a15409e0268049204d236644288d905f155c6025803b03c6558c11388c5117621e43568202aadf110c481c9031131500624c8497010a020ca0054d38102534aab6c30904d209ac40b54398bda50e2ab5c6ef0dfa138aab4c72d1031559e48188a8aacb068c15951d78eaa475aab1c03b0d521a8c6735561835a557e0d582b6a5671c44959555d88f6221aaadc08506114bc691192f12ab31c443dc955787ca20c2aaac3152a49554e3f5874904721a62aa8c6f50e120ac2aa7c72b07331f24421439187321e8c1c8554d894e138aaa5c72d09c9552608287b0aa8f07cc10d48c38cde086a453c06300be019410088c3114e225caa2c1112a87002c05155418b0e04c2a9fc7c30ce954f61c2837b0f6154ee1c387b0aa73230c44b5537917e224c05155358ce21152a99c0f1022554c621493430d76115205cc08b01714c968f3922d264954be3d6879f072d1e163c2878d2a5b4a9ca95d203078154a6131821aa5674acc41754eba5be53aaa93c30d073e0cf2a92c7e107254c4e0229312aa47120c0698946aa4319c422c551f81761022a8ec4a72a3717cca11551998f20f8468755178a7e14e467155158dae4a9aa89d3830cc514663c483c08a2b145402f8518aa231cec1398f9caa1f120c756550d9d3638bc3418eb6aa17036c16a8d9f012d54264618884aa0f0dfc09a5505910a244435b55038a7e14e46725501a75a1662a7fc7cf25ae4aec4c154fd821200caa7dc273058d53e604880bea68712249a154f783c60802a7acd9b06763862a79c045007e1382a25c5e9289553c618b8c34a43b20ac18e921ca9a30c74a6854ef82a604d2a74c747046e1a7aa25d44b29d217d469254e9a896183469385f319c232ec3db871928f61f44a7454ed8222228445654eb8e8e1c2aa74c60919fd539e0e48f50a9cb237c19f54e3861a516aa5ed4bd065d53861439484a9bf094c98854dd8a7215eaa6dc7172915536605194d7912a2292a6ac30f07be0f0aa69c07b0611512e2fa944aa9a30fec14383daa99b10c42a8548d8942132a2d6d3110b59519e09287d9298116b64a485aca7ef) (q (ReplayFast.packedGroup 6 0x57d4141827f00660c6c08c8360ae570fe42f78694a94b0fd4a525729ad6a1a5a9fbc86b27ed5c9e99b83c6ae4b1b5c36e952cae471fac34f57218d7652c2b67c6c7070d4d2e134934a9207265c472836e8b570df493945a788a25b3c22a40638b4e018c2d54449819e1304224890301515c7e3a785eaae3b01240a088868407093432f81e304055c6e042807f0e9e5c663a08308888b019402e80a912061112b8bc6f50a115c562da8596ae271d3c2835521892a5482b88c67104355c3e0a68886922b1c843ba44438ad616ba004c03d122a221c0048442ae1b036c2f5570b9d9a5b42b84c2dd0e155c1e0128450ae0b1bbc37f82b0ae07011407184d7010e0094229523384d648cab80c31900655bfe07181ba830726840c18032adfb1c6425084c2a6b3054c9ac52cd90ca4b329fcc82b27f10e662fb8398adf730d492f96f982fa05e495b52838e3e129c94182cd2def036c04b56f5a5621d72b79c2f30eb10bb63cc87a110250b9617686ff05c95bc639a82c6addf192c398897aaddb1aecaa946958e461a52b72c1532dca04c42a785daadd708440fc44df89be138c3928916add326c46df8668adcf0c7496d55998e1e5662b72c1532dc759dca6585e0adc31c44ac956df84e648aa936d26d2cee1ec2b6ec58f02615b6e0aa837f025d5b6622896b50856140ab6bcecd2d65089e05f82bb044d5b5648886b2ada75a5c2385549820e5522b68c08b01860292b67c7250ce95b360f18224ad97125c04356c9891a021a44cc8992d8f248428b56c5a62225242d756c3897202923f8c7fd0fe25612b45c4b908a10ae624d968a855f0abc37b82b8852f0a5c38556c192361172b45c1612d15569e016823b047a0c84ad3468f8d1e08fab5fc8a9126616c2b5ec691047d5aee24a8454ad73123c23856b780b2086a337c7c50cdd525e18a9496ad6b10a42448450ad1f033cb4756b3811a0292b58c47708b95abe1368086ad5b097c1dc56ab8d8e1c6c3b956a9ab0a04c246ac86511a95a9e07b813087030e041bb87b0ad4b099c85e485b8fce216aaaec04d2ab9006600c8021010d5a8e0f98326ad43005c00f808686a70d4c1a387b0aa8b3b34aa2569f8856114ab4ec34704350d5608e834906aa1ec2b4dc5291cc95a669a196978e8e1a62b4ac5832d1954d624a9534ad270e24939488980722222b48c039028e120c444445f884a1a0c22f568f89820292b11c7212c455a360ab94caad1700fc06f8086ad131d2c42e56878e9e53e2b42c3df12c94bceaac83e525e55a0e3e9839f269a4a9aaa7c3f52a9d5a06216845689f31c6c75242d989f213fc38542cd859a0b643855539814e54e4a7b567f81e20ce4088466f8cde49d2b3ec1570b0604c2b3dc031005a1154041811cacf300c410d4ac99592044ab3bc58b020604c2b3ac0ff251559ce11e8029017d081612381e3040948ce0749232a4c349844bf8395047d38e6b388e39082a392ab38c411082638dab37c4111c9959b604a92b6accb1c0cb32566b875e581ab34c05100a654ba6c2cd851c12392c19d8d88accf03146ba5665856e593415a56639b06051c6fd566187f21cac3cb886d1079597e26080cf0151597619b81450221592e08492b6ac8f591c749847d1d594e46b2593911c31596e19d94f6acb3052c0a18d94acaf0e0c11f5655914a044ab29c0d729f15946065964f811a028ab26c6510cae54a26c2d64d1b160cd46c2564d866e0ce4705564b84a609347025509aa120822b24c03d00763842b23c48509023a2a480c1e31179228e4518900ac8b58fc44156438196034c6aa5641910e220c449954591425512b1fc8a1022d58f626d8456ac7700e401e8d8eac73036c16a8308ac6f1be43808502ac6b0d44b0356198eaa5862718d6351c8a0924718563584ae093470f4d918eda302a6c0cd910ae23602b19c0f1097d58c66c685571ce9581e32886572c0d58be7298e4f0982353ab16c04d009236c2b15c79f0f56166c2778598ac53194432b826704354f4e38b844127a5589e74a85571d7158966f985571bf5588e1838776ac43194432a8454ac3f01cc03e80e301d2269ab0ec6510ca6302c9dd927692232444442561b81c61ddab0cc2bf11b1585e90083c0ac2b134cb09c49108a5584670c8d9b06723962b07c6510ca633b467b86a319e558364dd92010785582e328865300e201bc36a4e579cb210547224e419bfa395c20a8e40ac1349d417353578f3e1e5c24c9356a5231e7c3cb9290ac0f099410d55fd8f7a197c19e545f9bd2378c19c8d82a4ef380472d84151c8d3a7e74f8eb50ae236e28fec26d077135fe32886531afb020c04086d4943b256499783c294230fe434ac7c710851a4e0bf817b00650e1e3e5945e80af012402b8f3e826707dc1934115a4ea0166393921e80af0e1c3e2804b1eba015c1c18f65070e01347bb927b1e5a01647bd89410f8620047ba92750d2a3e0a02cd27b1e5a012c7ae805707063d941c381150aae01647ba411580963d7450883391eb61f0c93a4059870e01344a08f7680af0e1c0268f7700ae25047ba4057943a3cb40268f770266161c7bd8567070e012c7ae855700ae2844349865924ea3d6c32f83391f06200c7b240578aae159c002805700b20ca408a8ac9915224cc2d44a1d870e1f1493d491788521152349c00900ae01642d48447122e) (ReplayFast.packedGroup 6 0x24944958919126e21fc3348563067610627d4c7270cf654fc15886cf29a64c4a1b4c3ed10da34ec5b18b5f1056477c0b3975502f205f48f68d29256e3ea418b87c5107e547466787132f8248841ad81910fe60ebc40483552db60abc62b840b070e5a0416783691a655f060fd82192f893ea643683ed16c62d7cbaa8d290a76477c0bc816718061efca8e8ccf2bca254c49b88df1f52042c0c4811d0ac6056cbe0843708825b9c6998c570e4e1f0c33d839f061a07ec1a04fa982ce57944ac887f12a624dc4aa895b124e128469d87130a760a047d481d703165f0c20f82f1056a0abc39381fb2f8b407c69957c38e261efc1cf8c572dce2ebc17987350eba107419b856309823b727d4cd3b0e262d8c5af81bb014202c42658437088234cc39387c3243e57dc40388090d9a3ea4043839f2f825b9c62b57c19a762ebca6982f32f77441487d841120fd407e3dd8441203e579629d97baa3bf0fb44368b6316be0a04415891307b2477c3d187ad0f5e0c5c192831d1a52300c62b839f2bca49ec08e835502b2415480381bd210d579662b8b6316be06d40dc86370c4a0774056812f2a0234542fe95e4af7f1f7c2cc57bd9b7e249c98d57bb89421722ba8d2952ea15ee64b08758a1df22c44af501fab7219a21b4c53b0f761924220836891bb10ac38548cd873e549c46e841886d710ac22b43698942407c87785c906d60da446657b78e6a1d62bdac6bb2f671f7434c57b19ed242440e19010adcf0fecb7353ed885611421ead3ed07a95b1eb638066af5f1f0c35d94170cea19e424484290e4a114246ec8dd120d5b5624296d482bb057408e446d80aa11b401957ad8d4634e2bb7c74f05cd47ce37f87030e1247caa4ec7eb2939453ebb785da813b027404984e29f53453c7d4855722955eae29d85c88d171ebc3d195fb0ce25eac345842f25455eae9a286fd08695ea62198550af4f49a4945859ea51b4a3411e57a589ce138c02292c2af4700ac2a857a1904214ec4cb579fa24e3e8c2ab9116a5fb180497e579d8bfe212abcdc5ff1099500e6b0853f0bf6500c4dd57998e421dda474c2730626088c1b782c5250223a272ec73d0eea397470e5797843a0b129e0c27f27815e5618a820f2f0d5e4e0aa8130af231a843ac578f850e4962bc6c5fd20794f6630593d8af1707ecbc257898fa6479c91692a70dca4a3abc3c285046607e2bc2c7150f6a1992963c7af06364b1c2f157838bd25df2bc0c7c506ba046c3ee8e65010e1b0c40a5779aef21c24145828d2f015de61ec977902fa4b7cbc0c03308d6140abbfc41b06db06f41b656f38e6a5bcabbed7770d2617742ef854f2ef712dc0195779846e07e2bbbc54d096a176aaa5c4ab016a552abbac281062e25d4107828125ee25d439682630612010c035973b2df54a26250928925b15dce1438317046a5dc610781f8aedf1eac38552458a624912bb5d76b2edb1ebc2ed576b8bbe176c3cc854d06b6083c3495763aec620c2bb4c7410c0a1422bb3c7212e9b0a041584f0b84463c2cba6576587c209cc4d59763a6464a3a42cc8670fb62162990c7492aa608e43509320aec30f8441889a9245a1f4c94786e528295d7e3a1827d05fe1c84173927505615cb64d486e52e595d7614095beaeb709f4390870aa3c317fc0b8884d10961b94371878723c14c661799318aa3b147ca8e57598e721a8cb79575790624a7c4b957558bd250ea977c72109624bbaae3c5472b8d5d4e18e83d8aa531cb4af995290569243639d82f3121a2132ba8d4d3061204740ef81baa15f1284857499d8e6a1cec67b484190821bd44ce5415a82a4a9a9b8c53326e14cb63eb8223265a5d32ba7d593264652b2ba6c6a31f695d2e18e8c34aac71aacab155898da25622a75c65329d551de4159476a433192c90c52118ca64842ba1c7052e854f2638893c8ae731c44b9c5539848e54e21aac15b06a9548e0a59522a8cb207ca3253af90564eba9d9c055276557263e995c8ae670f7cb9955f587e657d2224c47d0891110e23c8442a8671edca1956f38e225bcaad3c9b72b4d55d609e9574ab9b1734ae647858dbe1e124abc5ff12ad23fe2ff88fea0f71eec83d49a78de2269aba4c73325c95c0e2489702a6b301449ac567f828a59fab2dc0cd0149117e240845ea92f1944a4b5587848e596a9b0c72126c154c60a18112a8970944ac34c3f87d630fa99cc4952a61222e2fc944a8c9f17fc99c464d8c9a222a0f6c64f03d9109e3268426a67b1c9499e571184ce5c4226ac49909a90e661fb83989187099c461569d84ca5a72ba3c1512d4d5af613096bca9ef091ca7b561f8de2587a508c7231421599637896648a17056c2855555875e5552a74c7eb29d102e606180b8aa0f0554a83498f8f9e263a4c1c7cf130525fe12e897ead0f035cb4355a584b6569202bc04700ad245e2448916ae8b124cb10541b8f96506a28ec6f30a395726ae4928eae87552404e8186ae830f7c1799732ae7f0f9417986612ab15cf61fe95bea7934f24972570186365c02b9dd2c3267605e41ec5739a82a4b92b9bc2f32d055cd647e887d0b911346ab484d105654cf62fb8a109593051c56451e5816a194425591e509ca1c2c0bd817f089e4cf2b99ca712d09526617f9498ae630fe4420572fa65e26d441952cd8fb64b32b96d22d078157d63e5821912ea))) (q (ReplayFast.packedGroup 6 0xfcc5b18b5f2f220bec17e8e6530163454bec8c570fc252fc1d783152f2a526c08c811b2f020a7c0989261072d5f6641183132fb1602e41487c50fbe151c9378603271e16640bf97770b2a1c04b808592afb31eec32485390fb2265c47294b6af23602cc064f0b90ce0da4c0297c1199e590469483f30f8a2d8c5af8f0b265b0e74ace980f227f12dc25a97010066083c1ad4f0b975e1cd41f98f0b070e086435d949b1a72315c9b788e89e172ebc1f98ccf1a661104bc894d31e160ebca4d8215061201fc2048459227d3c2e39a827318ae3c2c69c87dd265a34542da854724de180c2cc817b025d4cb613987351e1634e43dd87130a721d1c99657918812443aa4dc7c529354cb6324873510460c4c99687d91a72240c9b487dd043a262cbc88698ac830fcc5b18b5f06525f64c03827d2c8234cca27c3870432568440486cd0d9e0bf4a278358ac83128429d871316ba2d843dd844102e257944aa89531b7e249c49b896f291a130c2b1855b0d5e1ab428981472c815f662508713104609cc39a97d9301334cc1c386a10d761d6469c96ef130d5f6641186492fb15f061b48867300a0bc41799807301217a42fa8d29199e0fcc13e95a11a661c4c3e2981118ae0ebc18a835b02e25f02c08cb5d16c2208cbf0c31302e25f82c04c86d10ce0bccc0382f106d26014667871307e609f4ad08d3308826024694980d0dea602c1f98b6316be0e74c07c6052ed560364148b6316be453ac05c82907e609f4ad08d330f761f145b18b5f0dde1bc437a938f1a2a14e4c0587e1075e0c54bb5835b0f62189415585d5036d602e1f9827d2b4234cc324882318ae0c4c3ec8903043a4d8ac04c3f302e25794be08955055e249c050948cb00f21b45d7580590da326ac01c10b0abd0f1613983c4aae70fcc05a9573129d60060de8370ab6b56d4a4657ff8a8e1ec2ae8c6032ba1585e95c922d2475570620c95c1120e1b74b0b57fd864200caae0c4191216241c4ad92012b821d628a7c74f09621814bbe8285229d5fee0df841c8d3b1fac34e57f98e9e12c438557f788aa139a8dfc7eb04720e5a1ccc72907313c8e8df84c11e455fd60858562a12b103c20a9094afe71d3c28157f185e20bcc4a7827d17015c9eb9395e4afcf5f9caf257ef8faa4da294ec2c5253a1a1aa2bd28112b60b143ac821d28ad5fb647d922d250224141628419043a0e741c9409d8be602d4bed809c94e309cc1798a7107815dc618c97708fc71d143f18698afd703e408e57e9821e0cfabf3c82312a625649b4932f0dd20f22bf2c49308a15f8e10882b09ec745440e68f6291bb57d446e57e188821c3c3dd86490a7612842e4895512a636fc493893726d2198c261855b0ac61f6435784850a265f7e0a396c4afbb0fcc39685f3016a25d43b181b70372086410786390232546c27384a9258601c422a57db87e6077408d88a2afb305c4949c4a12525027639686ff2ad657cc3b197d881371cb400f809b013a57ccbecc21524895dc613f9770afaf1bd438482b69f53129c7d457d5885a5f42268c27d11ba1cb413e86512836086426848dd8ca21c9ca0d88dd2fa15c2625397091f51137e273848909bd5e8ebd18186af9f010c01f82aeae6b061c07c81baa3b31d3420091d8a3d714ec0b884a12e6a47aaa4bd41b070e525c21697ceafa714b422a57d1a8360e1cbe7c49508a15f36389870f19855f2e28f954ca91300bc0c347cb8f965222be4c41321394536aa98d389e0f45342608f06af8f104c84351f5a3ee47d461a57c5882643ea949d2932bc941060c882b686d321c41b44fe7a10241040e58fe6af87083c15b436990ce0da2afdc19106a20aba7a7cf4f1fd6073c84955e981fe5b6a5b8cc5305e62dc27b5cf551fe6073c8594f339ed6404c0e38f329ed707140e18f6a914717cc05a81ba87cf228c1f351df87d220fa895d12b038a40027d4c51f0a1138d614383d6925757a496283d8885f17742ef87af0e120f62215c7a10bc50da64368d3b07da0da430b86290c6218b42f485f323da34a466787130856059c0ca819902f205f42178c030f8a5f04910442f999e059caf2895512b6254c5b18b5f256e1c4c29d82810f7e24ac0fd901f1a661c9c3e18211056a00cc71a96e718ae0c34a2d8d390e92505c217925e9c6b0bc46678713175e5c3439a87590d42487cb5a850492571efcaf2895910fe254c49b853b056e0abc39382f11a66110480f8563067638d2215cd290a76333c8f6828110560f641eb879b06161e8c3d687af062e0c9418e8c0318ae1efc1cf842b021606ac93d811d06aa166404088151a2a1f6449581fb2a8e0d0435d88db1a72192c458492b85020adc15786ef0dea534c345c2d50a1110ae14083d9062e300c18e8c57073e1efc19287a306161e6c48984a11a761c4c29d8b6316be2d745b081b1014202c405680330d1624ac69987270856085c7d48809243e57ec21b8d390996516c4924fa996c62d7c40a86cd0d76021c69c81650c961f5c08f97a111ca0dc2495c39f0f7e1c4c32484411256132c17b82f5124a246449b93690cc6158c2ad87d9090e043cb62442b85020f643cd83d70e4e19ec158842b05ae4a8a345c28107b20c5c601831d18ae0e7c3df830b0f36244c69d871316c62ebc179892b1a661c9c7d4868b1a72192c3eb8223120524ae3df84410996) (q (ReplayFast.packedGroup 6 0x609e1f283dd0f6e1c4441789a9257257940b389b1124e36fcc1397f5adfa1104bfa58278eaa600e4b797f5a29a4fae53f8a8317022f249968c8ea29b47dc48983d508160c5c1928a2f14662fdc373d2df0e9e4a8a196c36910ce0cb43db8711105e26c494082f30e6a256c3ae96f30d4226bc49b853b136a21fc4d492b930061b9c498914d2fda1072498c7b70e2220bc4d89281135e24dc4d492b9136a21fc179873512b65bcc3ae86e727d6121429d91eb23de1bac16382c50192093428b8931110e609cbfa46e7890a14ec8f594910b921bac16382c50192093437381c7083e609e0a681450abd600e3db8711105e26c494082f30e6a256cb7986a1135e24dc29d89b510fe26a495c95e5247260bc8a6c7e10f6e0f741f2914d17921f141d794bf300620528a6c167063a0f64137914ca7d7012c02382c88dcf14ec2e486eb0a2e0b1c4988047110d0cb61b487110f6e20bc4d8895b05e61cd43ae96f3090a0aec4d789370a7647ac4da887f1352219cc14832d0be6319c55a86e70832609c20e46e787ca2f542bbc40b23bd0cb6287853b25721edc40e9835083210740eb863d0b4216d42ad8437065a4fac633432d8a76143c0eb863d0b42157cc18853b2572059cc19968d29221724205839f065a40643738c390aee22c2c1ac50f07ca60d4c1bd51d18cd60d629d98313067059c2e4840b093e477ca8d8bd4b0530da438887b7105e26c44ad82f30e6a1d7428796f3090a1a8415d89af126e26d443f89a92572219c28998290c6260bc3db882f13524ae4af281670a7626bc49b89b1124e0f741f2983317920e1c647926188824982c19c167057660c620591f6b05b1e6c3d18814b05357940b3923906d21edc29d91eb10ce60b4c1483dd305f5f6420e582d83ae18dc20f840b04b247dc8cb8a81029a17f4b6258298c7a06d4c01c5a1300560966448ba3276b0c74217c3fb29750e8e1d198250e6a0bcc15d87e10e2210bc41889b1136a256c43f875d08321074287839d03ae18f42da9829276a57ac3d781812d1a60ae2048394b053601c63358258e6a0bcc15d8711191232fc58f8b23304a20c44d889b512b621fcb79875d08321074242982784b2034c0a496c6b04b2c941ee83e52eea2fc21d1c3a3304a601cc1058258e2232246218ba3197e4bec41889b510fe608e5908b2507da4bdc04d82f117e20e7c20c52fb96422c941ee83e501362fc21d1c2bb0746102c97d9820885f0f74217982198ce29fc54182d287471cd417982bb0e2232246218b1f164620fc41889b1136a256c43f96f30eba106420e848501a60e841d196c6907f0f741f28bf1081620fac0fc1c91ef960761f0981b8f6e605ec0b8832ac8314e4b2049dd8fb22772c0cc39f067d605e91d89a8a60310e498058158d42554a91dd22d25720f8491d581380a6015434f57fb8e120acaa7dc2f30e6a0f14bfd94fab02320c4c07d617135160364d78832b0135b6c2cc580787da5702c02c7b70e3220bc4d489b5257221fcbec841eafeb0bcc39a97ed083d5fbe0c094f0afdb07040df85c30dd60b1abf0c3ed2ea95f66af281c124715f060f78396af7307bc11e579587d65d52bbac09d2ee919de3938676af2317a40c0926eaedb144c065875d0dc61322ae0c5e9085f0604217549381e204428f5c039007a158a8f2c72d0be602d4a8d84e50c7210dcbfa81b2a29b0734163436990e20da2466c14d2d890b4e25588290be61cb405a954b28461884298852d276a5df4bbb84550f321ebc13f821123ca0acc33a81f904d60b4a1b4c867119a54741b4444b8c4214b4bbb8454813702d4bed87c50be609f4bee894f12ea026c17d82fd041e4914043942309ce112c3828701257e4b0cb8087b10fe65672785c64b2fdd23364368d3a86d321b478588671806333c1b488cc921348b4a49436990ce17a469483692e826012466c8671806333cbb68d29119a20a41b48867300a47ac5b18b5f2f2a1efc8a6896f12be48b44845183863e5e1a484d4d5120f059c481c4b10c0a177a466c8671806315c1cf8369300a5db46948ccf23d60aec1ef830f0f7e1c4c4119183119a1064ae0890b1212241c4ad88df24020cfca6a928f021e059c37286e924de1d7468a85130a721f64ab88902a307219c6018369300a5db46948829199e47ac5b18b5f2f2a0da44338d29199e19642209791230656cc203919caf2b34cc393914ea3072d8c5af86a10eaa1a8c69c87dd0e921a6434b82352d6a5df4203862123055db64338369300a333c601974182e2579499b94d492db00bc018896ca29b1a84351914c91c324ec47051eb87be2ebc13982f30e6a5d04b42839f18ae1f848f584091a525fb425886052ed95e46433844106d2101c8c356418fb24da2949c75509853c2e43397c11e1618c42f485f51a52219c66787130a762d8c5af8369300a0fcc9499807265a34cc22096412f031eeca5f949b021607ec2b192cfa59e19a2b20cccf1a662d745b088232fc2315aa27c7bb0e265ee44b7529387e61c4c250882304e61cd4c048713094214ec32487bb08821d4c949897b1272059c49192618ac6523408580a103613c2e4368f0a8ea711043dd864909421c4c6df892712c625bc3a984c29e17219c6678b6316be5f041b498052c8234a4785932d24c234ca996c27d07e6513a930c3f30f8a2d8c5af932d04fa) (ReplayFast.packedGroup 6 0x4ae44d788df126e14eca4891ef1262059c24f827b29e230d48f281b5183e2f54185810b07ca6062373c3cd21210e8e0f583690c4a185c43383a3063a17e43db8711105e26a495c9239136236fc1f68c352dce06045d18ded05e62fc41f291050c12534cb8694cb2f610e8e0f585f906d21edc388882f13524ae491c86210c4a185c1b4886707da0e8c0c094f1186a06d41928041023a01b4baa43a387da1edc388882f136a21fc4d88dbf0dce20fc7918bf107ca45b420c8755119907ae43381eb07463224c10917b10ce07ac1d18c8910522a0c53f83690f6e1c4441789b510fe26bc49b89b112b636fc2f497772efa0c7c48f92992f0e07ec108948b191d4a6653f8a830bd25df418f802d0fc22e041798735083210743ae839d03ae143c906863d0b7a04c4c15517b90ce07ac1d18c893042219c0f583a3191220a45418a7f06d21edc388882f135e24dc2f497772efa00b448f8c0f080e45648cd83f317920e7c9789143038a4ff480c491f8cae00b401484b9150629fc3db83dd07ca2f243e297012fa2083c647835b06c211043f9810b27420d521d1d80722f60da4433891f03d61edc65f85f3074660928bdd807123e07ac1b487b70e2220bc4da887f10ce32fc8a6cc430dce4becc114f698e9e1422791cc43073e2fc2735c7d9296d247e0f583690f6e1c4441789b112b636fc433891f063a1f8425c882b0e221edc1f69807186a5b9c5928b21174605f40bc82f30e6a5bcc95b875d0d42143c6f68bf12e7e0e747358d1d0f861c9c90f87b1102a3bbe2dd942a9cd75b9c5d18b21164a0c7438887b72eb2522c69181fb0e8e5de26f6c3af29364fcc0fd948b1a39247e0f583690f6e1c4441789b510fe26bc46f89b1124e36fc43383ed300e310c373883f17e20f941cf9527083207ec1789705055e554495180a11a3a25bc2208755099920fe5908b2507da0a043e28317290a4cb4a788d1d12de1a8ca4586a11a4607ec3ee87490d320d6c91082cf2bf51b9e6218281174620fc1798419073e2fc4196c40b290907ae43386e7306e219c1b487b70e2220bc4d492b90dce247c19681eb0a7648e47b48bc903824bcc43386e706d21edc388882f136239ac64782f705ea0bc44d492b903d60cb45c0891f247220748bd86e50a763da45e4914d136a21fc4d7893712b6106c1ce83a70fc214ec6f685fd0e4e1f0c25c8a8123d631fc2da88150d421b343ab95bb0a1e144433d88832d8a0a9c766855b1e46593c3188eee9bdb1d3c39387c30ca209f45418a7f0fc237b415a82b10e1602c40568211042e4b7c73295852a0217f463f4e6b924e36fc3db896f08821d54b7e4ded9bda18c4735517b894226a44d896ef0ea63254b768c8e9ed30ca41f98f68a29b0f741f28bc91ed34fac2209780923f5794c1b46e783d60cb41b487b70e2220bc4d492b910ce09ea345d6311cf109ee18e8c352976059c1fd95e504f511b623f96c483d70cb41b487b70e2220bc4da887f10ce07ac236868b18ce29fc5418c0f17021b9c20c839f1792026e1f9809a8dcf2a0c53f83dd07ca026c5e4468b88da07ac19683690f6e1c4441789b510fe1b9c3458418912f071c7b4468b86d2219c1f6868b073e547460f46e786d2219c1ee83e50d1714ec3db8711105e26a495c89b112b61b9c44b81670b921a2c3719298912f47dca788c3508160b5c5178bd514664ceca40468b8a76172424f827b2a362f54bc7874f0d1511b60f5832d06d21edc388882f135e237c43382f1112e11b46338c0f1702453413e872d016a0fcc1598bc903f6549a236c9a9135e1edc40e891f0a76237c14083ed25ee5f3c60f9527061a07eca2d955105620abc6648727015a331432488b10fb232d42da917b186a244c192846d24d145ee55b81992422456248fc3ed0dcf26c46df92f7171a2f54a78958d0dcd23368bd8809226d1b9e373978b1199225e17881eb065a0da43db8711105e26a495c89b112b6219c1ee83e5229a225c48f853b02ce1724371827b0eae5636350817902fa4bdcbe786e7119a2adc5ea820f0d4600cc3a78cc908d64c6e3ee8696a29b5fc4633489785e2225c48fc3d5062e4bdc5ea48978eaa0bc43db8711105e225c466d2f70dce2f5410c8cc4912f0bc44d88dbf2f0a07ec373d2f7055e2f540c88fcc84f754745c641eb865a0da43db8711105e26d443f89a92572219c466982f0f6e1c4441789a9257257940b389af0a7626c44938dbf103a0bc417a82f703d625bc373827b07da4532373c8df181e4fac6479527061a516c0fd97af192909ee1f689af11be1edc13d89a9257257940b3828707b20c9448997cf112e0e7c52d86e71895225e4da887f13524ae4bec841a84f72dcc5d3952705021c9cac641eb85e2128495c95e50a761c443db881d0eaa5bf42648441087e0284046964f1126225c48f86b32dde09bc13d81eb28b6303c62583ed2b9523361b487b70e2220bc4d492b92bca059c19689b11b7e219c1ee83e526362334c01531b924e5fd2466c6a106d2219c196982707ca0f7425087b70e2220bc4d889271b7e143c4668b8127d61d3c13e931b0d46110437a8c95291a19a428487dd0d3202840fd82d1055d233628985110f6e1c4441789a9257257940b389af126e14ec8f5881d23ee102c14383d9229a0c2c18b86490d5e11044588a311772156c3ec88cd3009))))) (q (q (q (ReplayFast.packedGroup 6 0x45dc8b285571f655de624a9620aeeb17fc9dc575b8e865d6abb6c1cd1ed943c694190f0aab701fcaad57518c224d024eec9dd132d397e29c8e5ea5b70c5c1f592daae7b3dbc80c81c321395a9e13e894eac830fcc18b82812df625d4107973aac63124422c5597a57250f2ac6c3f12dcd53ee140973ca97b09f44ba52db87fe4b6aa5dc70f292d52de18a811b075a0d7240cc72b2cc22062a4bc2f32f6d4e6e2498458932726244c3899324024e6ca42c87f29f54fd617993f4a90314ecbf3543d82e257929fac7350eb94fae02280430cf54ebe24a95baa7431a84a58533b83960dc283dc53b20f54cb6208909ca5f702c40dd409b90e2026a979c52f28714b1e1089786a57b0c5421c5299ad6a1652918c15b023937b60c082870745339e49384c2933704b42a5810886d31d0c20542d3881652ea0b6c2bb0815026e0b6886706d2026c6f68c9905a630043db83e1106626a49168ce729a90b4e1b4816d10ce37b404d82d313354796271917bafa61392169cb5716b60b4a72fc3e1103a0c4c3ec9230933732641f087b7199a20cc4d889a9245a266c62a8dbf0e321edc72f499b8f8a0f844148b5716b651140b389311a261f7c30185470bc6266c8a6c7010f6124c618987b7126137b604d886702da37b28a2c4872d8937b65ab8b5b2fc1026e0b6836910ce1edc693809b18020f9441989a91bda48ec64c50598e5a02d48bd4ded86d21edc433816d013630041f28833135e37b46669059063a0d942f98281297a0fb497b8c3512ea0fec13181792ea1416646f8c552a4e07ec14092bc813705b443383691a4e1edc04d8c991e470f84c0b409b8136219c0b68ded199a2d6c1f596e707d65dd204dc16d10ce37b466683690f6e315404d8c9907c220cc4d4922d288a4a3c0b3826f2fb9026e433816d1bda33345ab8b5b23be026c2054ded86d2219c0b68ded1a4d397e18a83af07e64fcca4d8f231a6137b63db8719105e26a495c95e502ce48e44da887f16ae2d6c91d97d90bfa32646898b731802488cba58c5496e71f7c3e28317275e0e8a4cdc319258d13263a3869688730fcc9f941eb8f6e20745b9416d89920da43db871103d60f8441889b510fe26a491689b12502219ca7d816d0872266c673c167123d2dce29c8f0a93bb1ba43c683c093371c441f08831135248b44d88dbf280e53541858ce711a627741d787e107e6266ca5f949b27e6046cb5381fb072e46fc029809b198a3324351978493bb17a42da95c7156e602a4cdc9ff05a62e3221cc16d03d60da41f087b70e2220c44d4922d136a21fc4d8928129f613242f4890706d217a441487b70e2207ac1f08831135248b44d88dbf10ce501ca6a830b08722da45178a330c0a453cbc187272f0e3c8c5fb44398bd21f1446984b90fc220a41f99497293639a482c81fb041e1ec4a45854d166e1a4a0b6c1eb06d20f843db8711106226a491689b510fe26c494094fb099217a41dd8867080e266c0b689dd02ce49bc5b98ce7061e10e43888831136a21fc4d788e711be0e7ca939223228607640ed88092efe55c48ce4ce7945e28cc1698bd496e70da43db871103d60f8441889af10ce207413e83f32fba397c60f8cb5062659024eec3e1288a10e652b8a5b05a6307a0b6c86703d60eec20384c90bd20da43db871107c220c44da887f135248b44d788e711be26c44ad89271b7e45641f989dd02ce05b40b4926f16e60c3c1e086e50dd609dc6738a5514b210e2673c39f2a4e5dfc01d804b08712dce3db8bb917ce0c4c49849dda88a53545dc499b8bd20da43db871103d60f8441889a9245a219c5b98313288a059c9378b9d126314e44ee44c992620da43db871103d60f8441889b510fe26a491689af11be26c44ad89271b7e219c6f68b1f16462fc418794d5078205b40b486e50dd609dc8a284398992106420e875d2eda0e941d385110871132617a82f7099214443aa896f13360e9c21cc88710f2224c43980a30872132a4cdc41b067a076467344c98986266c2645145aa3a32fa6f6c3690f6e1c440f583e13021266e21c80a310e6223a498c93106d21edc38881eb07c220c44d8928113520eec4338ded0812266caaa827305e61cd4bcb4ded86d2219c49887b70e2207ac1f08831136236fc4d4923b164a0c5446983f3013637b465f4f2383f6522a498c36910ce07ac3db871107c220c44d4922d12624a3c37594450776101c4da887f257245348a285f90c2e18848f791911e46450c20c88090eaa46728a2c36910ce07ac1f087b70e2220c44da887f135224c491683bb080e51148a692990c5a05c48f28f23228a464c20c880923431d548d052998776101c1f0919b23cb05c40e08f23083545ee17882b2a29b0fcc8ac86170c62456c0e0908c933748ec5d14931a476310a48fc6050bd2233625885de914715b49b4427b8fc21f141d7881483d7219c13d81eb06d2188430b85f90e22228c3028c8891471edc41789a9257248e48f7943d18cd20fe3cc959687470c5c9fa427b874607ac312861710ce20fc13d46e78dce427241fc28107da06044cd8913036e30d425584b7096a00fc1928ab7006509ee1d181eb0c42189430b85f906d21edc3888867105e26d443f828107da09ec5928b21197e4534a1192f7016a228c4ba96e72e7606dc07c820f04165d4213dc3ed06d21edc388882f1352) (q (ReplayFast.packedGroup 6 0x5e6abd7c7d12f5d634e399884cb1a3059c2e552b1a562213a9e3c5fd278d633e3aa86eb098563364b798cba70620c2c3cc6a330f1498629d9260b1931844c4158bb8fa65dd2c51c7d32f6154461f09510b13f0f848f058838962178a04ec72d01395f8e0b39284ac831c44ac555d78e8e575a942d5e5250a4f6a04ec09d2c81167e234859e9327264cb7957098be602d4974c72d3105479630292e89d8f17fc8d14c959362256cb794c938a7e05c42e54c91908a026a488c7c30e7e1f6c99846b592221ad2641ca75192631e62fa886d28e531be91c887d13825e6a630c5f528e52df691c95b929b529d68f283dd2e1232443888ec718f23254c4f86010fa262ec6308c6f2772320c5be8847137e256c2f28a7314ea50e4aa5872d0a1e1884296875d2eee5e0c178845504fe5f8ab84cec718f23254c4f86010fa262ec6308c6f27724bcc64151e59d8e31e464a989f0c021f44c5d8c6118de4ee46418b7d0f6e1dec38892f319212df62f2882914e629d4399873b19222df438f914e88971794a1c954b2bea112a64acec718f231bc9bc8c950c021f449dc8c830c0a4de464a8a7314ea3b1c63c860118de1f449dc8c83317631842f297832eee12ac8d18409080e1cb405a918304224792763d8c9314662ec63095c7190617fc63789a3137652ac5be98c90e5a5e6c30491a30e5e3b247639708b19362ec63095c7190631bcc4f85ff134626ec43898a5192162ee63793db13524ae4c5d8c83247217fc2fe8c9518f2026c9a958c78bd24832c62c733318718043e88846b183140cc5fc48d08e162f614282e6b17731bc9ed89a923ce12c463786050bd248342ed8c790f424bf464a809b2ea162e625886110bb55aae3ef8814a74f1c643c3877d274e4f12998c71b0d8e5aac9ce86730ee24cc440852b1a5624fd2c5bc0ff316b02540c358b38a5e139ab57c4992d5d62c67c081c3207962be3e8930ab15b0a14bfc58ab861a1efc4cb58a985e61072c53c84d134626eac52c7332f35628e9a98c94b1431194282589f813631ba3f2c7e510ce4d0242ec7db10b924061238900b13b012c988571981b65c64b7b589b826a04bc3ef9584b133124c022804f01b64d2ac4bd1291f4a155c88d50a5a14a42c42ab8f98b12b0c941ed589392de1104ada58778b42155cc3b53cf8bfa4f3ac48c643034218eac47c5210e824c32a1bc287286d6236bc2938325b1622e23f84832df962269b99650a1d71c7c875588781de2222ad0c27d05fe0fccad053618942258a412c30526c11f2641287c8a9171eeca4557f990525fe2a6dc7bb29b54b563e792d49033209440c496f8f7625babe6c7112f995a760f9969caaef012cabb4227849a089ac42c14311112236a2d888ca8e71cacb9846d98a7651cc41886d90db64da44a991eeb10714bc27184e72ad612a4b5d95deb103049480e587f8a7614e4681587d8e464faac3dc6030a8e12c490695cf0c4e50bac3cc7310ead56f643495bcb0ef130c2878642b0ab1c84bad827d14960bfc9cf87730eee6154aa855bd8c1656f2a02c3e1280a20cac30c7e930c161d617f891488a710a4229546da4024b24a3658738e82141ac38c7330ead61be39082b0a8fb1d04a3e55a9870e56a4ad0546da8da172ac26c825309961b60928d00b0d717fc327c64f0b8d529639594a49083179c42051e1a5fe480c8f058698c023402c33c27d0e860bfc17348fda65e270c47e887d0a7e17ec42386e30b95619613e9362b0c71c24174585d8bd26172c30c46f0b3d617e06a8882b0bb181432057698962149c904970d2ed15ec618997b0b0b709f41745859851e0a7c385585786a206eac2ac26726e1614e9958fb4adbf1cecb6f5851815e12b427153f18e4a4b0c9f88032ab970a04ae553f1889e137249fc5fd27e224fac27d7252829545629d9514b09b1d3c40c584b84e61c54991584580426112215c611096210acba8532387824c8c4185515aa2a1b6436f959f105d5ce63999738b0931804a3d49998e3e2662c23c711105d6116036811cb08711a421a54e5a9ca26baa06d21f2d6a50329b0c2652e0a4d82a39c9af13524da495c9472b083561409b53c98e664f22c1fc27d2b4159d63f4846f2b9e59d42cf5515903a265c9b489bb135e54524bbc977307b48a46b044c98fd61322c1dc30f06853ef67de8668aa5b1cec139952ca43b151c90e57f18e765fc2c1cd369306f254c2e158358dfe0ad2c19c30f0f0960c639082b2b05f1ebcbfe84b50bc560ae4d789370abd5456a8a882eaef75ddcbbd85dab05305fc25b85e2b04f1c8415a52d58e6e4b52aa5c5ed2a9560960da81bb0126061ac11c31d3043060461a57fd863e5ff2c0bc0dd0bd5604638484b5096e1d8c019580b8922140ac03c5db0336178ac02c7090bc1600e021804106c11f263e495aaafeb1844b44534588de1fa43a39344afcf5f9cbce46b98e7a1ae2bf8c5ff25834b0491c57e793764b242ff9238ae5314ecbf046b98d725ca490f57e182e217fca5785c4afbb3f248e6855723655f4e18b818107a95ede96494728f0b207c3c257b1ae4a5d824eec82324022772bd7c5fb27715e5e2fd942112ed5e2e39d92a69c3b1fac70e506ba16240cc0de906aab871ccc3889414ab3f567c4d447858f0a1e449b4932f137a570a3c2c6e90f095e1e1f596e6af033db40e39096aeff) (ReplayFast.packedGroup 6 0xbd4704841528be06b42078dea9c13382472a8de91ca600ec0a584830b622524988804d009627547288e2104c242f2478d66111e1652e32886532ce301fc03e86d491e3252c1b286a52dca385cca588f10ca25b9470b809b19da1a8438186f12ce22464bc281fb05620accca9c1a31c8159c638187ad0de21e5c4d789ab07ba103cb3882b1056a37a4b14819d06b9652e329809b19e523c6478894b813633e2478c7311c6e194c32888071c7e1a8438186f10e221d644c5898912324a6c43d894b09321b5413382b107ba645c3be868508f223c24a5c6a10e621c443ac898910f6262c48c8e37100e38fc71e848311e3053432886a1013655642d8894b11e20ea4128978519d9385e32986512dca1be4380826b2776385c24c848f0a0d652604d8cec948f1a4c52358fd831e0f62b72c79f0df21c043d687a50ca61e5c40888152dca16ec319861d2766140ac65d6fb08115b963cf87971cd316d440a4e1781b60c2469bc79f0f5a0b54168839296b338e46f58de9081e379a47cc3eb06b51a965ab86a519322d6c37c87010f5a1bc4b7d46a58ca234c43298d370f3e1c043d6879710461a945ac87bd061e2d545d6994910260e5c24d961d329616d431594d519ee344cb72987f1e1623e25acc6a516b22d545d6c79f0f2e20425accc0116b21a943d68797175a0d7c70b849b100e067cb0e4e178f3e1a943cb8b5510252eb632886a11a621eb43cb83572cc247c469d4b598d4a654c3288d310f5a1e5c1ad81fb16b21a84b308d3b0e2a1ed4c65978496b31e5c352879f10222d5604d8cf68d4b1a941d78c008d4b654ccab83290d4a59941348b5b16ae1eac3d686570caa02b40198e69033206ac08483631cc11a96cab83af2cd60eccb3086511a62194c69b8bad0d4a1a9c600830f05420e74ca98b5516b62d645ab8d3b31fa656c4bc995f1c2e197c747595f8e0219443788655092265762718456b2b719446988715061e1ef41ce8b5516b2656c0b381931ab220c46cb8dfd019626a40a1922d110e0f1c44982790145656e3288d310e2a1ef40d9810b29c963f638a86a10f7a069c0cd883129ca26bc46f95fd31125d14ca293a2b11337cc6a88dd10196050cc444bad9802194469887bd054209a41ce995316b62d5c38086f12cc234ec38a8bad010e11cccad8499092a63f466698cd19ed656e3288d310f7a0c3c1ce99532cc234ec38a8b5516b2357470c81ff32ba37fccad94e4b2bb1c043d581a7031a17846ee81711a4d656e38a81430196221c98891fb11262294c6680a332b3002ca984bad85e20bf4b998bacb2af65541d7966b0ca234c460087bd32a62d6c5ab87010f561c0c3d686f10cae1954b3082b31a7606bc05a8197015a06a42f08ccd0066349c4cd8d130bfa518acaac3af32a9654e1f09952b2ab1c0c37896070561654eb308d3ab2a3567405692b6b29f204c24d93baacdb03fcb36594d8b0e140aca5c16702e2349c2f48a46b2931e7c32886530f2e0984409994789361b52ca2c09b2c1d650e3a3846f2e45520e3e2980329054d4624b9350b2830bcc88957178dde5c5ac9fc7bb12de20c4556593d8e4e1aeca9f54e5a9ca20c2c9dc3e1106964e61a783b88c0f1f6c4338606b26f1b443698086b26b3dfc81c81c3216d4c5e3a08055009e129c98b59338e8e1f74c0944eb8e821bd42758770891b123424b8502b2631af498d56a580865a92b3ac7d321c5487690485472cea50b490e4c91b25e3242bd3c7a32f4d17962f2851f09cd32462f48c91193248343008c7a992364bc3a58c71192210acc9091e4b25f060448f592d859a025ac95c56b0ae240f2c94c41322bd518607b9460ad930154b6442c9a2c23ec42ab917285870b2437282c29e271ce47894f9d8e763e7247ec7d111f9649e291863cb22364444df4f71837e3dc2c92c5fb0a7e23f4a3683c913761b9442352bba5ae4aec4c758e9b1d226fac91c48b08e14c8e18787b926454536414914d0bc51e1629c87d10f0964863d085d510ad647e11b9722a83b14eca0e591d861e1efc3c257df819e5f7a8f1c0db06111336324871523c626aa262c4cd0db61312c8dc0b1055d63bec7789a8b2334f6c9c194daaa571ed4bb04f9d9f3a64643c1952ab2334a9c3be8f9cb22f1c4441859158e2e1ed44184f1393a6088c78982c4b22740540e18f6ca44f4ae48f39226b22336fca6d590f812600cac86d4210b8d5ffe41497feb2171e3c3c3878107c25cb6b92984f2e5a20c2c84c7c5008601041af590780962402986c73f26194a8639692a0b20b172c4ac88b703a9640ec298954a9331c84a4c59018e2a544c96c58fdb1fa1372c7fd1bf081163f60d784e0b1e363c44b758fba79e336ac7cd11b0cbe431ac7bc5e9271d63d6306809b268163ce1f09414b1e34e0c9ed58efa3ce4b9ac76c5ff0c023342c75c7410a05507e95c941eb1d336fc4b758e782ce5162c72c4690a0560162f48181300a0e8ac71c7330e762e42c70c3e11905637e4d4922d23ce1462ac5c7152b1553a6c30846f285e53a409692deb1bb47bcc6dc87d29711466426884b0dca14629efc52f27bd636629d84410ac553b6077813b29d91ad6250853b0e2e110440f864916fa48e483d895512a636fc4938963126e25bc26584c30e6e158c1298485019e051c35a55b5888256d4a6d58d78e66629ac6ac9a923ce))) (q (ReplayFast.packedGroup 6 0x38fe40480ab0576102c7424e1f9012372e3788df49b23194432984991b2125a60aa80192db51a9e404826d0f3e1944329879718164d946e545539c0e2e52055d661015514962098e62815714945b186a70156154c37c86f112d2202471f80e12c3525a629289689c330f7c64d45258d4e149470f8e192179483e1f283e1179142f60d58ec09cb300fc0568119256d387e70f86a70156154c328865507620eccb818dcb05425aec72c4dcb8df21bc46e587749c3f1a9c01f80ab0a4a154c37c86f11c32366c7498e5905421dcc3ba880b01c63adc2ab8ae71c3d3966353803f0156149473683e507c20ebc72bc6f90e021eb43788bc914665bea70cce19015609b435380a1007e14942a987010f5619441d986d1035e065c05a80b10bc249049aa8b2515ce2adc38a98929c331a9c72b80e11c31395ecaa80aa9cab1c0c37882b09c831c0437884e11d5e357c74a8e071c81394e38a98cc9c0f589c6ce46a78aa602ac353966b075e394c1ce87030de20acc17882ff1c32381c64d8baf2e66300a70cc0ab0aa61be438086f11c7e1db47124e0781560ebc37887032cd6154c15982f1073a386443886f100d2381a729c3071c7139466de81bd1bb939062608ca89c7f0ecc40495889b9720243bb46a787da1c0c05586f12cd60ada295cdc91b9610546e040ab8d4e14ac5ac80ab035e3902055c0ab0a5638e638186f1056536860d482b29acb36846b281c31b8138de130823c91971eac38187ad0de2195c32a82b3035202b40cb94fc8a571a9c29285530a56232a710c0ad056d232e4658dff0ed63802465ce37082239643b58e5a8a570fb42a980ab0a551a9e2a986530cae388435388ca9c6f39b43b58e70919702acb3485530f3e1be438087030f5a1bc41c988cb1c6e10243b196fa9c6f154c17f8e209197068c0c6974b1195388671086f101561c0c1584e21815637ae38186f12ac902ae3cf87971bd62054b1480ab07e61e5ca5b40ab8aa61e7c3cb8deb102620543b586d12c52010cb3487ad07e60d7408c80aa9bd738842a9879f0f2e37ac02196690f3e1be437887970da21b4c40396230eee021c9938a469c43154c3b486351c411da63cf8797102a1da44094e218aa6149471b879f0f2e3884408876f1cad38de6ff8e218eda1da493b45258aa61e7c3cb86a10a4a37ae438881095070fcc1ae46a784ba1a9a2c3c6530caa161c23846a785fe08f2295c79f0f5a0bfc18282a1136e232c1c940aba56e1bc432a959b0156483a292c6f10d4e59ac6f5852b0e062a0c292803f05652a0e38186f113560f7415845258d4e0ebcb3589a9245a149437886f90e0628cc9cf89ff2d0a4a9454145258a4a1a8437885530df21a9c1d787752c3e4902292c5530df21bc435086a70a4a1dd2295c6a10de2154c37c86a70eea194459a8b370a56387e29292408a5714ac2a94e17892258824eac651166e2cd437c87010f5a1bc41f096fb191d1a9e178839d1bd6154c3a887010ca21bc432983af1c32385c022803513aa28bc0348b35168e0f94405876f0d4e26aca7989b515c62acc43f844108423a34a918e8a9c3319445198b3707ca198633089aa9c2f154c35088711c0d3826b7c83d89c0f1be4378877126ae03a49204deb8d4225a62a9879f0df21bc43cb8b6316be25a43b88773247e20449ab80e926f5291e3cf87ad0ca6195c1ca897f2a5d25a6438855291e306bcca948cb8e061bc415982ff08111f56bd68d328d4b1f5434346478cae195452345538ca2194c46588f11816203440483af2cd6126424a85531d723a5475787010c8e2f84a8d83e5195239c42608ec3035e357a323c7030de2155c76195611b39154e35288cb0ca61944478880d10120ebc60584730932125470380792cd6582c350839d0e0237ac67c85531d1a546c2208cce8aa71be438087ad0de233e460187bb2df6546c64d8ccf07be0c3c220896f12d2238c745833f02161eec3298d3916c2592437c87010f5a191c37896fb2a36326c6678823061e11044b785131c22363c4af81ff028e154c45887d52d89381e47888cb0ca2194c6058495075e2024406865117ee33b46f58d3307ca3ae474a8e710aae3b0c0d68d9c9bd71bc43cb93cc91e3232c1d9966b075e0ec41ce86a50f3e1e5c6f588f1101e21b404d870f0df21c0c37886532c1e33e45718ae717c22b946798ae11c323adc1f287b52ab21cc40ff89b1135e36fc995895b11be198cbac87570eb210dc23f8b950a1e0bc417b82b31c0e1a1c342821d08b60ba424e80d7010d381e3c487d5067e051c2d648f1901623c47654deb87621e7c37c87010f5a1e9432886530f2e2cd459b8d2d19da026c76593a30b7616d473293b31d461a0c71989b70a5202ec2834d89861e0f8c19e48f1acd6386c32f97451d29232eb728e171196194c32a879f0f2e204c2da96b911e21be438092770c3e140a478c79f0f2e204c24d86352c39232eb72994b1c2e194c3288d7f0d4a201c478862d0c62232c71f8e371bce38f40a6809b01a6120c2d889491b121b54122826704c2381c70f803b3139362630b862d11e71be4380848f0a05232e318862d2cd20d946f588f301a2026c17a84151c7239547298e09090658a41338357054e4c4c6c48d4f2c5e232a479cdf91bd237ec2418255029a0ea44798933013616c26f5c6310c5a0ca4b14809b05ee) (q (ReplayFast.packedGroup 6 0x19440108c4b18ae26b44ff88f1175a1a844d589b11b7e5e140fd81171ce237ac93b49ad91e202ac0108a5714b61bc43cb83dd107a26b462b49ff91e239c401080ab177223c408b879f0f2e20444788b690eda1a8405586510042312c3da8715053628cc1788a5514b2045c7428e5b1c3638cc4d58eaf04a2078c4d889b51b7e21fc331841d08fa052406988851192089415d83ed080923c60558653004231443288c4b13fe1a8472583dd2cc2315c38a89ab1362256c47882f10ed63a8c62a48f18e061bc405586510042312cb308c5713fe1a8472583dd135626c46df978503f60acc08b88f09c9727fc055802117721a84055865318a2194462587b5311a07ec72a82f10ed6315439892b293ff02ac329802118a2194462589ff0d4621c462a4e2389e64ec24ffc0ab004227fc5dcd66118ad27fe05580210ca2312c4ff83dd135626c46df978503f6388c05586511896045c3d687972c2247c45dc4e23835a3b024ffc0ab0042295c52d8e6d135b0f847048c0e804326b44ff802105fe2da608b879f0ca2194c3cb994f102128ce329865704ba08fa010c09b13fe0bc4b30802107ba19445b48be119f228cc6764b6987e60082519c39f0cc127fe05589ad14662da44ff840694671a845198bac8d6f0bdc35b4dddb21228ba6c2cda30392359a5d6c11717592ff602086570caa025407c803296d31be438182e710923a0a519c871328926b64d689ff87da00824d6c9ad0156008408b84051c9a0e7c1f98b689093194c32b8261047d00860108e61022e392c4ff8a3317fa21247044bfd8156045c5fe8e4b13fe28bc7044bfd8f5a392c329879717f928ce055840693ff01440298e228043045c32889ff1bba00840369185146604746c24ddd93fe59846ee8b5f18060f7c7048c9a9bbb0f946ee4ea38e621d6272cc7ad32121e5cca849ff8156194c3cb81170f5a0d6c92589ad0df21c0c3288e5900e2013c4ff82e905fe4eecb724e59822e1eb43cb835d321226b438186f11d460f649e683e11cb22e0415a959d275631d416a809b1d094f364d68ea32cc2045c3d699090f2e567495b80ab0ca60d6c925835d135a1c0c3788baf015a4eac15a82d528c2393471383671b593a8e05586530f2e045c3d6835b24960d74c8486f90e061bc407c92b7012a4f3475183bb032a210c20382ef175d3a8e08b87ad32121e5c1ae80f9256e02ac329835b24963a8a9e6c1170f5a64243cb835d01f24adc055865306b6492c1f08ea3812a02ac37c87032df22e0420382ee97fb0d6c1ae924b28c2388a4d6c0ab0ca6195c15d8243135a10147138223279a2ff473083e12cc234e25fec6530cae02ac15d8243135a10147138223022e39341cf8bfd1d460fdc69c4ea38ca602ac32b82bb048626b42028e270ca2088c6969765279926b63d68c350ca6195c05582bb04863a8c15d80ab0ca626b41118b472df10f6e38187ad08160f6a711cdab06ce388a9e6cc8304462e029bdc083010a0ee285ed0bd1bed4d969b28487090a3a9a9b2d50f1d6d4a9632886552c2942f66f286831bfd3b2e25c8456822f045cb1081170922194438086552a36115a751c40b1c4d395e38a87b52dd24b6270fc481090e3a324eac15b3271154e32986572c01045e08b88710aa51dce2b896c48aa727542a986f1022e1be43b9829b0ee203a413480ab0f3e500432893a302c6387c9aa4e41877209a41584ddd945e0f8472b4d319aa2355c2ab8d4093ab045c43889d50aa64e8a4eac80b02c6275408b855301561e7c37c86f10ca6195c32a87970ee21dcc41e940104d203a411f80192d4201a401996c9169638cc3418ea293ab154c08b88711d9526b652d8b4b044627fa08bc9ad2c0e0ca41a8855313aa3a4c6cd8ecb10163adc23f81470aae5afc08b49d5935a5984b03834d0086194c69899451bba39c41f089d50d462d2c7048c829bbb194432987d49a6326b40219607069a194413296611bba583c1a887010e061bc45ad8d311a7638242208c99199a0edc1f0894f016a138472095f12d953776ca28e94935b26b4ca28ddd0aa63a4c4d687030de2202c7608eb72abe39b43d6879706c253d46cd855717c137764d68553217a066c0d6880b328a3a4c75b8ddd2c66366a85ec9ad0aa665147604e53ac4a360a70fcecb1d2a197c70d49ad935a194c055865704d208fc2a9879f0f5a1e943288797274616ec2da93b31d963a5470d8e331d461a0c32f8d2c935b154c055879f0df21c0c32886f10ca63b2c74a8e1b1c8e197c59a8d311a5a1d5417993a31d5e2e9c0b19401135a496c71982e90d0613cc751455381561944329826d101a20242a98d7f181612641dc8e1f1ca60d4473387ad0f2e06ac92786449ccf1c0c37882b69ca71e5c40486f11c3e20f413680ab0aa635fc328960b32964c4c40686a10f5a49540fd8e0719da623467c4e419cce398c2ab8d8a9c3f09b405585531afe0ee4328865318161264b05994b26262024406834f1c3e0a847204e3f8f76394a70fc5532c16652c1368d7f262602ac1dc834f069a0ca440486510ca6302c24c8473101a195c11f8e1b1d5e391cb1d80d51d7238cc6ce8147320d377e6ce96331bbd382638187ad1c11154e70f8d910aa6389637c87011c49154e71f8e1f05fe42f4404880d0ca21954b5d8552a17b387c6c886d1101209b437c962324cd) (ReplayFast.packedGroup 6 0x91412c82551d2638ec3b684990da9024e04980e11be60afc7478e3b03361492070c2f9057d031e31c8e9481270afc06388a101c2354401f8093053a065c7088e630676062c6f98143022203b407792b700a236ba070ca5b113a03840638b691be6050caa24b699b221e7c3cb86350c72203a52dc89d01c2031c450879f0f56016c06580c3022237cc6b880ed01de057c27a8daf026218d4279859493ff06346f9496985aa17aa44ec3292c0e384419d8e6312020afe44e82bf1be6031c6e880f101c2228408881470c6a3a3246bc0cd2c9d227615f8df30652581c708833b1d090afe6e882bf1aa2031c7669650857f374415f889d16d203c406388a102220ca419d96071c2122760af80e101c600fc063924d028e04ec7468daf092e496c9ac8e2904ca227470842bf9be637444ff8df31ba2038427a81c11d21038615f8e3b01c238a401c804b0492235c6f98e8b12d2548c746880b1d2927fe0df8d7092d3396c74a48d7818e49340708e2902da3b3446b8d51034a3a3a46bd64f1ba20be60c78e8e857f031c92680e11c5205b476682bf1ae20be46a888ad8116028a17cc2bf1ae20be40cb8dd1034606fc6f942f9853a38440708e29018e493417c42bf818e49340708e2902da228402788d71c2222b46f98143057e00fc04892b701da0a84731833b02210afe01c80e11c52031c926816d11ae384412382bf009622b4ac38e63311224060cd8e8e91af013c0638ecd0086581c14e83291aa25514b27813b1ba259b46d748ad818e49340708e291c2239c417c489d83460be6ac38e6282db3a2c06a80cf01a638ec6a88df303460a7473195871c21031e06380e18aa60df473a40c7821600e4714804b115a03846d7813b1c960be444180c71d16033c44e8d50818f05b415d8e2901c236bc09d8e4b0072012c17c888301821bc446b80c71aa2033406580c31c7637cc6b8826902be013c1849661010e1dbc03448d7923a125c24584991d1a3a2474985710d06118a44ec7ad01aa034c71d8df304d20a740d1815f24a905b60b68d51018f00fc71480e11b5e04ec725803900960be4441810b0f561eb473a8e211c7603440638df31ae2013c048818b2c950be66d782bf05f2203470d8e9285f311cc3cf87ad0f4a194c3cb8e8d08f258ac4ff42bf9b0a3a2a0b6ce2901c236bc09d8e4b009600e40b68e3b019a220c23988d70ca2194c4808e91038a37cc17c87511d2a302c31c964682db03846d78e211ce90386456889d02aa39d40b682bf1c76038452d8d5112d235c416a80bf004e04ba52dc2bf1c7609a40aa88ad02161eb414e82a124a925a644e8e7502da0afc71d896908e605544568e29009600e406181350b6e3a340a38e4c92d30384134896881c3036c0708d710172354215fc8ad02aa1c0c37c82f1057e0ba409a8ea31c5209240b6804b11ae00e48f88df30286296c44151f182aa22b438186f905e20afc17481351d4638a4124804b00721e7c30491f11d1a4e640a384f31106120c74551f18c121be4380863532993a8e3cf80d501a23a2c6f984f509e618d49cc42bf857e030406680c71aa253e46b84a5b8ca2194c2398d6d1d26302c3a882f8857f38a473a8155115a00e437c8a5b1d2635b470f81471d1a202c09a840b0b064b2a0b6c155115a38a40258039057605b471d8249057e35c40978027017e030406c80dd1be63a2c0a188831b0b120cb23880d1d1905b615d8e75115a05b46c288531d2936161348e2900721e7c37c8857259a20246c2880b06123a4c74680c1028e387a742ce631ce3069c7474e5b8eaa20247494e4d9c96220a456c8ad06fe39d2725c24d14b63a4a456c3651c52012c45680390f3e1eb46d7839b027603bc0938e211c7609247268e91120324047258d71038637ca480ce4b1be6034444184f51d1613f44804e4d8ace194c32a856f0aea3a34c5f8e889c97187c3118e8d1d16120cc2f4e218df21c043d686f11c4235c402780db05aa02fc2f580171ba2072c748860d319538860e181cf1be63a443128e949c3f012c126888294b7202474a48ed9d2a23b41ce879f0f2e18dc40a48ed81ca23b415d826b1d2a1dac18448ed9d2a23b40a4814d1be618dc74648ed94b623b470f824b0096388414e8d51006e220c43c8ecd118a0894719c00d014538860258e112c92078c9a448ed91da0d941b394611b5d387e328865308e63a5452c8d851b5e3a4cb238e1b88f63a2427784f31d22073c6b8490188ee3a22476c39d18a223b41b38daf1b1e384419c81452c76012c52d8e9512023616328865308e635b452c8e929adb11cc70f847b1ac7161c7444c518f5a1e5c14d835d2c9923b66c78145049638440f18339044a231447683a8975b03bc9db4a5b8496296c70881e3175a38ec6288d631be623144d682251b5e0e7c6b680f701fe363c6e8967f114a2304a7b4d6d86ca0d9ca238dae9ac731446f988bb14b638440f194f728960cd46c7819f1cc5314620880cb1cc60a846a84bb985aa53e252dca5b1c762eb606880cd081e37cc6a88b698346398a52dc29b053a398c6a88411019e37cc74a86391d152966135876b0da9295620a8e3a93ff4ecc74449ad84960d9c11248f1818a03446b6483b8e061bc471041179b0a06f40df8d628157026c6164021822e1bc43cb88f1135a27fc93b8e710042069c41d40218156)))) (q (q (ReplayFast.packedGroup 6 0x195476588ed000a4a949b28b6911320002490d495044d00064ea822702960e7400292a5008a194432a962108ae01c426d964317fa220c0338ecd1242145c74c8d552d66374c05296d1000235d42b8966d1b652ff601c803b006e2ff46a049d593aa28ccb164899913200123b4c6510ca61da2628c26d26251da63b486d497fb3524b1a8d4e94b31e7c32886530f2e335466986a3101e21c466b40e180a20382476c0051c2e23b24ffc0d1019635324eac04d009638aa480c9ff1d3923b64808004917b034cb334227800a314411386f90e021944b10891709221894281422798a223b400286510caa359cb5d8226857f19443298a58844f385c6ff82bf1bc6094c01d86530cae37e42428d512e8a37ec1138de717fa035445e88bf2e3a368c4ea825f2cad27566f294f7065249ea45ec0c71b82224c6fe86510caa58f422b8d4709720234b2d4227ae8a1e7c3cb88151aa2013c32a8657008a37e445e80cf1a8e024401980f71b465d146fd82bf1bc60be46f281e301b637fc242826924ce12246fb8571044d22f615f8de305f237940f180db1aa25d146fd80c71bfe37e424282530076013c02287030f5a195c32a88bd1a8e024401980f71b460504abb836506ce37bc6f482d504d2275418483d910ca101a45ecde5009637046ff8df9090a378c129803b0ca2195404688bd11063b34b618456917b37040468de52e8a37ec0a08da3117a12e493d83292a7135466ff8df9090a360c6a88d47019e358c6b68145028e37a4c4c8dfa9adb0afc6f182f91bca012c6ff82530076194432a88831d9a35b46e08ecb2d6535b606d89691bdd358e6a882bf1c71354632a865108ae136c6fe4bfd8f3e1e5c2d08814857f2ff46ff8e171bf2194432a82652c0e58d4194834d1b065d146fd8147120258f401c84850e061bc46a382b5019e551470f82bf1bc9240638089009a7b09b4933435786ae58a2628c0052e8a0014bbc93a291db00143288c5111da245c6fb48ed800a385c47680049a6f22540514c51800a385c380845b0df202dc2834bfdae8a2da63cf879710292a0e09d988694b71e7c32886530f2e18e429786351816204a3b6c6510ca61db252ac4792e1d1db63b693ba94670e0c2a949ff9d6615c46db49b78a72158a476c6510caa26dc22b85f311d926de38081a51203508c45e48ed8e021944378865532b923663a886d4917b194432a8456914f1c543da857e9133194448b48498f6a64022cdce9f0b3615ac2b78db08b373a6c2ba8db48a4b054ca65435d80a203fc44e42c191325b420b6c5670b5d004665e817118c900160028d8f00220b042b3835d1d1a05b42c78e8908f23a3c0ca81a1035637446f98d510296594444993670b5d13363cf87ab097b014402a859a86bb0b04008858302d90b060028d8f2e8e05b66d78e8f000a363c0d0816d1be50af6027946e82db00146c781bd038637440638d7081c303dc95b401180223a3a063c04f17f9024e32986553245004674880051b1e00440028d8f032a07046e84011834237ca003cecd2c9d001600280931c9e042c12a82511c7631447084005818e3a2c0498e4f028a00146d780ef002235440708111114a001c46080d502da38ec7148a47146503860498e4f06720cdc70882a71cc500460028daf01de01240638e8b0126393c0a2810b007234f437c86510de2033c003811106520ce419b8e1118a249d4b148e3b1c5254bc74996470eea59841b3875523f6311c46c8c53097a0b0415e84cc800f03bc0248e8b0126393c0a280390ca6195444f88a511564c44239964708ee3a242388567024e0d941b388491c5100160638e8b0126393c0a2803901c2001c4528525000a35c40238883249a0d74708833902220044100489d8cae195401f990e86bb031c745852501c2024c7278145000a35c400388a502161eb43cb889d06520d7408880f11202374244ec0930216314471d80471c9e051401c865124ea58a471496191d2500160638e8b0a4a001c45280e100a2024c72781450072194444e8e3b000a3844021966d1ba203c40888329066e49d4b148e631c523a4c1538e1f1aa23b3446b4005800e22940638e8b0a4a03840498e4f028a00e419c8111000a004445e489d80a2024c72781450216314470883392cfe04446e880ed2cda01d4b868d37025d14960498e4f0182035406480cf01a638ec6b88d511be623b40488e2905a202fa003c0c71d16230400380d5019205b471d8d711c520be612e82bf85a226da003c039018e3a2c07080931c9e051498880070006230444a810b1d1e512c0518e111aa231440d281af16b10386239848308ee358c74640c78126042c3d687971506024c72780c71be6295415f8dd101e2024c727814501c2044445288c10216314470886530cae39d44bf94f71c51038615f8dd10126393c0708145021600e43cf87ab0f5a1e94328879706720cdc7088e6300863144b14918524ea0a9c71d8e931c523544066804b2c9e224c443955d1ada388c74442bf8126042c3d6879705f20afc1af85252cc90afe15f8df305f2024c08587030de231440c682b48a4b0afc4ff42f9857e062c6f942bf857e032c0628d511ae200fc02784f52cda3a440e28dae857f024c72781450072194c32b8411082a398c73a8e3b0536065c4bf8e111aa238a419c81e3114e641a070c6510ca6) (q (ReplayFast.packedGroup 6 0x4bd458687cf0e6e250c58c83e1114e4a9c58389bb10f6234c41b8a172dc22c4a4a1c7ed0b6a21b44a149ff8f8a0c54c0146b38b1a114c04385ff0d6525c613e872b0ec5250e3e09809102523b61f088bda54e1f2694f94a68d6717e48ec85fd16021fb457191d907f629fc01f80450d6628bcba08ab30a3e17cc27346b380421f1418a87c930060f744a1458d87f6114c04385f923b21e643d387af0f56163435988bd14fe1d3c57188ed145e600c1ee984d1287606c5af48ed813605c4ba094d515664cbc9f390f1136a2d7caac8b56917b114c04385ff0d671e641fd8043008a17e48ec8a6b1642180457592f5161a1acc8fc8b068d671f3c56087bb117a0ebc3e78ac10f7614dc35948bd8f5e14dcc8486b3942e0f7cc19458d8f5e14dc1fd8453010e17e48ec96a100321bf435996db026264242c691db117a23b45358b21161a285c4a18ac091db1ebc2ff88ec92871f3c1ef991c91db17e453f8ddd15c65d047d48ab2917b1c2437a803f008623c415946b388a6021c37a86fd0e121eac01f80430d66542c15946b388a6021c00c96a107f6061c2fc91d9117a17fc3cc86f527d6011458384a715822a5c22086b3039a072c79b48bd8f321bd49f586fd008a17e459a8b2114fe05c47d48ae315661104359cf45039e3f62229c5f923b20144027805508a648bc2588b250bfa5c54582448980a601443d787a10735114e02a804f0bf248bc25884530bf20154028971488a718042ff8aec85b322f477182d900963ffc813872d0e421c9c348903b08a6122c244902d0d662aa2229c2d90e4e1cb40238f3d204e114c81088ed09e640b2476d02700963ffc16c87210e4e1a4481d872d117a3b8c35984c115511a46130848f0d221b5245ec0471e7a22f4b2944898916122481684c1204122f60238f3d00963ffc16f901a89ff122422942d9808e3cf416c80bb008e3cf416c80d701b601f40258fff09fe08ecad281f5056513fe0238f3d05b203647fa80db2006012c7ff901b06fa105480442d9808e3cf48138dbb1b720b6427f80968d671acc3aa900285b3011c79e804b1ffe409c6dd8db905b60b62359c75100963ffc0238f3d09cb0b4412e91e288c31f9c9df42bd8e2e56da02dc58700b60af46d181a51b6d0af602d8587057a06740d58dfc857b016c2c382bd031606646fe42bd80b6161c3d587ad0212017c15e87ab0f5a042402d81a508c207246eb4461834a017c6bb42bd822e370202fc03f0cae195415e405b8d66161c02d805f0c6a189c6fe405f819e161c6fc86371d5d016e3cf87ab00b618242cc405b8d66161c45e88ed00be118402d8da30c5e36da230cdfb0c5e3aca02fc001086e1c0437884e50c5e18b4700405b819a030c2c3805b00be0004328865312e2359c6f38df70eda0be42128571217a11846578d05123611044a185a892e318e43178ec291db22f435980cf0b0e1be43808df91d52186428148bd8d66030c06780010ca6195404996b91b6635d47538ead09fa3aac2b781cb1ba6031c6c9855714b11ace2c38d470d66354c4768d55019222f469f48ed8c6a25c245ec6b31aa622f42c38d4711da000421b8d5b1a861e7c3d586530caa355c2cc856f2d7235740e58d45018e34c452c48bd8b0e351c31188bc92e358ac04948bd89fa35540648d3e913315bc56446b39a861acc44c85871a8e22f4476c62b1ab122f62ba8001084a016c02f84371a62355c2d496c1128522662c38d471ab618646ac46b38b0e351c0d08d588b0f032c06285872c8634fc3598d4309ea07146ad46b38196161c44c96430eda35740628d3f05f2352c2798d530d0622f4027966d0d6522f600086510ca6010c594865f1a911ace06585871a8a161c06580c51a7e590c27a81c11ab5161e0698587113222f40608bb91ced161e32b8899018a194c476858712fe35ba2c3c0c511da161c6b9800111321db46bd829d1ad2197c02f805d1ad61a0c3598971249a080a2c3c0c511da1e7c3d5809309de35dc2c386270b31161e062889911da1db42458d770b0e18b49d148ed91da066427a835d1b6e071475e49218fa60c4cc9248ed9132024427a88ed018207046e688f185aa02fa476c899018223b23b6c4990ed923b605f82d51cfd226606888f113fe034c71e8899038a13d472148999b520d7427a8dc90382390a2a9cecd114265640524227a9ae5aca030c4772621001623d931080030014ba280052ef22da400080611d6e22641268e2f2cd6154a0b6ce31053a4e42030c00100c209345b4822702da0004030825316d2154c1be966b1c1905b60b68e311b4e06f46e281c31ad625a4713416d946638c45198e27048a1c0c3d686530cae25fc1b195e906fe4e441a683d91b8a100c0df82d51ad50186490800100c201745b4800511da4a949b282270e061bc46cd8bfd2c0e0ca41a68d411aba0ad4aa289451d0635340b695069a9b36f472881c31af625a606d89689a83089c5b4800117fa581c1a68e6d053a104c7224bfda722154c1be8e82924300045b488ed044e58d49c881950aa60e0c72896352722154c1c182531b4a06f46e148999d6e094c70a400196d200144768227008a000444c9635032a37540de8db501c206b441d48998002226474d8227000a23b49528ea701a63adc32886552cb2365401c955d1126115c25c84db1242355a000c0050ca2) (ReplayFast.packedGroup 6 0x1dc18480750aaa29da2c6c58d0f6e006403b801b06ca08ec47b89f5008a20dc4f7871500ea15fc4ef83dd05021c843b1458d8f6e011497389bb10f64f6c2c68837133228243e2804100862a7403a89ab14be0f74910458da5ce26f4473873b00ee006400d836504761f4c33187150b1a088cb3a46638f6e17961f294148b1b011441b88f7165115561f697ce86e30c345fe436f8f6e1c649f79238806b2cb42c68aa68033250c2f28041007e00d4021804500320ca4469827d1496506c85f8a590aaa29445a78b3114f21f4cba487330e1e0c4c4df89bd138636fc4ad88e710fe0fccaf997cf06b22ab4178839d291625bc3ae841f06de0dc43568513027a641a2aac019217e292c46987c5128617943db8b470aaa29dcbb08a488aab00642f288d3217e0114a0d827d128615544d491e72e9228d452083e107e6198602080432f9e0d64178839d0cc115563db803f0086645c9ed83dd07c257cc52f407980860114392867a80eb1f4c1f097b0803328045dc8a4b0aaa341452c85e500ee01d403980790032634c6a889bf137636fc4ad887b0cc528f69a6884c8cc71c3c13e89430bca00fc0218d531ab62bbcc9f455594022ee403a8077077234fc57589bf137a26ec6df895b11be239c51e8d550bca1f4c387873312861eec324881f057600fc0218045061a0e7cb3a98ab1676155408790c90cc63c14ab8833b019a5a0a59dc70f0082010c0228f9b1f4e0cfc32f83dd1ab60bc4be74aeb8bca5d2451eca5914a128064a18bb90f76179438a92d91352479c5258aeb16765d2450083e5147a15fc5214a3d8bca1ccc13e92d91362256c38a803f0086011451e8a370e5a0acc178875d0a1e4e5251ed2d9135e24dc4a187bb0c92179440f8441323263c435094b1147a1f4429c89b706664da259dc9430bca288c52483e50fa60c34bc4951528f632445894aeb9352479c2f2807500e601dc03c801915d64c7c6ae92f5167535762f2807700ea01cc03c801931a5356e39987589aab296451345f18e3a17c25dccbb91082286a5dcc8411772355452c8b309aab1794399807500e601dc03c95591352479cba48a410032213235ac7bb0d69354e35086a32aa62cfa6a8c8d3144e0f74b7383df14f12be63f0955323b608e44069541072d2bae03b807500e601e400c85e51352479c98f8aeb31a623d403b807500e601e400c85e5284a2be2575c5e515ea292cc578b3a9287250c52c8adb15d6234c50787b900ee01d40398079003217945258ad51a9f1ccc388941310612bae4698a0f07ba0f8cb738a629507087447b4a5780922a0a4a1c9430086011452b8ac694771f7435e880e92e31ed4427494394762bac4a1897114c5250e4a190bf15b6283c1f289aa92e3179401f804304fa292c56a87330e1e54ac56d89710e560fd41ee82b3141e0bc4b414aeb95d617e44d491e70bca28ec3e992a70bca1cbc399873715aa2b3c47b86bd10e2149c3b887790dea0b442844aeb9352479c2f28973147529ae4228a6b0c022baa6a6c3330ac5351616783968ef70f943bd4d438942500a6a0c049267d34fe5258d049a63534418e92f504721fac4d24d0594b22d3a5fec64926d52ee65258b2c95df0bc45774b478e1a1c5438893eb16592cd6388883496431c648574b01839a07247fa4aed9eae072c7984ae3a08a539c7f645e5942e179255dc74d0c0d2ace3db8e5e943b05c450e85c4942f219c9bc45e594b22b8c50b8a2f16be01d40398043008a01dc03c85e526aa295e3e191f88bcb292c5ab955913524ae44d8895b04fa00fc0218aed14ae179455d98f105e22acc577c72d05652bb61f28a4b16ae55644d4922d1362249c388827d007e010c1cf866105e20abc15983ed0e5a29fc559928f31e21104c674abb96ae1c4403a8073008a01dc03c80190bca63c43ac8ab30dc6552c8f78b208bcb1a84aa985e4942f2b8c04d8a17294a2d7a50bcae310822cd413e90bf14fe0f84021804507e625d48b284411565250e1f7897090831f0c4a148198f764f4a2f8c86b2e611636392858c8bcb2d5c3518b468b1b1f0c9f54453861e1efc38c9408803b1fb43e283152ffd00662c684b131ee17942c680192d42114c04385f1026220642f485f923b22c042588829008601142ef85db0f321ebc3d0801d0a4e2d5c389884127662d1c50b8679166a110435191a70aea408a50bc6d512871c9c9f5484182ce010c8ec9553293a46fc40683fb14fe026c31f818d24a221045178b5f0f7e502a00ec74f003a140c2389553237e203404d863a8bcb114c043858d0bca17e48ec8ab30c02250c54745e5807e01142f248198c0212c43a785f923ca17a43d585df04fa20649318aff0e1a1c9c3db8aef25ba63c4c0a8af49287631c2c645f18bf2476422980870b1a12c4571860131ee2aea2c6c453010e17e48ec96a10032163450b85f10bfe2b8c2ff85f923b22d7c3db894329a23c8c53f49439286061a554c71125b929ae2ff85fd160117c622980870f8e0064b50958d030e163450b80450bf247642ff8a7f15c62cd40b8905f088241842f88ab28f8f1f1cc3e4a178bf24764590860115d6285c52cc3f912e1285e58c91d916424bd458687370f9e234c50b8ac10f7e1acc5358943850e0fb4adf46b3861e0f8cc27458d88a6021c02285f923b200641fd858d0d6629ac590860115d6))) (q (ReplayFast.packedGroup 6 0x428a485c51f27c61414b43956a91f348e4adc896e8e3f148438f8741094e137421b800125a123a628084fb0e150d7e3e2835e91a7160ca21484182aa59dca9e812f026a1644ac2483d8a025bda3fec0172d5d111e2128475088d1f1e01b80c310f10e563f0881487230e44a5183948f671fcc3ff95488edf032cb59476b87d252fa3b1c7c511f11a3e8508415229119e60aa93fb3135198e1bf83630f8a626a330c03b29bd0e3e1c7868e86c31f1418d83608acb063c0c6815301fe04bc29295ed012a0a26b73920d030d027e14480bd013d15762b287810ab907c615782b503e2086a2c6c017248a508a2aac017010e4d2c135881089cf005c074923326962042256c71b0d8e54fa03cc01700a24dfa03bd1911e2e13048c340738f6e4fbcbd54043805612b48bd9850803300f4260847d2611005e021801900e601dc184801707e65f3a022c9b11069006e64a9558802f285c00b804316ae0064022807300ee0c2400d4069833644ba00dc017003227f400d8b5f2ab226a491696850aaa29fa022c017145e18340348045268101a600b809b141d011600b87db145d010e00d872110e201a201ac2731e25006e00c807300ee0fe4be784e10611005e00c807300ee006c1848035002d01063e0886d27d100fe387873b26324abc96b40178082006c00c8073007e010c03b80170612431c2738ef4802f005c00d8b4f05e601e2020c01700362d3c03c82f30b1a005c00d8b4f003201cc0208043008a01dc1848fa50cc2289c19d8339083221044858b3112b61c3cc7c8d5a8cc30064039807700360c2403c8017169e650442288d3217e10122c6c58d09cf005c00d8b4f00f20064039807706120bcc273804500823e7c7d1862d1f4213042f98aac89cf005c00d8b4f00f20bcc00c807300ee0c2400b804515b6139c3308557222e17a430b8b190bfe4462330c045222a449c2f9862d155a130489044e7807e010c02288070c521ff4319867909ce2cc45568441222d163600b801b169e01e400c8073008200fc022807706120bcc76b8efb15b6155c77f86291e010fd6187952c80370fd400b84e12f9e1c8417880690ec61dac3b7801b050229e200dc4e100f21cec00b80190082006c02180770b1a289c4698359047629441ce88f70fa623a459f458d80f209cc39d8017061e0f7cb42952d11f61f343e792811cba2cfa270c71d0f8216321fac0790e76005c1ee83f907ea09ccae48a5111a6289c187952d0fa21f3c57f9329167d0fd600b938080f3005c00c89fb00f20fd4270871d0f8a1636435883c87eb01e400c801713f60064039807707ea163203cc017003227ec4eb807913ee1c7433083dd00321d8c14083df13bd198600c807913ee005c4fd87c713de011427089e510d645942208b6f13c1138600c801707f227ea03cc01900e601dc3a88309002e27ec01ac3f92f9d005e01a8751002e198c00b84a7006a005c03c87330f660f74c8b89b112b61c44330872d007e0114270850f27e91ece3968711007e010c02282af2fae0bc4270850f2dea611a330c0190f66198446989d68cc300644ef80352dc226a4916830f07c6005c396875100e600fc0218077078209bc33047b38f66005c03c8019008a250c4f289df13b60c4c3e995152a9627b24a1c7b3140a00d23d9c017006a1d4433140798f661edc3da8079158d198e00c8073007e010c03b872d0502198618482b2802f198c85f8017128600d43a88a87146e1edc3309738928700d446989431412279c4dd98d325524b5c3e88aa1151e17fcc3d8a9693cf00d443d95589287234c00bc035002e26ec43d93db2ab2283a00bc943006a634c95492d70efa1f444f38af514d617e4388801900e6005c05f87472c06143c95849e78cc617e42ff89f5159e279c56049f5b18e2c34a5886a10d7663c458349e78ca648724a1c663006a1c4400c89e113ca1edc9ed89a923ce4b74c6992a913ea17e43e8865313ce17fc90e89ec8cc700644a189e113ca277c9ed89a923ce198c4eb830f07c600d400c89e50f6e1c4496e878513ea279c42089ef274263c24a1c035128628165028a63146a1edc9e44a05806a27fe3888998928700d4388894313330f843564943928600d453193db1352479c4d8895b0f6e1c4496e92a914ea1f4453393a12de5250e01a871114be1ab4ba783dd13fe2822331c019006a5d2446989da8cc30f7400c807300ee163618497ce806b163402080430cc61f149128663008a506c39089990e3200d400c89430cc2277c537873b0f6a50543e988d3146919864cc871907e60114a0d80190ec619841378f9d13dd250e1f08a628cc7266438c80351436288ca8887210cc60f743b1828107ca2812331c0351446286c4cc8719106226a4331894294471ee45074a1b806a00644f24999806a16344cc8a8694031cf4c9846ad84e63e722c6cad5006b00d42c687b70d5a00644ed873b00ee006c11d8045106e23dc5208a430e2a1f3c45398f307ca41dc51a46ad8cc6234c35689a923ce1edc00c92d71286277c4eb89f507c20c3c3c2932913cd250e8f392d70e765e2c3e8894304e60f84992494394e64ca453346ad808a20dc35683e5294d1ab6ac58a1a8cc71c849af40358b1a00644fb8a490e7600d44d491e7245a21344698a23295a3244bcd8b12806b4f6c96c80348b1b00642c687b700e6) (q (ReplayFast.packedGroup 6 0xe7440b477f8fbe5742394c60124691a5601b803d291917de3a793e2878b00ec01c83e330750e662fb839916160f149098b3c8bef0f141fc8b3c87332b341cc8a1f0d2a2c9c3de83c5167a217c54f85f70e521dfc641830f007600e429d91eb127a238c1a183dd10851a561e28b3d10be2a7c2fb877f19060e6450f830f007600e434a83dd159a14ec3df91eb11c20d0a4e7c037007a00e478e81a91f81217e1cc8a1f006e00f4250885f0996249449b89cf13e61efc56649f3a3d62b324e7c53b1599217e1e28b3d0e2e2c9c2fa8a1087330f1459e83f707322c9c2fa869487330f1459e8399153e00dc01d8da48eff0f1459e83f10e562b3442f83992a9e1dfc54f89f30e2e2c9a42fc3c5167a0a041f88037007a00e450f885f153e02d42fb933d1dba3c74b3d952890bf0f1459e8acd0a761efc8f58939124e00dc01e84a109961c4c9fb8b388eff0f1459e83f11b5200dc01e8399153e128426589232572249449b89cf0f1e57943bf81670746138442f8b7304de2ce45a291dd15e536a61e28b3d07322a7c01b803b246e2c9c6d2ca63159927ce18b94868f1f14ec8f54521926e237c8f5878f0685131638a89ab270629d21e2c037007a27cc2908a9f0e320f146d48b0a808b249c02243c5959a12c42908a9f0e3227cc1e28b390e8200dc01d803d00721edc41889b1135e36fc493893711be19a42628563136e2c9c287878f15e60d0c3078a1f0a065ad4a0d4521878a2ce42908db3159a27cc3db853b23d624dcc0649f3878a2ce43a0803d000227cc5858acd1b462a7c96898e09b471edc29d91eb1272249c6cdc037007a1c64a464a75807600f43da866893e70f1459c803d00024bbcc7043c5878a2a7c56693db135e24dc1e28a9f1b4a2c2c01e80390f6e158c29b91e4878b1d4453a8c831b460f141f18d9b143d0f1601e80010ea229d46418da3161620a438884a72b0627cc39689cf0d5a2d143a586110e1609fc1418acd13421edc0b39917135248b41e24a7594ea26c46d7991707ba273c1f2809d143d29d66d7895b1b7e129c388803d000200ec3348b270e4a29d44f9873528a61c443ae850f159a36c46d9d439161536c629d91eb281e00f401d8e57164e369454f87511b46320cc2387b9187e287a6d2c7511b46320c3888037007a12842658923124e4ae44d8884f0f021ee42e48a1f02ce53c26d1cb390e22368c6d2932f136a20c46d7c7b71599368e3888037007a368c54f84a10996249c4d893db15993696a5a89f316721c4401b803d1b4a2a7c6d4c4a1106a4ad42654da5807a0004ac1882725fe2d126d1c9cf007600f41f18a1f1772395c5934d9b96165fbcc704d9387ca0f845dd466384ca05543314d91819a09249b988d681c3561c19d88c1114a002200bc01701c1363e00b93509b13005cb364d85802e5be26bdc0171c11232e00b88ca8d4f005c3534647802e191a6bbc017326d35d600b943a9ae7005ca744911802e24426b8c0172661112e00b844a9adf005cbca409d802e02726b6c01728f935ae00b93f09257005c4954d69802e5ff26b3c0172ef5358e00b982e96e7005c5b94d5d802e5e0a6aac017227d354e00b92449aa3005c8a748dd802e237269fc0172ef934c600b97549a0b005c9b84c95802e5daa60dc0172e752ee600b95f496df005cb804183802e060a5afc01726952d5e00b969a8d27005c3494b4f802e48ca5a3c01725892cfe00b95cc9677005ca754b31802e51da596c0172a012ca600b93ac934f005c4d34b19802e4ec2589c01727552c3600b92be960f005c9a74aff802e490257ac0171cc92bbe00b8e6e92f3005c4bc4aeb802e4b7a56dc01725852b5600b92b69343005c4d04acf802e496a019c0170065021e00b8086958f1cec4bb4aad83122ab2560cf012246130488b4aad831a062ca4c8871297e4de420543698e7e0da2553c0171c1228d2550c0170f520c94191828128f909061208bb504c2205a3a2c7ab0f421e9c3cc9840847b1d343a2823c953b1c6495846d9903a1b62030c04d00c12a5e410941c8aa7032c2a94a55809a2952547c31729052a1e1f98e5894ff0f8c9914a798fa2649253bc7af2f4d282601d99068fcb182c3f247078e0e2822502c70f140929d641594368ed312643b44a738e2a54aa537c7b91b11296e24c8a5a94d71eecc6c4a678e2e624a531c7172b69297e2fe930e94b31c5c80f4a518f8a4942004c13b0011292e078965c8ec70c5c3b1438f84c20e3a04fc4b3013d23c606d88f094930fec6984a43848e5b324cdc54930850c86190899a94831f14a5b4a378f8a306a51ac7c527f128be3e2959c944f1f14ad6435b8f8a0d6a16cc04905b1230e3e288c294471e543cb87990f260d5250dc7b72a29283e1f597d294131bdc8f94a058e624c624fec741250527eeb10925c93ef1fa4aeb49f58f8a493a4f7c6f530211ae638d86b893db0fccafd475390421d4a052c7012e8500663e295c4801f005c24d826b1cdd00260778110800713040048893014a000c0078018851303e40a8813128c206540c9828893cf59dca9d438387064ff2030c0d300c11dbe260876e93cb42848d181c71ee5278643d9201061e564c36e83c093bf63bc42743938fa25cb2081c39b0726040cbc949db8dd61ba4410853b283a60da4ebd03903923dfa421c7c11085250e77890a90982) (ReplayFast.packedGroup 6 0x17600488a5112a2304104820700ba38ca619c7010df2141a0fbc05303ee30cc11d82fd0d86021a6c7c1ef0d1a014c24a867130b22b6cb4f4d73ab0a57726b5c5711ac303bc5644393861e0f7c3dc8392987f1d24bda4b01837e2c02193c029064d30ce0fb823e968b1f4c3e787d118652cf65d8831317752ce606d8086965f2cbc76d80cd1f412cbe06780d51dad2cae5958edb01a63b52595c0cf01963e4a193c027064d2c9e0298261010d2c2e2c0839695fb13fcc05845895e71ccc3e892c095d314a4291808695a71eec3df8bf6959b1eec3324ac5a0a641a43aa907490871a844214abf805e00c41934ab99fbe070c7a54aab8cbe1204a824aa785ba4d6a1f8c3f100812a9636d87810b852a6e3dc83e331452a56c07993a94eb53bc80e485b8f8a0ebc40843fd87fa216a536c5270c850f0618783df078129a6018802d0aa1299603d83b894c30c34410853f132f04944cb88e529812976b738c2c947f1f4c1f083132f125c944d4993a8f0b1efc1878784947318146ae4a1fa05e13047724a1584ce09b41af4a1381760bf4c2d4a11973e30f4a3f8c82941b4a9c90194d4940709fcb7549f98fda1fac9a149f384d2099415749eb806e033498849e3a1a625ca4f0c3d912261eb41928d6c93a70f8c4f046df8dc61b7cc1c49d1ad1e1304ab749cf80a607bc69f49cd8bfe17124e5c6510f861ec24dcc8f9283241ea4c8c7272a7d24f618a835a924b00e40a180d110f123b60cc920c91c7098c1ad4847908e62ac4dd44e78f821af44c095e330264ef4407849702c6139a467c64906760cc48778668909313fcb40939b0b291e0e25095db109d05960ee81648e3f233c3c1991687330f841cc469584b65ee227cc2310d823872259c7eb0e8e604cca1846f296208dc13084d7165212cca17850d0932037493c808689af52c4ca18261046e11bc3f58747302635cc2ca9861025a055c5758d8f0a19112e1f494f105020c5c3e58727043241021ccc711106a26c44d489b5250248b4a42434590424d821a0c4d7015e35aa022c34108960e641a284f90d2a1a8447189250e6e1f3c022871f150a21c4b84471f807a21244768a9b14da17cc38f492590e20114b848a171561238e1cc834509f2238a34ac399068a13e434a88e396561c543da8a7512ce24ec3c78ad28d2b0e641a284f910e2623c0228a9b0e2a1ed453a896712761e3c54244f9808a547455283c590e213e21a2c39911c61c443988045007600e434a87b907ca556426289b1135e26a4562932b12b6237c8f387c3068a0d0c1e29527073a0c2c3c48a611472249435094970d0e278c10e83fb2a4924963f08395102216d44338ab91ac22b8234ac8e3141a0fcc5068a8513961a541f08bb9098a2b12471c7b70f1e503cc23469593962a14506809d14c1011640e87190942368c34a89251246249c49489191362264453a80450e625bbcaac883504de0f7456295a91419011638c8695124a246453a8da3008a0f945698ac52d9e28323bfcee51e4a15c478f456184ca0ee22aec3e1254e26ec900852190f620cc3c189b888970d041cc844b157e272c50b8ae10f9e1cdc290887115a61c4455487b9141a35bc530959f327514862f489cb006e00e47948fc9035234c48be83e114c1112e1cc83410a4215741ee83e10ac2238c22597ef1279112e2f487b70b3a112a2b0c7b7139a29a450a809d152a1c6450b92dd163d15763db803d00721dfca5389af135224dc916855d23d626dc2d085370ac2642c04d91e515d2285458f949f27b228fc4e989ea8eff1edc01e80390efe26dc49b89ce8eff1edca5389af126e47ac29b877f139a2ba450a87df07d62a9a3bfd791300a284a290c7b707ca273c01d80390a4115865348a650bd216d43bf95c72d6a15824e7c9af294d27261d78438927b285c53e444b8896238e4e28d311405112e01b803b2fde29744e484ab2fb602d4225858d042a3bda2b0c03d139e4582022c719008a1a521a0cc79068215845a685bd13a2199a470c535060e1de2333c72110e243846bb8ea48ac32b642da8afd0a7216f42d089d1073200f401b803b0072199c4df89bd1b7e24dc4f98561165e1efc51283870432506c40386cf262602c477b46678b6a2bf449e839886830e641a08ad88bef30d492f832515d50d0650b8b5d11c22bf41a08b2f0f7617dc5a688710cce1c844b38df512761e3c17f9769162d17de01e89f312be479c96b434191c22bf45088a4f11c626fc4de932b11be0d0451286090fbe285c5ae838728361a8436695bb1f6a53fc4fc845b0bed28464708afd153e28943df87c30c121f7c393951d1422084433d93af2a7d28464e88037007a54746ae8aab162e14ec8f589391b7e249c333948d0e262d32470ca17007a00e449e89bf137a26ec6df932b126e199c5a689f3165e23843508a1f14222a7e1d792bc943f1c9c964853916ba1f3c40f864b007a000401d8a4f31563ed451289f9043209f4bfc8b170bf648e45559583187e101c70748e18a72285c5ae87cf103e00f401c88e1149e09ec508ca250f7e26da470c64b11c127ce3dd95988ccf00ec01e887109f21d0459787bb29b6199c55586a12bbd24f650b8b5d0c024c7a471ca1725ae2d721a0c03b00720e7c18687bf06812386c55838714491ca6300812525c21ca242fd8632e2513e636384f89087)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d4e2ff8f449ea3013c02a85049e9f08dc0194f4b9efa06fc836430186020c0c0434f47a652320a183c305060e021a7a2c9a331ba26ec371979a954b20d455288329e834b5c5cf4f3d8d8e4be279cccb90882345a79bc3b5010d278e1cf89e29e671aec6e94f2599ee32646938ccd2e823002271caff271112a625484e29e433dc48314eab809e3aaa254c4a92fed2206388888085970b2c16b870a9d273dac790903503863df272fd70d183537c60e68f5096033dcc80e81c920c92bb657597f295732c045768ab9038a397a6b1d8291ac536967928df0806b0bcc01a4c1b9b4a3a4cc584aa18e4a5532057c7ad1541000e0678002808702bc02141038f5e040a160c477058102761f9809c976b3ccc7a749f78bd2306a26bc4d713ed090e5da82429c3703340544b0182ce2c02700c7151c0137de42298f491db23b490444e78e3a139a6f3c13b1bed1b3e0a18de684b7034c70d42178d9e085a11ec25b047936260278d88933712bc4cd4f358e2e4982798c73528ad380e3a19854992b0fcc64a42c1819e0b02359c7b90d6535563dc94e49aa31f146aa4c1b90523542384c709183537867018de103823b22797d01920c2072c8cd4f259d0207046e74f2399061a8c6464f21838a071c79d4ea39d46465278fc1c1038e3d2278ec2a703f13c5e41a87b73055392e13381f88d1f1a3c8894115822a392a113c0cf044d3c4e8e391d722613c3e8e18f27098246ba782d2a9255e356a32ac6550ca61c0437c98c09dff464c8d091109de75d4c20542fb85fa0bec0434243ab4a090c18c835a842f085c4c84ee7ab1e1d72770cee71dc2072c7794ef79dee413c7fc81cb21753bde77b81bd038240f2749c1c7038a3cfa33dc2110cf536967fc90bb039e3d62553cda500b1025e55380969ccb39947494efda2c613047874efb894201ca77bcfe3038a41ca726ce4d1fcd3bd6c8990969cdf2dbc929485590aa39ba776c0c501963b4a775c5d52f453b9621685509db35d1c57144a7894e5c4a6b2ced922651b663db86d896331e5c3d687ab1631045e08b8d649dbb1cb415a4edba07e40143aa902e9db3437c341911e9d471d548d24dfd9d463b640df8dfc9db33d1c0de8f389daf204407d83549c4710448a949d793ae41ba6ffcdff1c453b569e890649da313ecc964ecf82e2501a756d1c5225e1d548ea4e0f9c1e3ab47a681c31fc53af617996f09d5b06fc0de8f3e9d57036c2aa4ea39fde3d4c0e49046943b14fc50e4e9f9f3210547d54e3d9c7a414a74ec6c5010d3a6e85590829d332c9c16f80ea89bb1bc438084dc9cc71eb43d58e629d2b2dbc9324e939fee42e40e5904c9d1b0f845de4da59d1a3692748d07f2122103c8434e8f89265b62730ce612cde37ba746c49327d93976bbb8e709ca300c411d423d83de08f2726ce5d038a06f4828429185460a42725ce4d1ca2430412990fe9bcb392c6f24e8ba4ea0e5a149c293054a1c2a44dc89b2276104c87f4e898de21c0c15a423f871208fa714c6f5289938363779834855738347144295852a512214bc2ab052d3a1637a97fa9d071c44ae987b9322d061e01481869ceb00e401e80371db13706b5b95471b81387670e8e749c5338a47c2813f1f1d39367288e4c9cef012c0248fe49c3b034470e4e759c3a03540668eec9ce300aca444e6f879e1ec2732ce65037a070481d4e659fc207148384187805a061a731c10915a925b632a896c9cbf071c7974e4b9c9644d420990f89bcb41f46f2908488e3142428284af08e139160248e449cbb3f4c0e090029cb706f40e290629c1b050c7064e598162021a728c257049e095408a90ca9c9f5adc01881ef2da5393608a8e4c9b83195c3d84115822a3702726c25104b24312725c411082a440a44dd095082244223e3c17d006502e63e3889b01713916026804b1ff9390e8418f610386401271ed083037a401271dcf732142070c80e4e33819e030c7bc4e2b80725912714c145028604ec7f448ad9e4222b47bc4dbbacbe028c0458f749673013c59c4ae395c636ea713caeb2e25388e841910b08224402710c3670751387e3e283b51029387670e80cb01a63bf270eceeb019e41f270bcaeb245d38467088e171c37033c0648ece9c2f3bb40618f529c23032c06980c51da1383e8278f5903923fe242dc7e110b538360a4813d1f0d1d860ee81df010d1d7e3b086d70ebd38260e591309c0326ac3da95129bff0bc49d48413081e422a6f4c1431bd107860f082249bfb070c7ed4df380a637ca6fbc0ef024d37ce5b7803303de494a6f4c14702763fc26f3c13d02963e2a002c04d00093796207908e9bc70b7cad24ddd8fe204c26e9c7271ba31f0c90f4dc9833a0ad24e8c47d084a27426e2d0892102103c849434b8f8a0d2c3d84dc3986a101a6e0cdc11b86095c12490e49b87370486c824d21fd3706125825904aa43726ded0e704924402223d567088d1ca63e887289b773f5c82281c31e852b8e57181bf037a3cd2580caed160206f40e08f3c95db36ec5808aec9b773d047e781cf2095004e25f85570016004c4e84db7a38a3ca426091b29b67094412a90c6800711f40014db18c1a51c26b8c7c31ae136be2da939292232194488498190e22602273c7dd09cd24860b889209b5318fc31d87fd82be039c3fe45c58a7e17f42e24da58ca24f52103d45d25cd) (q (ReplayFast.packedGroup 6 0xd5e0068b2b16d20d5c378846d0e060aca595c46d001a3674438815b069e064c93d88f304d24f9458c82f9022d2c663cf87ad073658e408b48f3ac6a38e2236c1a9001b1dbc236800d03363562006c46d001a36740d9861716d22c6447982be96332da471c89a787e658a23b7c00108fa11fc7534585a6c61dba236c197035e1612006cd9d1012003423689a694870fac6c2806f00da0ee24d3c001086e591c6ac48cb8f3e1eb46c283cd23d111b66ce88670df21c0c3d686530cae0a840cb846d2c02232c6e182e69197065c1edc3db0edf101473c43db832e0f6a236c2a7054211b40298a33119511b615382a10df21c0c236939f05ce0dfc465446d9b3a065c1f688670027102473c400d800210dc6ce88092c8e161c433802110e200f430b819b035e269c14d801316324e443b7804b001a11b46fd8e071981003658c8001086e2024b2380130536161c1b283af001a0aec5214b198f3e1e9402982f914662c62006c001086e591c9c8800d0edd290e134830900d638ac73c4587acb2598a009c0010b0e2cac6fd8df90026351a006c04b000200f444188851d9a23241128a43001a384cb478d48934f06bc0cd8001086e591c01e86530cae38744d396011c621dbc025846d1bf6360c7038e4688db194c32b96010ede012cb2c846d0ace1804aea8db88edf00046a58e2f1c5a004c6c3446d800200f4441846d1d9a3a9c6ea876f1aad269e0d783b1075e269a6acc0011d663aa46cb80131ab1391e0a38cc09b3b19140d68645035e357e0008eb908fe000475c8eaf1b3a004c6af4e2b8f3e1e941b196391631381e00084371ca5381600084371d72381c7578e471b3a051c06a8e051c5539e60008e791b1a58cc6e650dd84ce651a86cc26706b53606000803d2c5a11fc02d931112924ddc6c091449b5318e44078da91025369e02580491b4d434eca583089b03155c6c04e05849e0924702485f8e9e217a775c20f051e35b2430c71d10c10e2e20484070716616a6deceeb1b79432e70682af1c524a8c10d401f8052007c01382831ad943263b28290a18b1e6c02c969ca17f02fc5714fc7849a00127c8c6f71f213e563a097170eed37a62cc87930f5e2cc2367c27f03f10ab63678de885330a64156870a8b3f00cc594859e965b165c02a8b2c8f271e4c3cc85989baf3f1c8e58557236116160008d971bae58cc75944bb8b0a12ea7c2c335141137a66f48f9502823e12240d0c5217e470424091a8a18b120c23e84852359430636197b2a17f11fc24391aa8a2f120c28b935d12993a76227957c8d871b0c74e4f8981362f82395d6610e55299612f927c929b120c2d7472b85021cac7068e290e15228e8ba8571202521ae03e8a648d63051c7c441f18e5a07c22b4c5691145139e435873d09cd019e0338883129a21d40fe86b0a17b10dc6e9456b8ad615d480744938f861b346e9849310293e8629f8fa092a314fc4a850b994b22fda857c09b19c942a60b38782a14f1f641b850a381362e527a7c7eb09925a5c2358f4ea12b26ac662508f8e924c6a845c09b1951422606796c6a10f13048da45e78bce17c2437c86f16a93eae3e885fb25813cc61428faa8d8b1f1484344678e8e119c361931a84631f743628230845f08bc36297b29d7b0bcc3898f3095fb09cc75e436b86d62bf2825c6bf2095421e79b8812a01b45a48b3856f2019421610c993ca1031edc3da8c6c9317262ca4b50258ade15ac812507d8e8e5eca83bc7a3102541d643e89b3299d41c63dc8b20a0db26f44dd97b7152d417e8bb90150ade45fa828c7bb0579413e29c89dca09b0c3c53c504b88ce13224eec7bf13b9032606496c6a08f1f641899368a0871d0c17f97989b8b3fbc6e2504185160c8c0fc40b9808e02e237ec6f901261432118c2312d2d1bd637a86fd0ee13bf677e916ea07f1e8c408503b8f321e8440844eb89d661ca751cea322253fae82181cb1fd53f5e7eb909e9fdf3fbc89c8415220d376e7f690449b7336e46ed4f958d9e37a47ca502f807251045254eeb8496095486f40c39dda030c7ac4107820e3baa1a5ce8906960aba459d7c9221d1b2e9eb827d2c1105de45981768d931b2c36480868913122457f5027892250aa811c05102aa2bfc09a4aa188aa2a84a15501f8122594c11980329a8b57843f08d449c6f1af471b50098a065c7c28250038fc23f4a7ffc2cb081136e60de8db89fdf104c20890fc9faf3fbc72dce5b1fad1fde40187f70f613ff60a381109fdb072c7f64ff98fe61ffc0aa96a89feb64a48894ff1a2fe104c8984fef837a406a7f4c20b03f13f9e3dc93c89fcb205c40987c32b6519ee393867a9fc7116422b80852cf13f8621696129fbf473481c857123751a2634490a69fb71d3c9eb47ef8ff61fbc3d84fd98f6e2f821c8c7e107213f4e3e295aa9c97392cabd4fcf968a212a5edc7b70f6a1ee45ed4fc18922122c21a420d841a0d6a7d5c23505d13ea66788cc729b634aa7d3c6f705d13e86399983d0b95277618783df13b93e7eba39594877f0efc9b44f37876e3cda7cecd77101d3e6e2098e909557094c5554f9384fe00ca745d82d0fc209ec7454f8f90524c127c5c7e127393e1e39092e29e0340d4c0f906c9de33c0483f80cd1de13c0606880cb1e013dc624d84970ef13a86000848108ea3a827b5c04f022d3d5e98f85191905) (ReplayFast.packedGroup 6 0x1e5c3cf880f0042133402a8051002e188c52d803c802f024c000843709ba00840288055099a240400b4093801a0084266805500a218642f9803d8b36005a010c03d001a18d4010403d807a0084006879f0f2e188c6d4403d801a18bc010c00d0042187c2da8654804300845b487970f3e204c01e8093057e123c00686252c6d024e3788b69001a1c0c3d6809324ca58a415840938e061bc46e4405b97be2f4c2208bf4804300f402d80931af6191c0638809001a057c3cf87ab10ce189401081092cca399c13d9635080e06e49d285990d150426134800d0c8e00f40af87ad053a06740c580ad13ea495456a8e6306420d8c34540c78de21c0c43382b50de20034381819d0316161415840939d86016e0068631001a06840d28d5e807b003401e8635007a00343cf879700b6024c31b8810812700f440581171d85016e01e800d101a201c007805b1bd500f6006803d012618e49d14093801a00f43cf87970ffa18e4409403d801a067c01e82a1022e042201ec7030de2024c3cf8797102a00f406341098ede3562049c00d033e042404987ad134e0d7a08bc1a700190426b1487030de2031e15981a30019024e3b7800d0ca6195c3538809252227540498329069e527c1a696011c09024e00687030de2581cab2405f87be28aa02dc79f0df2194437886530f2e1ddc86e8810801b016c00686330b6a187432a405b9d860034313800d0b6a184c32a403d800210dc3cf87ab0f4a19443cb8265069a3702009c29d036100363d6800d002600f45b487690102099c02d97eb03260d6a02dc03d16d200343b482670eda004c38186f100b60d74159405b802600f45b4800d0ed201bc3cb879f1026219c310862d1b0a1c043d585db00420984b15952f1a9100f6009803d032658d40c88e66807b004c00686f90e06031c438810901d209a4184803d2bd228cc6c482ee807b042402f800d0026161c063886d0c422024433802110e209a40748309022e06ec14d870100b658ac04989d51d42166c01e82f90df900f6000803d2722220cb62924d1c2a38bc1018eb6822f09a438087ab0bb6000401e86530cae0d740cb829d00b658ac6a3809313aa3a842cd8a572a321a2c4bf816d2d8a5432084c7010f56017c00680c70c42176c4338013022e06ec0848357076e0ebc9d280212c5635221abc7030de2581c1594117818e202400686210b0e004c000803d086e1e7c3d587a50ca2194c32b879706ba016cb15809313aa3a842cd811704ca3704b3583292c0205b444196c5114236540048db4822f004c0cb8e548213232c52140c7801a1e7c3cb880f26ae19443298c0b0eda372a02fc013001a1e7c3cb81990c5a066c407876d1d11005e000865115262af42208af08027003438186f10026005c5b487690eda099c6d08e54802f004c006815b00be18b400b81b7069e6114063826915d1031e00988f3002f017c43880132c6a06a441d80171ed6103408c8ad480bf0034009815b0f3e19443298797101e4d5c1368c0b0a6a341403c8f6a802700343cb879f00be204c31681b510ce2da43b482610eda1be438180c709e60ba400940c7801a1e5c3cf805f102618845b4876d0f561c042f1852b018e219c010859531da070470340c780023ad4b198d9880bf00343cf86510de2194c3cb805f036618b440793570eda37d4605405f801a1be438180e3018e219c31681b50542017c02a809309e6122cb158aff14660ba41ed405f818e1e7c006862101c61eac3d6859500be0424291902280270fb4009405f8e021be402f850c818f003407187ab0f3e1eb43cb880f26ae09b403c810900be045a006c79f0f5a1e5c006835710262da44388d7f329611b444e80c72fd60d6cb528c32913b11b43cb879f06ae204c433887116d200343d692652c52399c5b487ad24ca58a4b05835d1af6395452384071cc111b63cb879f06ae204c5b488712c16003438187ad0de211b41ad8267150e0ad48698a2f15aa02f4589446d86ae2274381800d0f5a0f643cb879f1026219c93d846d16b1227600687ad0f2e1e7c1ab881316d24994b148e55057e123c0da86172c6d0d5e00683572c6a399c0068357035606443228871081a0ebc08c805f28c2045a206d63502b61c0c378927b1c821c0c37883b1081a045c17c82b0881b1c0c3788b1905610d5e0068001086e1e7c3d587a50ca21e5c1ab840d2746219c010889d04ca3704b3583b7037606c42f48617274a16645958d49880e1a2e00084371cfe1a2cc764b2b9ea235ea44ec00d1ccd10361ab88091abd0d5e2c3800d0ede000401e84370f3e1be43d587a50ca2194c32b879706ae4e8c4338b2b06ba016c6a582651b8259ac14e83292c0205b46d388831142066431e8d4900aa13f444e8d7b30b603b420681111b19352e595835d06ae161c006876f0cae066472a8a571a960be42d5973c9a970d740b68d4900aa22740768d4b1c2a36546da80e11c5d352e00084bf1b2d35267598d811d81295e02d8001086e39b46c58e0b1b560b241298a569a8f1eb46bd96e700da4952595c3572746219c438800d0e061eb41ec858524a606d430b8e551cf209a4b1c83631571161637c87030ca6195cb35829d2c0216121abc8090c8a066440480011bbe3ae2006c00d032600345958d9d10ce1eb41ab83f3186a49ec236ca47080e37bc6e681bd1b59))) (q (ReplayFast.packedGroup 6 0x143c32185f911e65242087c5c51b3a17d408785f90c86143c250831d10561f84a4f814f18061efc294852315fe0bb440b89cb0d420af4699414f863a5314942410f8b8a51fc08786430a52148cab684e2821f1b642fa85c5293e300c6ce8d3b28fe2ebc179923925920c742f486150c1234540878c35293e300c3f0947f175e0c74415819902f205f40a78f4f0d421aec110c8f91a65053e68a87bf0e262d845ae923912aa256c995887d12a6128429d91ed1a72108c3768f0b04de09d413883110441043e08783a703b204842d2814e884734cc3ea88f884431cd438987c313961c9c407855111d21a842118e110eb61a9443a85110442220a36cd43f1b3917166ce85e90bea47b42f985c5199e33343db8711308e26bc4d492b90db217e42fe8643196a14a42918d7f28c224043ef8bd52b7636ae1f283ed2efd1b6647387b7183e14eca48816728b22f541f2839f061a519ca7186d91aaa32d466487cd0216182423395bb1f9517166ce85e90bea47b42e285f90c86143c6d58d3b0de214a42918c570e2617e4250853b1202300c6d695e502ce0fb46d44dad8f7e25544a9892729c6130c69c844129621aec6994dab8b8a367438c85f909424a149ed8167038226c477b90b1124e5184c3b8f989b531f7c4158de907aa1e6c9938af08b8b367429d85e90bea47b491c895311ce50fc62b85c518061efca3394e31a2a34e43ef8daf0c1252c4969846f08ce50b42948b27264e165a2e2c5f51b3a50fc91c895311ce12841f59459062e059c0ca817902fa49947e681fb04ca2df46998213073a315c29d83b71b4e34543ec81250b8a0dccc82845b016e505c69c8223175e2ba47134da78fbe2ca451a4d9d8bea33e467b8d9d28fe2e54a4f8be11b43006c421c8432e7d367667b85f50be632a467c8c2d1b3217e42fe864319b614a42918d7f023e24043cbcbe10f2e1ee497889af0382239c3c18787298136666168d9917c21e5c1f292f1135e26a483881bd11ce4ae4a608787278936661f5945902ce06549448fcd043233b26cbc5ff314d3656c768cd90682335a6c8c7c5062e28d4598853721511e9629d873331ae30743d28bd29b1f17fc6c54d8d994e2f2c6528fe71821362e5ee834117bd1e161ef87849b131f7436241098f7e0c3429d81092581361ec7194029b0b183432146ed8c961ce437648a383f629623c6c27329421e341a2456ba01a15ac4514d8397420bcc6924d8182562ba26bfc59709e6306a2a9d8171835007e2a989448003000400f4d7b80023baa6b9c001219112ee00084ba8533000414c47f780021fda6b6c0011ffd35ae0008ff89ac700048014d5f800262b23f7c0010fdd0a4e00082929ab300047c74d5780023e1a6a5c0011fa5352600095ee859700041654d4780025aa204bc001012d0a4600082909a1300047684c3380023b5a14bc001052d0a560008294981700046ee4b69800235ca5acc0011b1d198e00086628bef00042fb49e78002279a33cc0010cf121060008840907b000441e47b380021eca474c00111d12cae000985896330004a9e401d80020072589c0012ffd2bc6000989a95db0004b8c4ad58002380a555c0011ad92a5600092d0950f0004ac14a6180025fe252dc0012eb527f600089fc946b000451a42cd80020b3252bc0012a911fc600087f086a700041a9438180020e021aac00106a9291e000926c8b2700042c94a438002561200cc001003128ce0009568944f000451349f5800252ca3fac0010fe903ee00080fa93c3000495649d58002497a385c0010e151ec600087b0934f1c44c3849018fbe1b12479d6f305e61a84bf68817073a107a467c12d1659232e17996f308321a841ce96aa913b4b5c61e489b99ba229c66f486f99c22f647f38c2290c7585c63a48558f3e20ee4d491e731a51eb6000882b23be560c20547ab8e661cdc69a47a58fa60c3483692348f3f611caac87b717b11e5ec2395591fb11dde1f08a948dff1bdc37f87708edf1d0cc3a476da95e171a323c6470de11da66b1914c8e07349c2fe8d128e03000441388548dfb26a48f3922d1ead1be63908281022d1bc668a85fd1a511b868f3931e8dbf17fc1a046a78e66504c59a468b8bfe22022e2cd1518ae14fc99a85c48caf32d460f8cc9171a640c2e2465592ee32ca329cdf32ee119468329199231658cc7dd46478bfe61a22fdc4b11ed1178e00083172bde28da2edc09b19b5166e7f581c1038a3f52206cfd7081a396c6ed458d8b1a166c6f890448b3707040e38f428b1b3c8484f42e385c610222c3c79b20ed16162c28d0917360bcca2745858e261f44c618f05137e0bcc6df896f174914ae5a292a68a1b17ec7d044eb89d6141226ec04f203d13363d78d62892f3d4457641f786f207da236c86310dd10360e08fec8187028406143c986260f221edc3e123fd00f609f803c86bb1cd494340af8e4202ba081c7a102050d5e3a48f30845f1d241174341a5564e9c98542f98f763cd2177c2cf1d310afe3de88ce856700dc6c842a18fb229820fbc25d03ed080e01d8aaa82db136c1a0411790562782084c6e10dbd031e2f9858c8127075c44d403d84963882010c4791ad5005e65088a719450036074849716bd000600b80010c6a003200bce250041000600b8021099a0154028800d000210dc31886390c4a137401e4017801a) (q (ReplayFast.packedGroup 6 0x4b643cf87b707a11946c6287e128fe0eec95492d70f0e1df4328878b0eda1e5ec2389b112b60c745cb96f30d425a5c2648c35046e11ac0bc87c68f17611c4d7893723d626d443f89b112b60d945088cb9161e33f454e96f30a261a8413d8beb07ca5cfc4658259074e45143e18f390ab51946668876d19bd171632789bb10f6611c3db85c48c9f5d24c62889d1846305461794b10d421aecc788c3a8aa705bc03185e90be6154c65d8ce10e321edc9ed89a925ba479c68f92fd19fe1fa430486508aa705bc03185e90e66154c352864f308e26a48f389b112b61c44399884d0bf2190c28787570d42205c1d983b115d11bb639986a5308e26a48f398c518d633441cc8aa9171e4bd466f46a58efa1edc2ae8c6a8c9f1cccc2393c91352479cc6286a48aa71c4439985e90c9e1edcc2393c9136226a44ad91e7318a1a94a3f85530bf2634a2a9c31d0c86143c3ab86a1102e0fb4bae8c352bd2154a352c89d185e21343ee85f90ca336bc2948d7f296250b499386c28c9f1714a3f949f171e36845ec45c5984621bc9e487b507a3112c66e416f80c617a485785e900c605bc69385e919120e645d18ce50be632fc9ed89a9245a26c44ad8927135e1c641e8949f17e20c3c1e086e50dd6171469181eb1a061824321850f0eae130c35086a3086e374c68e45c5adda554c68e86a131e10f462f48c8907c233942f98cbf27b626a49168407188642848af8931288a066c0d68d0303823b5432883f30fbe468c7f2861502aa47f49f28ea282df018c2f490af0bd2018c67285f3197e4f6c4d8895b1a4e05bca3f949f17462fc442196f282df17a40318ce50be632fc9ed89af11ce05bc32183d10fbe190c67285230a5235fc36295bb28c236ac5f843d18bd2310c681946717e20faca2c8317032a49941db83b515d105be2f48ce50be632fc9ed89af11ce26c46df87b70c2a36bc621882b0e32340ca33812517e20faca2c8195033249c47e6901d143e07ec20583d10cd21d3c46e8d1c821f110415f856280c717d42f9810f00c61bb40b786a50f1605ba188c033165a03dc19041e7815a027a0b7c64f0bfe0d04c4f8c7080c7043c03186170bd217cc2fa816f062214ec2e28ccb0bfe1ccc0f3831d2f3626ec96494c88b8b17d42f985e900c6185c087816f062217fc91c887d138225cca5585c528fe634c5d545c5b1a60cba188ccf5194e1ccc2ff84a1280636543ef98d3137a26ec47392c9278a171c29b878702ce166451a811f1b1e5304ba58c2a84e3047c6f4416f821e17d42f9816f0f160c44138416f829e05bc188d47f063a0c420a7c5ff0682053c955947f29562e42087c0630bea252c2e280630be6026c087476d8e8e50bcae7846f323e152c57545c580c617d44a58063013617cc8458b5510561714a3f831d172a26743b687b90f6a2f842258cec8edb0bcc3f09847256626c44d486a112b64ae413d93c71f12176cb9f94b1073a33cc41f8a05139633b22e2c5f3211602ac6cc85fd0bb61f7c2e283eb28b2108c0ca817d0f6a3f346d3821319d917167c48797038a4bc2211c3eb1b21018e2f985f500c6108c2e286ed8eda1284376853b0f4a5f8464b47a58bfe122624492388b8b171432786a58a7617fcbf098d718c5193e3528ca48b8b17143c5864e8b8b17143c5c4a10bfe63723b6cc652e52329a376cc7302e217fc3b646d998e630ac0b8986a8d4b31640b8868a8c9f1c6425085ff068231c40b8924307c6527c6c545c5894217fc1a0832f18e205c4327442380c617cc2fa84230b8a33e46678c9b2e82527c60145c58b8a333463387110eed1716087871909421a94a4f87190942171438c84a117920f94aac943f250a26c44da85f902ce0704493887f1dee42c420e90a106fe49ecc3b8e9e821f32a438c810e89c705c43db830f07c620c403989a90dd62422211c0630be617d42118ccf1952307c63387b7062605c4a02442380c617a42fa84e31a7633e462b8c9b2e82300c21185f90c8e190c29185291201108e67c8c9b2e82300c3e28171287a256499783c90dca09bca2283dd12aa256c38995a91a66108c3ee89b889c7018c38c8407021e138ca1f46a5993217160b883e100e5138e942827583824282087c77718e9018e2f985f5021e018ca3f831d04ea0c446538b8b0a7617fca5589bb259253144e643118bfe0c446528b890e76629a188c5ff298a220213ad47f0bd217d413a85ff0621122643e89c131a50c461888cf511162eac321873b2fe23eac3e78d11091234d2188c73318de0c42244c4d725a6119c29482ed06fa1222188c7130e6612846c38d9517265e6c17989bf12b61d74287939284eb51fc2ff943f31c64aacbcd4063821e17cc2fa806304e317fc0f3c1e7183a329c66589730a761e944dd94592592059c4e641e782de4ee43e998d7065d05be6c68ca528b205ae0b3868a80c7043c2ff810f0bd217d48f68063247221f44e0816b31a60cbc44587d30c8648d4294852302121eac6c48bfe82d717d42f491ed021e50fc031c4a1029e33d46158ad915ba1cccc6987130fa6500c4de89bb321a365447392c902ce05ac0b78b73278a363c3c585432cea53044be811f03ce41ac43a894500c5053e1a092ab12e60cba087c5f30bea367429d85c528fe043c6678ccd171a1edc38898470e6a26c44d489b52502256c95c887f27ea) (ReplayFast.packedGroup 6 0x17d40338ce3194e30ac25087d30db217fc084945902ce6432084c2c30bea17a40338c2b00c62f7c67188710a4e0f146d78ceb19b219243de82a080cf0b0c03187510bd217cc2fa8109149e31045298c1d0bfe14ec250923912aa254c43e8927126e270498f8c4f0d7a280447b87dd10e2205c22d95ff04be4e743e283b918922edc09c871708821ad447c8b7d20f629aca4684c3084e023c24381ff021a033c03341098bea0b0c3e980630ea217cc43882410a7604243e28a3b008a149c1e28daf0c8617e42d184d1198e516439b81670ca9168e96086e50e6e34ac5a086b4821321c43a88527078a36bc32185f902122f4c6618cb30f7e192415041098fa64b0408486e51452289435a8bf48483018c43882c30bd217cc2fa8cbd0b462fbc3e28a3b1a4209041f59459032a28dc7e683b5076e07ec68286430bf20f1498f99111a350906438851d080e157c12045a3858617d42f4806310e21f4c8f687bf061a149c1e28daf1a3634043249517132d101657598e500650906690840517420904a2844d192ae319208bc31705a60fb414087212932066408b449787ca2f3a249c54b046a125a195c7190e2a32da161c06310e214742f485f309a20b0c20387210abe124c19587b70b46149c3db88712bc628fc60a8c3d0e323f0a2d1cc5d1812277c5bd4493997e33946218c8909262e8a2afc58520850b0e268806310e21474161855f0c86101c2c2ca5b09da4baa2afc063058621c430a90428587134403182c30aa721c453642c390e217cc30a87212bc616142a985f9058618242af458590e21c84af185f90b0a17e443883c50c123a9435085a318ce05c432b45a3a47223e44aa8d2d174e614c625458598ea51e461644d180c621c4536806310e2185482184d08aa717e430485528abf4aac7e745598e42578a268c4d100c5154e5a293b889a302bc16944938e321edc1f082732ec50f46325888c8733083c1ad4395872a1f4424943958e6615721b9d55319f90cae6118a3f18d50c463e186bb0e4e5032161cc11147e3162138c399171d084e433846082df0fac51b4063942e018a087c3e107ca2f12031c5e90be617d48f6806302de34946718cbd1a52043c30b862d062226fc4de89bb138636fc995895b240221fc16187df042609c4643832b0d4209ec5f796851742554c69087cf0d46277468d85372532374a195c7130e66525c4b78ba11a361d3c3b68d210f9e1a14343845b043a49a42cb8503140604b457542718fbe159c6928311138621fc4de8937137e256c3898b1b162e20aca3f831d1742360c9fa94970a261444350876d04f634845f7864b0f9e1aac35187bf1a361f0c4e583950a6e0e749b48419083e0cc40ec96c50abd084e3ef8d29062226f447389bf12b636fc65e8ce31882084c20382710d4252c469086a31a361f0c1c38dd32d564decadd42718fa61c4ca4b8f0512de2e841788d1b04fa1d3c173821d2576438c690908517dd084e62087df1a520c444de88e7137e256c6df8cbd04e21a8410994b11a361a8c690427190561f4c3898ce3292e3c144b78ba105e2346c3a784d107da2fbcae594c1033209c2109c7df0f865aac109937b2b76374a109c3eb28b228d40ca817d1652084c7e642c39a5234943998ce323da191c68087d106e60b0c643904f17de0fcc1d7827b14820c546e28a2f08721a840988d450b090b0e3f087d10a724ccc4ad92811a4a1c4ca3f8ba11b06525c350827b17de1efc1e88d21099241f43a3845b043a3af42be82c30dd2047c05b81c326d20fb45da832b083d0f4613d8bef0f7e14e449b8a051e16346c3e18395073a106419890bd0ac50dce6948d010fa2338c29c864711ce47b4620986d28ce1ca45f78373190e101c1898e7d20364da4ba385591f710dce41583eb28b206540cc817924e2178c771902d0aa21304216902086231ccc96b98c32e923484680876d1881043e2fa85e900c605bc6948d250be632f43898ce3062226fc4de89bb12b6239c900810f190e0dcc30486430a1e61c435088910f8a1f0c3c98bef2c6249eca6a90a503823f2a1b9cc871a5234043e8904f17de527c1f98c41080e0c4cc3690a1291e457a087c5f50bd2018c0b78d251a520c444df895b0be632f4389873319c6043c30486430a1e1d74c388d830d420fb440b88910f2651fc9ff8da8821f26f449b89bf12b634a469287130e6647b43238d010a721f441b9949f0fc251fc5f78ba11b061efca4b86a1102e203c1ce87c3147a043c68d43739a5234043e885390c8e270445a89bd2666239c3898733188261b4a3387290afa2fbc2d285a308b60faca2c8167033249c40e881d50efe405480e84110826102c1b98f050576093405c43118e664b5cc61974931a634846808c410bf208c46d78d811afd05be03185e90be605bc1888cbb19c21c649ed87b71352479c97e92dd19fe347ca5886a10d7663c468c43118aa618b430b816f00c617a42f983d10e661a94c2389a923ce193c37698c506221944b7695530d421db43c5ccab31e233ea328c76d18ee124e1cc8b9686231ccc35298471352479c32786ed25521e24c698aa9318a26d443f89b1124e1c446418cb919fa0f841cc9405264a3d040b381c10dd61d3c0f3841b083a0e741888d171e724a4cc7843118fc21f0c24996d9133619ec18843d18b8a19444dd887b308e)))) (q (q (ReplayFast.packedGroup 6 0x316c416803523c232ac2f48685120e47fa342ca930bf235741428d588b8b17143428cad0d0e229c4d58caf135229248f38b8529561a2e2ff992f19551a1e54983dd1a6232ac2ff85c52dce2e1439d98a719391a162e2882b063a195e3f08871106e272c777939c8b8b304c32b85c518b5195e6098655179a1f4c32746558f720f9441987d3135e26a44da88e723ce21fca608973038a488a327ca931ade3274bba8caa8b8b169403a424180c618f2080c137020209022d2c7b7193900d662d8b8519660f8401a8cad0e2a1ab4162ca17196900d6659803518b60f845c28a930fc21f0c2d282c505e632c41c38911179a32d41fa87cf0d7232ba162c5a507c20b122d2c3e10d421b1c4c98cb08743480443d871e858b09cc50b8cb50d5a1c441c38cb1058a52b45e642c58e7623ec997928113864b5c1628a83195d00d662d83e1170a09cc5488a93151a304c189928f11f64cbc916928112b6270c48285a5195a4b9c65a891119620bcc39a871114e200d4c548afd2de61d741d08149018a5b522d2cc13170a5d9462d45a3841e369a1ccc319073114d63b2870a89a30c1c390828107da5d9c15a82671cb111c64de89728167147c37b85f32f96568c05989170e0d0a0e1418f9287fb147cb5a43958e320cac2258bce85df184c031423dac0614143a398be835b17ac5da414f8c02406a084c5a30212018c2de85b50c2618a42f985e9035a053c11e947f063a0bbc1f690bb22fe3fc42089155234630d41d883631cbd0bbe11e947f07fa1f841f682ef072a0f945f385fd17e10e5684b81c1038a4174a65901485df1c442ff860131da2f8c3db83e50afe1e5c67e414f87fa053c11e83fd04ea0fb48bf83e517da50fc5e842758a6a1c0a11ec31d0ed6065461a41ad8b460424031823d0c52184c31385b50b7616f42f985e9035a285c20482ef072a483c8d1915f033609d4832439588e21714c7683952c8111c61ee8b350d4e0e564d491e7318a17fc1ca8c7685df10242d28f24847b042403186290c26189c2da85bb0b7a168c2f985e9035a1f844c2823d05de11c49078e7303363782238c7050df61bcc3ca8ec91d6263b474785090a061edc74b8eab0176116cc238e49010e26c43aa822f2bee4cac4c185ff1e710bbe3278f24847b26140d687e1047a1f84177880d15fe554c3a780bb08e10bbe17784d08b8b21548bf83411b25134617d8dfe85df066c17d8ef71a8e20047898e9b03822b1211ecf250a6a08f485d91c7100a351c81e81bd20e6066c0cc8e7122fe3cacbf290871b2508f629a82fb271106b617784d1035a5d1ca4d9595047a209c20444d187e652fa11ec3af062a1f143f084d11a8e10241cb823d12d50bbe42d82ef297e066c0d78de10b890bbe1d783150fc206acba382ef2b29193e29a8ec88b8b0ebc18a87c50fc213446a382ee8b4717a408480630b6a195450b864f0c4e184c31485a12886168c2f985c50cae336c6818cb52fc63bda32bd503024a5e3465f8ce50f6e611c77b89af03321a122e2d3c90b8a195c3db85ff068232722d1c5f30b46307c6168c39188619462fe943e8b471ccc32887b7308e3bdc4d4816723ce1a2c2d14685926e287c2ad46578e664f243c087288cab193c08480630bd216d430986290b42510c19785f3142e053c32a8cff3176344a0a7cce119ee053c6524655824a1954300903c8cab349c666893f14bd19466088c231a863082327ca170212018c2da94430c2618a420383908b4b14d48d145a3b18a30ba29ac5ff0c0233fa1c8d1a32142071480e410990e2042435e83910ab221c431385350a662bfc40b4391821221c403386270ab10b0eaaa86952935042616181090c2616f42dd85b50c4e21c42f48307072113463f087c51a8e56521c8c7e10a3a1de4400880d1aee351c1c8947f063a27d41cb8a691c6d0e463f0851d0ef220046a3880d0da64b3426884090721134605d8f9485df0bbc1cb43b9a856272a161c1090b7a16ec18381090c4e21c43bc85bd1aee203430992cd1f2a02ec205868e82130424033887114da17e42f485f30fc2527c9ce8bdb05860ee42688ca917c21c641f2883120e226a40b3974b10c513462fc84d1063a4bb2268cbdb084e1bf4419442787ca3a321dccce519be327c5ec87370f9e1c643bd42c3a93e1f849ce8bdb0c2a17e42f982c307720c74213872107da30d44f4816703f6524443e89b309a20f941b7909489a342e45ea4427863a17e461a816731b652421dcc5f920860ee4907836f17aa319c5c68cc5061e612a1dcc427106626a48f3922d0771109e2fc943f1b250ee62fc8f568587527c3f0939d17b618542fc85e90be60b0c18e872107da30d44f4819503f63f8c1dc83e52efd0ee65e7991917d10b0e82182c3197e2fc46448ba30e325d3a161c2c307c2637c41942c39782320c64083e5114d097e4208e3a84835184aea926482731c844ea41178e361b243b8410990d2149c6c24067942e04e43e285f50586019c2f98ccf19f217a4694806310e228ec69c8109287a5794c738c9a821317d467c85e91a5214ec62b91ed0212045c64d41398bea0b0c0338c030bea0b0c03385f3199e33e42f48d2900c621c409c92390bf229b209cc5f519f217a469487bf0a76315c8f6895311ce538ca338d3926523452084c9530626516c3dd96cf1a65019e16185e90be6) (q (ReplayFast.packedGroup 6 0x12e48fd422980ae030c7ac8143006e220c7669543111107c612583671a8107862ab8149901a3dea09ac33b00110266af48dfe80d30abc7068e290d9501765f1860117e100ae897805d200a17cc01590830c5e1864315818f034a06840d39125226244a48298f031f4a442c0468147222601a445288a9112a24ccb47911b2d6a110c88f40699c92524c525833b2202198c863405d80ba01a4829912f0c323822034c18f225d0176841802b83ae00ac71e805d032a44ba02ec1d70056390c80281c5226213d4027805d0ef20bbc897405d9f4a00ac8028149038a44c40eb8e431c7a1e4c09a84f5224a0264024805d2622229400480ef310a08a40f0826d00d207c202ec02b200a3e9407782291e0607840eb8e43038a44c471e84f5224a1e4c8898149225e066c16e913306f654c445287090972130488d868f05ba44cc88582451e06431c19d824700ba437c32c837d05be3944ad8437b85ba44cc7d280ef1e060dec08888a50e1212e4260868f2236431c24a84590cb20172384c89501511a3e25c84c12a42446a16ec253049a0b74863437ba21609147d2833b218e07c4899824d05bb437c11fc37d1bc507c68858fa50676431c194880d312e19c40f89520845300ac0eb87091c79078601581d70ece38f209ac039006e3e940c88f02813311dc27e911e805700ac89881c120a6444c07f96db0ed500ae39e91290056159c2c585910b1e447c04c8fa50072078423c804d029204d4b6241e181a6031489284f51ec104d639e802b0b2204d48808dbd04b236cc899866f102504d6015858b026a39249fe838306f6437c12687f72265026672494611a9649ea015c02b224a13d409a813102aa0b72015c1350262055409b873d03c200ac01882dd01a60554ba38fa5007201ec040814903ae13ec05f874f09fa476c04c823f0d1d026688f804d23b60aec894848306ca392486f8dbd110a02644648751045235949eb8d7c83c3444c39e91290906034c09a813102aa5d1c7d2803900f604dc1b2805102920e2486f8dbd0096221444388c91126078416ecf61037e1dea0f0c1e101220254781964f20a5078605f80330576078209ac73d00a205240eb802f004e03b407b80ff1f4a414c01c81bf1ec2444c3c9850109ea13f4892911f009a1dfca8382dd026a0e246de864500c61d4404c42dd9f4a44a4724808300f602fc16f82dd1b7a5a444fd98968eff44a424180f71f4a03b40178e490ace16445648a43312e145c3e18eca8e7b052439e877f22264404b4a967d11a6414c07b8389037e3e9486f8dbd1ec2012c3c980391c92140427a84fd09f6449488f847700c240bc452910b2cfe0a54863479381a613d4892477f8e7a44c40e0877ba0a61dae0eb876780d237fa39ed1132a0e57a42c19053038244c20a4ce490296052409e8143225244048028fa528c203dcba3838506f6288c2c087b08e1306648974651aca613b452d40018e420002227ce33115a38cc6dd410b952a0fb408592f72bf20a044ba8211006202d4227957d2e361152227d2f705ae0fb4140897504c603a43b383088217042c165c32502f230d2085c0b507da0a04a948709254625d497b82630e5a20ac22791f7186a0b2c18e83690215113e05a83ed050254a438492a312ea4bdc131872d10562a1c0bc817d021600cc3b38e9c82171c24a698309023a0394af881b1089e1f1a01ac035021612f437e8a1717aa19445f3465780e25c1a1b7c71b0d8e20dc3e186fd10e24e7479e97e5247e00944708af4806b285c0858657097a1bf41b78c6709fe0f141f280350a761edc662864913560a844d48c1f25720c74a64436f82160f946d184bd06de20e41e285fd16061a2c6854657897a1bf4187923d2e8213fe2fe80348217285c3db881d097a1bf4438851d1a0661fc65f8bf10e320f9441889b1135e26a46df8937245a1dac644810b1a46538c7858c430616195c68e84411a9a536a085c7b7197e1c6441889af126e2c945f8881d0e7a1f7450088f71ae213fc93a8d1d0882429ca19856318861684085872107da0c744f482c88ed70c3cb428ab303d62e8c62188f51a451d964318ce48deb34a46018cf92e82326a2a9cce517c20f94590453397b2195461144bd8eca16d43ef88710aa622443cc84bd102e1dac4bc85330dea182423298ea8ed721c42a985270ef11d9643885271b5d07462ff81d08443088467c475d8e322f6c41845538c121b443ae86d30ec216d42a9475d8b6a182435a471f96122c4456198e9263d1c1e5998adf163a23e45574705956e2b9c59288f9166d1c0e0288e0e8dfb02d437e86c710e217cc97446fd90e2623a001c55700051bee6a583151615088e39c822325391bb67ae83671e7d10ae3a5842b324262e2374ca432515175ec1285d703691b669938d468ceb03ec28586748d77019c31e46b580a24e5a352d49f10b64374a4d468b935e24dc4d889271b7e14ec38c87b70882536c4b78a6b2dfa52342ad8253090a5f7a343c86513091a161fb88608c9f0fe427045c58fbe2c4a2d2c1710a7617fca3644c9899201547a743d79de60f5a162c035196621b401a8c61196500d616280351962169462d86870d16353c3be87b90b89169601a8cb10e220f848f08cab0bd216943be8789120e501a2d2c03519621ccc38885a531e517163278bcc806b171462d83e10b8a) (ReplayFast.packedGroup 6 0x13c036806f10be111a037c2f1004a55ccbe8406d85ee0bc4aac867d00aa014c028806f00e21b5403689ab2f0a104c5048ff702821a22036c05500a6013c42f89f080d717e498f89bb10f655643e7806d00d601bc03886a10d46181422a838715964ee4923445594320d04a8e8a0a888b219c222444f9ea2219c436844f32662d0c302860916222bdcbd78ad0889f01540298b4b0e8e51a2223d6f32ab22762222c09b15cd10ae2a388290fbe272a212d0a120ca07048d14261a9624b4c13086b502562ba43b64335afaa506a177c7c516de1ec2106c02916de3cdc106422388de505a02fc7d705e63ed4111929b0dba262a02dc1e105de17a402d884507be10ac04d8bde80b70784177805b081209f402f8d590849017e0f082ef00b6101c20483352a3a017c2f488290e6612c451c920d1fb6460c0fd83df17a62f7c5f28bf53222630a221c73b318510961ef8bfe86f7551c3f743358536300a177c1e1178e17a49058c730f4237dc177805a83c307843a5860683e3184496641e1a41e0f941f085e903e248340f08bbd177e1c44198c7b70fa2612202dc829066217a41bd83df048a12c4302951d241a1d3c7ed8be506d6016c19a437b86620dec1228b670bd209cc0f8920b120648340f0816717ca0bccb6f87d10c023efc5db821d02050dee1ef8331978e326c53d881f0c0a17a46ae802d04fe0dec5bf873b1ab2482c9068c9718e614dc63e82f30f7e1f44c618601222226f473e94d326d204741988fb886f718142f4882909625474906874f1fb631cc6328c7d06d6323422083358c024622177c29b07be0f942f48a7b07ba20a4203840904fa0b7463284b11ab2298451c920d1fb6325c3868c73230631f464687330f7e11040fd8fbd31850b76204882909561cb46b696a68537483c70c4245a41e300a114ced9036908166c98bd283e3356413f81f1145628e20f8c3e1140e28e20f1d461037107860878bfe83531c6c79e4149a0ea4f1a093c4c1211103fe6328c1d29a22e2a07acd290de248e2068c3d5080d030e12a82590eb102a680981bd212501e6374858928850186a0d8387092a201cadd403d89421432011c7191df5002e07f9446800b002c0028f6d00a2383c0cd8f7e801700147b681a71efd00160058f59000a06847bf400587ba00147b280551eee014c7ae80511e7e01b40118f2d01c23d6c01e8061230a5c4491b8f830d06158434e8a2107ca2d0a030c02500e2115479680511e7e014c7ae80e11eb600147b2834707ba1f2a01ec03d0652018201ec0511e7e014c7ae80e11eb600f48c240619eea014479f8009113e246c02a8f77084a11d40288f3f000a3d940298f5d08ba117c03c8f82807b3dd40288f3f027603bc0028f6500aa3ddc32c80d1088e044a005c3dd00aa3ddc0298f5d00a23cfc0eb813d007a01847ad91850cb202a47698eed308a3cb40dd80c31eea109407a824d088a3e0c2608f790016189c7bd40f580aa3ddc7ba847500a23cfc0028f652aea03460f08dd2818701547bb80531eba015c3388f83049a11ec8fd84b90cad02a60308f5b053a104c015406180c23cb401e984480c3014c7ae805101c23cfa01ec0531eba014479f803d1e5a018477680d100560a740708f5a80c30ca40288f3f007a3cb400488a5112a228401c813d03ae01547bb80531eba009402b8fc71f0602a47ad8061110654d40298f5d049200ac0028f6500aa3ddc14e8ed3089e002c0a4406180aa3ddc012847500c102a619480511e7e00f47968009114a230402994f71eb900f619480511e7e04f40028f6500aa3ddc0298f5d004a01c41a88f5b018600f476994f7141222fc23a88931eea5a2c054403d80a2075c01e40c383ae0144776803d8322383a002c05300a23cfc376803d000a030c1148f2c818706a47698037007a01547bb802500e2049c7ac80c301ea11ec23a8f831eea1144a9a96bb09723d6c32c84ad03c503d601e805300a23d7479f813f03e203d42088f4d03263db2093ced3007a014c02886ed1eba092c79f813f00ae06247a681cb01ea3e0409388ab0c46187c7bc8f7b090619aa0d4c19d035209147ac4005840a3d6c00282a7053a3db4123c40f005500161948023040a3d6c01e805300a21bb47ae824b1e7e04fc02a8f7700ae3b4c01b82471e5a379c19b88af1eda0a6c01580cd13d6001423a8f832e223dd2123c329308909162088f6c840b014419c83351e5a3db40cf81931c1d00f601e832900a23cfc02a8f770aea3e042b88f7b073a611430f8f2d1eb20ce419b96051eb60a6c7b64061aa6a3dd201ec205048a014479f80531eba081403088ef0079018602a8f771ef2014c02886ed138e3cfc2ba8f810ae23dec7ae824b027e0182122cf7900aa3ddc0288053073a3cfc2ba8f810ae23dec7ae824b027e1f8401e839711de0c544e2806180c2187c7ac420580aa3ddc0288f3f0ae23dec2ba861b1f01078e0298f5d03c6014479f806b00de1bb41228f2d308a0ca410288bb117e231444989ad1c360aec184802a848b0ce4114d4ed1bcd01e62b88148801712641228479001609241238f6500563d6c07480791e7e15c411485571eea3dfc26995208453126407480791ac23cfa005c4791eb2050c061803700ae092c9888883114a3b3492682290aae3dd416e8f5b067208147fe865900165b0cad942ddaa42))) (q (ReplayFast.packedGroup 6 0x5ad4aa9869d170608741ae88d124025a141c38bca87ff0dbc65287dd0e22266418883f9aaa62e0a1d0c8f517050dbe3e1836f19461f7435c436f86de010496b89bb240221ec327899f194d0dbe1b789bb25ae328c3ee87c30d710dbeb958ca713a65b3c5e54271b13e010643080410a66338a020c3f9008209c490a8ce284e309c41ff8c6b06de308c1d08ce514e62a6c66e96cf17b10e861ff8c6b06de09c439083e110d2457c20182ff1be90dbe421827110d21182138c27119ca0dbc670871107fe31ac1f0827119ca1ab45c7827d0e6629cc54d978919ba2f644c395a884e333841d08b8f0e6a09c21d0c3ff18d60f84020874d10b2219c20093d918463344092901524e25184a7781b484e31c441ff8c6b05e609c4ba788d113122f641ae8759043a1a841c387e319ba5d6466f427187c20e82020c27119ca14cc0208ce28a670ffc6358a3f06df0dbc61142718a66219c1ff8c6b0212186496693e104e23382299c5f519c50ffe1f883ed19c60ffc42a8c2287ff14cc18b83ff06ca285c169453390be338c2998861942e339242fcce307da2156a7d884386de3392275c86700550ffe1f6804109d633841ff83ed2dce308c67183e517b24b6c2258ce519ba178e3da93c889d70ffc1f6882b0e864fdc67183e517b253c4390813905fe52649e084eb032205bc2f183b715a90ffe1ff8ce507da5b9c61183f119c6210c66e87150f6a5d5cb9c98ed097a33821ffc3ff0e9a216204ec09d021517963dc87190bc90dbe3f0885f17b21ee41f2885519ba0dbc67087111a9e15fcc76972119bd215632c885490bf1f1454f8cdd0f6a1c5442f83dd07c2526c635820f13ea53c40be854b19a263b43e8947a90bf337442ac89b135626a48f392fd19a2098623786090b6a09842cb48438a66215463583e110852156225853290870fcc1c3941b0cfa5f44350844d193e1c643568b8f2b4260fc67082f105f63c1452087d3184520e64dd887b25b1055e0ab8c0a906f185c31686310c520902227c44f1465207630c810885df03ec9184005800a0bba106c00504191aee00286ba821700140854241800a0902211c00508450a0e0028282880b00142024801800a369a08bc005022d134600284d080c700140314067800a019a2d1c0050b45042600281088ed300143b446f9800a1be2006c00500191ff600289008d8b001436247e9800a1ff23e5c0051af51f1e00290c08d870014361459f800a167a3cfc0051bd11b2600286c88f2f00147ce4795800a3cda180c00506010c1e002830685f7001417d44cd800a13323c9c0052f491dfe0028e948ef700147374761800a1d823b6c00515d105b6002816c8bef00142fb476b800a28e23b3c00518a1199e0028666815f001405740c7800a031a007c005001d155600285548e97001469e473d800a35da38fc0051ae90276002809c8e3700144884709800a2aaa383c00512551c160028d688e0700144f746f1800a359a376c00516e51ba60028d5c8d9700146a846c7800a354a35ac00513ed1a4e0028d3e8d1f00146984689800a325233ec0051771060e00281828cd700145af4663800a2d5a15cc0050571195e00286928c3700145a74611800a2a3a303c005168d17c60028b3e8b2b00149894589800a2cea2b7c0051661152e0028b2889d7001458644ab800a2c1a23dc00515fd11de0028af488eb0014577445f800a25e222ac00515d5113e0028ada888b00149084087800a2682019c005006501c6002808680d7295c2a84053800a4b4ca58846f05be08d440385950a96385a028c7331dcd013e3879878800b0014029804f00a2111403580710c5e275a222c04f00a218e43108ab880e3013c0288ab880d70014029862100d501be3a39722804b3fc485d4005800a014c3118005004a014c02780510c4264d2012c61500a50016002802480ab202c6e2402580a2013c7498053009e01443168c1a800b00140298055004a01440388189031e18d42cb863900de147c22897dd157901be02a80510c0240d48dc8571239101b63e89796800b111450b800480d7188c0278702800b014c0368615000a01aa036c005009e014460d400580a618d431186b5160a01540288005325640a42b791bc800b013c002805300a2188c31a9033039e473a035c04f00a264d2029c05300d601b4a8e8475089e1154037444f80a601b4035844f2a3a11d423b845f08aa2a6222fc45f151511de029806b00da547423a844f1ea211542fc834131a626ec43d93db158501be02a804f156e2b9c592806f287d11d622784750bea11dc5b14475889e11d4a398477955e3d4422a85f9163a122456f4475a8e62d8a22fc7b70e661c44c6a882e88ab18147a8444f889e31845a9444f96b63d443028609162a2becbd78ad6888f063c8cf406b80aa013c035806f8bf21412035c05300d6013c02a9873096213ac35093170d8e1c14036c60d1ea101ae98b80551402014c02784eb30e61a8436384b100d61c1c0368aa315324f2c545406d8e3e4aaca1f931f15a101ae027805109c217c40cd81a71c1d014e7a8844f088a17e498f89bb0c4a187430b886d10e2014c5a985f90c0a2c544d18ad680a7014c2fc8605163a1cdc3e7951d155e4b0456f40538e2217e498f89bb10f626fc4ad932b1b7e1cdc0358983131e61c43ac847705e21c44a4b805500a6) (q (ReplayFast.packedGroup 6 0x8040f282b70dce319c1f8849f257232a429d87bd0cb21924410801b183e0c34aec88b1196a1f5c664846725a611644cd83ed085e4d1401489132bf2059ca4885f9088910be1658235006605f40f3401b863a10bc5c68c790036333a1f8cca90dce319c38583f1199d1c2e95c97ab23de059c61a831d183e070497846e799521c3c35ecc790d73138c66746af8bfa324a100c201056e07942df8c790d5e33cc35c8cdb0e6233e43a883e52ab2006c74189a9136a2e54287887f0b6a182412081d70eca488c1f68a5c8d7333e43de93ce8d5f31e467c87bd31f631e467c87bd0d5e611c4d492b9278a14dc28dc6090a351abe63c8cf90e1e1ef42fc86af18ea146c29b87af215230d2357c4a107c620c44d492b90bf205c42e485370a3716d4ae742b783ca1ef428d80c30e2e31e467c83e5106226c46df978503f60f9441889a9056e33da327c3ed2ecd0ade39080c30b7e1d94415828107da5d9c15b830505fe2bb48fa81670332062c59088970dcd146e1008ccd0b7e146c01a8cce8a37193c66642bd98f2333a100c53b0942299c47c81e50f7a0af44b7895f12ce2064241893b257257940468201129211b428d4201819e34da0f2c65917aa2f842508ad303ca299c4b782bd019e257c4b392b912765794535846d011a5364a4941e597aa08045f0853b0cb22b4c22081e512722554535855b08da57942439493115224cc28dc5fd0b5d07965f08717088212846df892729b6130ca468253019e121428d808f2a6e079228dcbe108821c5c493948d0942130c067865915a628b451887530a36251c4978ecd08da24d495c964f2f5511b629d844114d6051c2ad42018e2e2f8422084a1145a28c4324923911f241ec5be895512a621f43508253090e249c49b89b309865234535850f019e051c441924d03ca0d143a9872f1802080496c8c02840311b438e877083cb0794100469d8bfa12f466d46878882128491c88f912aa1d54673468599f652c468b412788fa049a02ec5ff00b9135e30c84d68bdf609452b81b48b8f1b14041879689af184c0334271942e2e041388b7918f22dfc97e89bb10f62ddc9ed951d16e909c63048a1708122e0413888291d0217fc5bd427196ee1f7c50b8b810bde151cc3d920909ae320c39b87cf0b8e1f145898a57063209c453b45ef942e10245c08b7b0bfe3d145bf886d2345135e3ef8d4b09ad171e90685ef16fe016c45e44d796ca1efc50b8b8109ae320c3e7864b0fbe4b5c4de89bb10f6171c5bd920d0bde2dfc02d88328b8f285c5c08a972eea0c2c5bf87c10f6108ae1158fe88adf2b8c2c69677163114ce3a78a1289d309fcbe144e1a9623062234c7bb259e156a20fc44119f510061be893c87ff52442e384a101850fe64cd803287a30c343df853b09421c4c410864b0e621f5ca2d83d10f22254c4ed88eb267657921fbd735036d0fd6003894487df152c18843a18a963f021c2c4e90e150d7618a87c52e8e351c1c2926486b708cc20442158756085449e43118fda352a150c0fb0239096e8f08040849b1f7418840c387f2005e0f88a1719521ccc388801718b2030c5e5955907ca1ee44d889a912b6479c9728c11049a2e0c14383fb264215fc651424d83e2030c5e59559136a21fc4d491e71362256c1f28711142e32a43a882f327ea5e2ca55841d0a1e1f442fc81d7058a05ae2da82408187285c654801718b25fbc0f88a171952005c62c816b18220facb738b8305e601042ff87332f3626f499989c310fe0a8464e87d10a7e0d744df895b2de61a8438893f5090a1f144158a851512030c0ed96c70d5609343578ca31f7e328413d874704de2a9a061c1f1142e32a400b8c5902d630441f596e717060bcc02085ff0e665e6c4de9333138621fc1508c9d0fa214fc1ae89bf12b65bcc38893f5090a143c18b8751150a2a2420f839d018605bc1ad96c723be53c40c48191042a096cb1c8e1c86bb07649a3841e8543285c654801718b205ac60883eb03e201042ff83170f8a1fb42b78167110105ae50b8ca9002e31640f88365141e51640b5804084e311a432b409781ba025a0f8ca1706ba07c45c18ca904e20a821b7c6d109a10a8665187390f9e329c95389bb10f60a845e5801718b2112c96c8ca08543329c1f2945484e332940f88b8319520d7465187cf09c209c41fb8bca84e313841ee83f507de31620f8c3f9194a07c413e8d5883e307c45e5827118221ee41b78c9d06ba328c32582a084e309c46548017276a3162138c687194907c61d08c5918f2329c00b8ca904e207c465243a19bda09c613883a125b632a21d0c271050e0dbc64e8041074601b60b3806c84e331641d08ca904e20fe663c8ca687431f1465283a10d0a329a1d0cca500821c6c65087150eed0dbe25e8ca486bb0d7465242a1854201021aec8710d7a1c84752401786ba26ec96b8ca3002e32941b783a11941005e1ae89bb25ae328c4c480172de64aa4ba48b830fa2304497a82c486bb0f8443d89d313562f2c65096cf166a329200bc6a106ba328c3e78017194a1a8c9548ca113761f0c43d83871796556465385f52869005e1ae836f002e193c653401787c2005a1aec35d19420fe465284e7194e0e86539871513320e8460843f986ba3284350870f18f2329c539899907f230421aec7dd0d420dbc3e18ca507fe329c3918a4d281a) (ReplayFast.packedGroup 6 0x45ac23c804d212e052c2b380c501e245f4564977f09b61f142d7894910061f0c8c08fe30cc24332097c0f7036257a48af40f782a203dc2c58e73025e1116188927a887b054407b8e730496096412890e92302433433789e6885f120c214c4ef22e10576167897f24921a54016840102b910860e5917e878f018c31f429ba27a39cc125825504b243a4885829b23010e16026805709fa45aa19ec45f03160aba062c0d3018a45c427a8f6c85a3063c82e40fd88f211fc8b5842922c900be0f780fd005e44f42d5915e81fb19bc1318e7301ee03e407e95a705a20b3c580402f801e0e74013802f086e098c3bf977f053a0cf48b883438c5e45f219ecf1103de086c32c8448844f089ca9942f993f25a6215fc26308e90a6ea9a802f16b107d621484f109aa5af40fa838484bb2cac38197a8848b097423a4201a2b6402c0e78f6683ff0b44b8641fd827600e402484790ee5008e0118cec83db28d46a5840683cb11043898687222d05d63ef8e6882e711dc03184aa814f153c019408f85fe09f4c1840738536091200dd51d0035008e1f8802318ea2f841f18715061e1ef476740238216006e01180c3011e31d463c8cf903ca01cc1f2991513524ae418e801b0d421ef49e38cdb014e52c467986a30d3a33da053c5bf18f233e4a62855280e7008c061808f18ea006c0f28c2d061a31e467c871709422b943de83e5073e3554c8a89b1135e26a44da892711be4ae443f833d2bfa03cc0fd81ff0996130c24280cf00e633dc3aa9885084101ce05082810e42206a011c17305960fb41408c7900e6128429d801b0d42079432c8023063a30d40b3817d2bca255405397bd0e4213243ea8d3a804707b40f2853b00e6006c63c86a1104216fc0fe802318ae52c468a90a712a603d2011c17300e6079429d80a72bca059c61a87a30f361ef4220801b02ea156c2d0856307da1a8432c982d101e395c9bd833b08b2008c318916083fb07943de8073003605cc0ba878f18f234e45a4820083db14ec03981e50f7a110400d817302ea158c1f6828118f21c5c250864910421a8c0f682bf03fa36fcbde94db0e420ccc69d8a97135e64520fec7bd0cb219244d888b90eba0c3462b41ed80361a8c0b983ed18f201cc29d81e526de1f5c0538c552bca059c37c417587da0a0463c84410e2e128429d86a10f7a19244108939126a24dc6df89272f7a4ae44d794db291a1bbc39095e503f602840b382af186a47dc489830b0f460c7445892730d3205d435187d718a905d69ed8d3882e701cc0f28c79011e326c00d8a7d15020802053c4410f7a19644aa895310fa36fc49b89b329b6158c19d875c80e7023c00d81e518ce029c32f865b18f2333c165828110561a843de83e5106226bc46f9527183e0c7461a816702fa01cc24f84c91aae33243518ccc814f023c633801b03ca1ef40538937135e05cc63c9557199d05ce38a82bc814f1ef463c8ccf0e2a029c3348919135e555a053cc79199e1c541f6853b0f7a158c086855b050220ac5588ab50d4219240fe833b066620c44d78a970f9a05cc24f84a5028a223c6ab80a7199a1a8c66487470d2e5ad48b08f09034a04220b9cc79199e1c5441889a9257226bc16583ed0b4214ec32488212f56170c0b385f90ad230d48fb8cb5305a5b6c3cf414589461294439408f803607943de81450cba05cc4d4808f18f25644667408f82e626a449a89230036051432f81e503fe197401d830f0f7a1964250842f07e214eca468a6b08da156c26180cf0676121c0ba88831d9a593c051808f2e4d05d663c8b6082e7006c0a2865f03ca07f432e803b0cb24ae40f684a105f22b941a183f107c610bc83893c5136205cc0ba854308890d0e17c8ae503ca006c0a281ed245a197c0fe865d00760c3c3de86590c92208421e83431162150c2a285c107e2128418783e3085e0f1c4d88279088b249c43b84c30996224c06780a286872b9425092b90f0e0fc421785c9136205cc0ba89270986132c24280cf0686593a21ec2f915ca079400d814503da128495c865f03fa197401d830f0f7a196432488210a7e0fc4458842f0ae617244d8864d02e605d449388770986132c44983f5819e593a1a1c893121e21dc326868108c50be60f2801b028a565c0f6cc791952197435c414583ca07b436e81450d7a32a20a2c2f9257207b413b82790dd61b740f2830f0f7a19641fa8ae515c20fc41f1842f136226bc6df88df0cd20d0c19e843b028a0054079c0f301e2172200ac0152ca90fd632488210a76110452c94db14c62df4458846912ce15b4494893b098611b406783f5129907b60f6853b01861c5c0f28a7f07e107b60f2830f0f7a192441082f903da22c217cc1e50cb2257c4d482f929b60fc4217c3e30eb90be615e83e31d7507b60f282f925721f3400d86491042128438b897b0cfe07b4a1e83f198f233e20f6c71710421924250897b0e5e079495c830f00361a843de865907c61d742e484c5136226bc0b981751b7e237ca6d866906860cf45728cf3087605140898699113e08740f6887285f332a463c8ccf0e2a138a15bc43d10e5008e38b8831004626c44d78167124e24dc17c420188821c5c25087bd07ca20c401189b1135e36fc493893729b6132cb7e846d03fe023424280cf26e9006e10082b70e1e07943de801b135231e44178cce8037))))) (q (q (q (ReplayFast.packedGroup 6 0x191c19985f904ea0dcc195823118f2191c68185f919fa1f3c1b382c50be60d0c485423188ce08c43b081090c7e198c320437384ea31e432383331a0600ac1798b972a3a0b141b387cf0fa633f46178467046208e48ed876124ae14cc2798172865730bc195836b98f23402195cd030fa617e4199837304ea1d0428e89fd078a0b140208cfb06560dac3db878b0882277c96e86a123162e5c67e82cf20f90dce68183672a3a0b12199c04110e2340ca8e82c504ea0d9c3e78cfd08ce1f4c61782310ec21d1c3be87870bf24f6c4d78937066616843198e8f0ab63ccc20f4367a55226ec43d93db00810d0e22d8cfd268653fcad186a30e4a33ea199d51d058a31e432387b70666340c2fc863d0a1e149c13a93db1362256c4d386a1279230bc38c8a9d25ba0dcc5cb433398f2042432342d1842e374c366876085830b7cb3942b38a1e486214dc7d10a7e507c4d488350dae1b6ca01426b8c4e18bc031425990d24c32128d4272bcd093e13593df0ec202d424a98b284931abc4aa8959265e1e32008c60d103a004430c861300c617a42fa84d70c2e527c7c580f6802320742f480110082207c26b86190c26018c2fa85f30c2e17e465e82491a02545c3e8884b137e26f46df8937293e3e2c5f78d1b0f7a2ff422094db066626da124c6190c2612f403140118c32184c03185f50c2a185c3048109002215649c240118c12186408485f500220924bf38cd8849300442fc853f28424f12008c6090c32185c3098063021217a42fa85f30c2a0b148218b8b108a0aec563816723ea004211fd4b91e8a21f406193c50e321e043c3947a810f1734043422b888210fca84422788c2100a001c00322c108363cd903e83fb1f142e341f59046411a02ec84500b907be018820c8007051c00141e18fda1bea097c501025d05ae25e816a837f20b40f0415390561caa0a5c27f045504de0a39492825f036c684411380960aca088c153148d03f60be803281ef34cc00d8d2881db46348cb90191f6e461c2ab802081a3161c3cd87a3001e2042062d01d20ca072c8d14099a3060fba04bc42d1541019627b8096809b1f7c9c6401fa02219dc7fd902b206e400415797050eaa24545f9833b033a3e32003c007202a007c0329097018a026200fc04d22ee007c8b5802f1f66001c80a8065212e06f482e8ef522be25a401580d103f901968be82d122fa186400384212029007e0328007202a00bc7d9804d22ee007c076977f22fa5ad426991710906136c78884b9027616bc0c789452dae417200fc02f009a03b4bbf917722fa5ad426991710972007c84b40ed809a45dc0039015005e3ecc077813b1ce62b24089848308fe121c23c80fd113e45c48b2918122d6135445584f11bce0d940fa90e906ce457c89e80970fd23bd2032c04d22ee001c80a802f1f6603bc024905f0ae245ac07680652d2210a2032c007202a00bc7d980ef027603b408988a9126601348bb80650b6103b60269177000e40542b8916b0ace00bc02b977e809b013484b8007202a0714076917e81a3092412a824f21d244f411f90cc805f00bc06840ed8c2645f2068c007202a425c8be8195037a417204cc1c522fd015e9a18941267257fc83e401f8296034c28b4007800e425c00f917f2f0207048af905d12d20262003c007005f06848be4007809a0d0c003802f00ae4172017d1771f66051c2b39171090616bc4a28ecd22fa06941fa8f10800f0d0c292905d003e45fcbb6915f0a4a577401394ef003e01348bb9171090618ecba38fb3028e00e482e9507071223c401790e90056012c06a81a51106001c788404d8c5645f200fc01f0c3e0132017d13d0496095412c8251025e43a48859181219a00bc8b2404d803e01340688f11019e188c8b8404d809a3c44068c01f034a45f2026c0d1227a45dc0a680f720ba007c0a9804d22d6163c21796dd2e8e03b47d984ef22e2044411384c122ca0e140978888822300dc89e9177029a5dfc1c284fd025e5ad47b6888309725c2a026c0f720ba00dc068913d22ee013452a88932c9d0236ba3844528c1013607b905d011a034489e801f02a6095412c843d025e442c8c0804d0c3645c2068ce7310821e6c8af950706fe57a430580d081ef007c02bc18f22f901368b2977f13a1007e00f8111009a45ac27e804d22d604dc8bb842f212e007c06280572e8e03da09bc04d22d65a5482e9097037e13f47b6404da12e0134b4a905d026e44f40df967d1eda457c01388f1082a00aa09bc01f0221013600f974722ee11e484b804d003e031407b8111aa0e457a07bcfb3212e45dc0a580f72efe45f409781110972136c8fd8f10825f44f4128829a822345dc7d980f72efe44f401c909702964c4447788a50222105ca908816822304441d480ed06ca04da07bd097007244f420a910b0296330489e824b04a243a486681ef2d26457a00fd097018a159c2c1858f0b2245dc8b5814b009a11e407b8fb3007204bc89e84491e221054885917d003e0b042d685a9128a0e94b1f42c19fca5dfa14dc29b2199007e7d9917708f239cc25c801f2efe134c26c84cf22e20b047b682cd1079007e0a5801f0b51112609780f70b06163c8b585911f6645dc23c856722fa1124bbf84db1fc9112656480f103324172097c12f089241740cc917c889339cc420812f01ee3ecc2c191770b1e) (q (ReplayFast.packedGroup 6 0x7f60b383da82bb182413092d308de16d49a285050b2e55fc35d4139810a01f450a80710e96436201cc13b0071004e29380132f32149c0098f9124b204e4a4f83688273149c3bc86d1101a28dc08d84d080270c5c903801302360dbc09c8013032a0c5c17285270dfe216c92c840b060612aa09cc01302ba060407c87c50e7e25ac46a87010aa210cc09c415da6a61f7c30887c5062e20ac08d81fd0b6e12ec1808a01081605741d781e080270c5c9298013062e494c1d4828f24b107f6a4f87df08160c0c0fe43a9862e4994af4896924a6306c008829d03750e164158311062e0f6492c840103f205f42a5437b83122944132926486af13d4279859686870edc19dc11b146d0b9613488e285a30eac1d6807085730e1c3b3941a8073012401c8bac841b3eec19d90d083cb1cf43bc41cf8c961cdc3e783bf12c5061611798be82a721c41998816823b3c643aa8f1481cf367cb1c82d50e422bb206fc407263a102205dcf49039e3f72049c72d095102061dc845880d31bbc7d3405d85ca5a1c173405584fa0ad43798068803f0a0404983d90f36000ca7887a3033a0c9418e87af0e0e511c63c92f7034a0154ba6864f2e0a1c9c040815f26f65ab48fe869901be166440784590c72219c02e91d10176007a06fd7050c6e18d42da885701be09d456281cb1db5037e31b91d2817743548bc8fc501c243ca040c0552e9a1c9c38695510c9e024c489828107b20c9400180ad0066069497b8c79063a511c3cd94f10f461ebc38380df03ae020431b8599102a1a84ad9843508b6077443386c300ba008c7e794ff1376270c43d887f01760cbc5fc92231a6902ee05d8d21198e1e9467840bb97b620ba02ec64704ea105c0118733168a179402e4023a15e026c0114081883e454a02ac28101260f6418e94f10006036402a80bb012653c414083d9063a03640018913064a02b4019879b0f461ebc073808102c2551c40a8671095e10d2073c28101260f6418e94f101b2000c3cd87a30f5e037c31b881506f6099c2ca82d08177024ca78828107b20c7406c80030f461e6c06f80bb03ba18dcb52881481b3057c2b040bb8502024c1ec800300ab161c02a820c8127062c001405584ce0ae2001d5c1000638a4706809300aa18dc31a850901ce03644f9847680ab000c04980550006024c15780bb0c82198c13280e68177572c1408edd00064e6c2de85b5012638a470682af304e0ea4246826b0a12140c08e89f32d3a1fe4406880500e2393c1e9885b0176102a049c2812b96054c76e98270752000c2da8647082e09d49cd8185012618dc31a8db6812706140f2880b100e18cc5608de512861d5404941e5868637fc4f98662830b18ac084411d8c563712073c007030a00aa001c0031056572c157969d023a0a041ec818f01ce18ec6a4880913e61d840c082cb1dba5a0424e843108ca15420dcd949215e026c67c908b0f6a1e0a08ec28101ce609c12040038502609c0738241000653c40c48a368007000c0ac811c80070d5c14082af2b96383476e9827106e000c1d48f89056a1c340a9992f1fc649d40ef81dd03721f1c0b381e517b620bc96e89a917d617fc91341e597de2ffc5e98bdf17ea17fc0f240038502572c76e982706ae20dc07383a902a664bc16581dd070a383441b8e2900061594284400383120abc7f183c504ce20fcbdf8002878b06241578fe31c5238343b0850308ca000e00183e50c8e10a2001d1371e1a000c882435781ce0a042c398fd0c75039e1ab83c501ce18e440b40e7878a039c4f9815f0a4601c21e2c3570502609c210883f078a1f7c51a859924f6018c0dd43c586ae1084140982700c60abcae583c5085a3a2a1e2c35705021084c1683d9304e018c93883c488430a04ae582af10565a741ec84210c7e1ecc28581ba88430a04c13806286af0abc1338281304e1084031863f10120d5c51b811b0ed90d5e41595cb055e099c24c8281304e1b543ee83a90842018c31f87fb06f61ebc1e988091c1a49d48658e4b09e60d5c20583970b2610b6ba381ba88533f1419b915086f7099c4158a3506f5108624c82670ec1107e1238006882f0d9c27f8cbe87eb324413a4185881e45520c1c1850306174cbbb43a98fb60ea208ec2cb0239002e005946103750fbe077889884ab0d4493f400384aa103c7d89173000645b21e2cdc51d2207148958415200d0ea6706886710ad0e1608e81b88393056cbf540ffb26a25a48cf40f58b6a18ac08485e9142e191c2f986130c5216ec2de85a101fe345467c8ccf070a03d483d89531a664ccc3e18a5f18ae1f847558ec90db2306a07fc5b50c5604242f48a170c8e17cc07f82c50912336207fc7330b6a18ac08485e9142e191c2f985a12a2e0e143e8872912ee630c178816702e226fc4de89bb25024ccc964857b278a170c0e480ff0dd65bc21c2c62b0c26189c3148f13101a4e221b9c0630c890d9e30082c48667045c0af8666822f21c429381168657207c3e98846846316f433341178c8a00443214027804e00b43f688ce815f17e463c8647066608c42938343015e33f41b3832b0ef21b0435f8760815f31e432382310a4e1d0419985f90686077c0ee811719f61ed438a8d030e6e1f3c2bf98f307ba0f9463b805d015e1c84bcc882b05961be43e58a5086cf412c27c876086870424320423198f2) (ReplayFast.packedGroup 6 0x176414a885114c2102201bc54d0a9e0a0c0cd81af157239940738e4d04ae033402580370132022401980bf03f20aa4043404b8096012416c8e7703823f42066cee1019a070418040cd9dc606f47744099819a4dd2047c7ff0fe620a41778099011e1ebc2a7828301da04a42f480ac81db1ffc3f98099008a023c2a782831052151c6b587af26f621ac40582ef02be04ec32b85d30bb217540a8973d0bd62a1ca1586bb09e603b20a8c40710a2100c14a81f905be3a4a09dc15f1052023c2a38d6b0ffe1fcc02282ef025a04ce4338406825b20a4571840d09f617340d996870531023e022886b0ffe1fcc41488091a920c9c047815f02aa04b409d813315c6103427a84fb0ede20dc2f04133b192101a096c327013220a452b819b02660a0c09681513172101a0a8d76f05462982096c19b02aa057c4358403017e5cf2047c04510121ffc3f9937b1052352409690c5064e21ac57884b1300e023c2e7920a811f17840d381af0276023c41b413b880642fa096c0991052169c22896a314ae50a2095cd73306104a62b096ad03f102b62a6854f0cae1a4c01980ad01f718940d940e3864a00ca022c86700890266414854d12d901164388837120631e44388837008a04ac02d88290ffe026403f937b07a635ac071860500fe1ba48c181ac81c718943749183081217ac1004099808a0cf40e48871106e06ec63c8871106e0114095805b10521fcc3ff880b1012064404c8d49162615342ea8d6b0b4e090416480e308f6101c8ab915d1f5a456c805848707dd02663d791e4808b04ac43888290fe61ffc40482650132295c41b817f008a07ccb4e90c52d461c14349872707661134312867525f601c2022cc79013221c443388370fe620a43ff8a5704ca04ac02d880b1012352458985d90baa142c6b589cf025203ec1d989a50812554c022813b08e604b424582f904820b242fd818b12d2137c0618efd20223c3c5608257009245cc66083ef165d04b663c880b10e209944338837013220a46a485d50fe61ffc52b850b101204ac02d8b130a9a273c07d83b30276269432b812d0c72127450182dd1fc504b663c880b10e209944338837013220a46a485d50fe61ffc52b850b101204ac02d8b13139e03ec1d9813b134a1024aa982410d8e12446e9812c827701c43b096ff048103ee203915881331fcc3ff80990276054441480fb0a15054631281b482770264466412d98f20994095805b10521fcc4058fe3059204b46b58c790ad60e6c2ed8cd917ae31a454d8c20825b31e41b1856b0bb6336466988a719a904ae04c871e825304a4807813b1f5d04a60a086b0812302440db8425013321c441b409198f206c426284c11b4a163420696531c6a0264096807300b604a413e805d02a20244095828482a331e42c696530362026471a84c1081a3694096812900b6131415880728123594c11680d700e208ccb4380910262137422a83a1080904b6b4380912ca629041ae812d062215242a584dd317904a604c858d2ca6035cb4381b11b4a103413e805d045a08cc0a887210b0a5d7c3ba870902521b220a8c837036a11dc0a8876d048102662c696531c6a5a1c04881b1098a13046d2840d06de0a748c1809905b60a4c22a84ed0fe2090204cca4101320d7216dcc790b1a594c6d2829d23065a1c206807300b60a4c22a82b1825a0a1605791a2836316342069461036206d46d28285106e1092142d65306de0ac414295812606492cc3742b186de5a1cb2984cb05b6194439082b10eea1c241c788c31485132ec339652898b163420684c528c206c4b43885c898b1f9cb4444c1a2b642340e090568717189400f40658f3a01941c544bb8fd60c54a54974731fe49aa257d5072e8e52a2255d747072d12a618f97c082970c7c0a54107a0de474c0e68f7e81f306dc0dd810701f1124e28d92d308de182424944a7841e2942252c1a103121782251c17d1869123663c812518ad0ace39982b30ead12261d397e888ff047c23ac7d3298111b61d794bf29e206540c497ba88d3006c5fb446384c6551a230c5350569021e25880868893352493241f58a721eec0fa4445a122105489b443f8fc220a43e2801d0db2565221eca5729990756092857d03aa116c05b84a6885f14dcc55404f8d4625bc4b0804e885b3c1c8a5442983ae05aa1e9d26f0c0604141e940af8c0217fc057408d811a06ea1adc35b072d0cce1998617005508fe2ff823e866710b421484eb0bd217d4438823102a60ccc36986d10ec204243239388885b12f4214c837005510861f98006883f05c482641058f5e0c7c08286f083c748a4c61400b8016078a200c86716a90f6e96b82611a3d0f4e3f68b12878b0fcc10a97db0e5a02d436384e90f2509262508248877f43dc8a08755228d0ee604d80c2875b072c0e68f3a87533d8c82a436f85fe594a1b4c80b0c810d062c0831086631d44aad43038ea20902180c1c51dbd03e607c8354813f00741ae40879abe027c043428f8602311c147830286030c04181ca1718950c0663c830118910a3e25e86fd1862305c300828f187614fc9e2887d13820c0c62484e7263e3112181c4bd1862180437e8c17051e30ec29f98db27890a3e2f3828f18910c061478c3b0bfe0d0460b8c250a3e5ebc9dc8c310f9e1824a3a8c44851f17a4a8e920d182e309461887190661))) (q (ReplayFast.packedGroup 6 0x32241018273174609dc13c86dd061e0f943dc8b1f164612440a1824501aa549c5378c43074e16d4681940701e2043435097851a3a5bb46918f0b03d6150400a410d8922554c0f28d2281ab09140a185a1040200d46939559135e237c49b89b112b63224101827704f21b9436e826f061e0f943dc8b1f164607ec1508e830eb2035417882f5254232fc28885b51a060104a198489021a4c02150c245067207ec10080351a4e55644d4922d135e239c644820304e62e8c18783e50d42264468e86a31a461d243ee95530d32310c10e944506da4bc2122c1430402080c36e83e50b4208042da804130fe3c5a0a1c201006a349caac89af11be26c44ad8dbf1912080c1398ba304ee09e437286dd04de0c3c1f287b9163e2c8ca0382451a46050c62195532dda1a8468e81691d061d64700866501aa0bc417a847d03f60a8419f83a710f221cc21d92a1197d0a8617a83e51d060354aac89b510fe0ce4150841a82870914691820119120c3c10186dd0f720f9401a94071a4e55644da887f135e239c46f827704f209cc3728b1f16460e7ca93819f25e210640fd80f102860bdc17a993d1a3a0a84ab8836c85433a0c700847d124a0adcc4242458402322418782030dba1ee41f28035280e349caac89af11ce0914621839f25e21f5cc0042458402322418782030f720f9401a8d272ab226d443f89af11be09dc3728b23048a0e7420c841b14de0cfc17b81d70286558c741850f215e0dca122c7e1040200d46939559136236fc12290af0402204c40b87c30d425e1468e42458fc2080410186dd07ca00d469395591362256c372826f03f6010404d8813102e1f0c3508d1d1c7e1d6482c8cbe806b010410083290069080e64483c104020f943dc972e83cb540c785419f861a60620accfdf0c4a05648189025206905660ac91c90aea46da0acd025189904fe0038201027e0f841f2819519122fc47e6844b03f634740209919297e1eb465f413f87c20f9464494f117e1033e24682b0805f077c0ce84770b7618dc0ac819f005e1e643d387af0f420a843ca8139207500be0cf85bb0c6e0564017879b0f521e8c2aa834b054100be315861f031217742dd86370c6a05640f2802f26fa474c1018274805f18d431586370b76067c00782bf048a19acba3802f1e5240e48e291d521ae43d48a980cf027e12147c241e5860e0792101cead1d8a1fd20f6d191230e40648879143219e467406a8049027e1d5410140c9882e1362023c047019102a640987e9101d029e2cd80a920b500ce1a69856805b1a4cabc820f2aa2494c4f685de800b20a40538004805300cc0f6880b094e0ebc03380290c0a1aea014c62100520d3c1a889ed2aa2177a014c6212eee1a4c1f98029005a194a0f6c80b0fe600cc25383af00ce631c4388867076a20a42718309252a03a435d81ed23be0fcc07c44e3901600cc25383af00ce0edc17d8605324d07b6414840703da0fa42f844a7896200cc2718631076e0ed4abc8625094e177a271c6310c4a1a4a102cc79040903d663c80f4837331e40dc40f798f203da039cc7900e5016e63c805a844331e411044df98f21bd226ecc791b05136e63c87aa89b331e432344d798f2252a26acc790fa9134e63c8fa889a331e479144cf98f261b2265cc792f99131663c8b70898331e49c5449198f247b2240cc7926d9109663c936e881b31e458d43ef98f22c5a1e9cc7916990e8663c8d32873731e4627438f98f230321c0cc7918810df663c8c3686f331e45d0437798f22ea21b7cc7916cd0d8e63c8b9a86bb31e463e433d98f22f1a193cc79190d0c9663c8d20860331e45ff42f998f22e4a171cc7918ad0b6e63c8bae85b331e468742b198f23452156cc7919350aa663c8d38854f31e468842a398f2314a14ccc791a5d0a5663c8baa850b31e469d422d98f2325a100cc791a5107ce63c8d24837b31e469a41b398f22d420d8cc79176d06be63c8c02835b31e45f241a798f22fba0cdcc7917f5065e63c8cca82ab31e45c5415198f232f209dcc79183904b663c8bd2825731e4632410398f2331a07dcc791a3503b663c8ba481cf31e466140dd98f22fd2066cc79191902b663c8c2a813331e4675408f98f233d2043cc7919e1012e63c8cd8808b31e45ef403798f231ca019c03307da0112019c04510521fcc3ff880b011e0ecc1d88033006e012c349957904fe35245898d6b0206273c11988cd032e06342ec812b2e7a605c120404b90521fcc3ff81a703361da420685471ad500de2f487ff10522104019808f07661fcc02282ef006e068c0cb856f025a13ec2f040378ffe20a404787f305de00dc1bc8d490baa03ea01bc7ff0fe620a4047803310820e6c18f876a8067023c1d887ff0fe620a402282ef06c60df401b803310a614cc2044033811e0df41d8804506c61ffc1bb8829070215342a782830066195c2e9818d0bb207e414a885105c63a4a019c08f06fa0ec402283630ffe1fcc1bb8b13101220a41c0854d10160bbc01b807f2da63914058854f05060eccaf5942b1cea23340d385d1055a2ae473280cd16720374726848104ae0264044803303f20a5442882e2806f1ffc414838106ee0df41d8847b08e600dc0c681a7120500de2a6854f050600dc2e685d5015a3c740d9403790160ab42a6854f050620a44048037015a07e415482a70366) (q (ReplayFast.packedGroup 6 0x420442789b11b7e42041db83af0cce00c4a6d80c0806331d460393c918e1001600280310212004400783dd145e285c0d0818f2952101ca2380c48063001401d80310093388c85b40438cfa1cb405a804307ed00ee015840f22a500c650b8005001e0f7451787c5233e3b14204840705aa0c54a548189017204444eb4005801e0f745178001142e00ec207804900620f740078a170076103c0248411145e00041f0812b10e20014203909d0c721894a23919b2032072c8308e7103165f4422b807680930044314862d0c6220dc19986bb05fe52a42048195012100ee00783dd142e00ec02480110c5218b431886bb295206540d5949908120242024c3dd2286102420382ff293252a487d819d2f8d00ee50b8837000a101c8a140318cfa1cb405a804309d20fdc31c8792800b20dc00783dd145e000450b83e1062a526c1e2843903f604ac840884f1352479c002809b323232043d28c8a800b31d463898a50081000650b800f07c2001401880012d9e323c97998c70136019463f400180621edc002800f07c24bcc095871925ba320c50087dd105200046ac846b04e500c60028a17001e0f8463a96cf25e631b4840812b03ca16747a38c68803b20a4520809e800b285c00783dd000a007441b8029318e28bc36586892dc62904080401d905200741da83af0cf1001650b800f017600741d78407001e285c1f080bb003a0ebc41483e507ba4074002803b23320504024811906920d441aa87f721a21f741c391a51906420424380892c02090c01894bd08ae462c32f80c199160a3c9e48c8e811320a41a487f7234a0d4486881192ee243b43818a090d061294060918f21421e54069848b232901268cc83af10521f147dd80ef00920d1c1a985c50fee1f748d28c83249643b4341918f268612fc8c540499f760ebc1db87c507ba494c86887a30632038440790ed2c0207dcc8d86c280770ebc1da87c5101a1fe41c38c33234a1ec41a98fbb06360c64868800901c2094c45290ed1182299411d8209089e197c90d918a800b01240078a1707c200741f283dd0a8e15342a78283000a0d44083897521a200bcbf2880d02560cd401d90a1231646947fa813d04a6197c0068c8b18da4654289822a800b15343d087af0b7e494c7dd820f001203bc32b8005113e41940448176820f1e8400787c5101e0edc1f083dd06a225d409583352d02041c8508ff50c360dca083c7e9034206746db401d8f8a0f7451786cb003a4524208840f214200ac06885c524ca129401782ec803b101c18a801d2936527c42d84bb0872437205dc829142e003c1ee8837005228bc36586890c4a02ec2048407062a358ca4d87e1072e17541708297036d02ee9969142801f0f841f281432a3a04ac007810f142e1b7c039400f801e01cc1f083e5028612f45df97af084d003e1f083e50286016c1ee95bd177e02ec00793cf0255003e433873f0e4217cc05a852f04b243acc2883f7001e093a05dc71b027d02e615d82b701760c540838ebf1efa466c1bf8389071a0ea48798b69049607842c991c92372053423c81cd01723c9a0e6c19d034652a2083c2bf020e3dbc0e69060857f37640e68d78820f02ec1c68315056e2da42c98505056e18e408340bb9e020eb405d42b7856e41247aa81cd21650ade78f8f4a854312bc1cb41f58c9207d2139c27f0009089e0df8867044d020e041807b0b721ff2103c3e10e76081c2ae89a90efa20ca122c567024a29d2119c2810e4e085c94b974c840f09cc39d932484074ffcc4a93fc80434474800912700423e8a0dfc8671b61050e0df8bc0827f1ee43da8bc280cb0f7409f81430ace0194204843f181e0404c404065825621c450b87b5279e322441487430e42296c13e82ff2086157c25a84b709da0ba40328407046600120f2c13f0fa218044254143942e0ab43e88601142e212c156413f827e26fc6df812b0462054c350896f006d04fe4dd887b12e204ae0958a1718ce04fc602814318c607940f5801d058a4bf44dd887b2d9e4b6462f41eb942e319c0f5812b03ca364cc6382c525fa26ec43d883283d7043409541e598ba04ac50b823f18cd050e061812b0f6e285c6338143058a63144dd887b308d050e09587b7308e26a48f38a1718ce04fc602826119064c7c2ff98c718b904fe50b8c67028604ac09f85e318bd0576249815c8287318c09f8c5f142e319c09588390e424b9c96b827119060bfc4c0413f942e319c095814317761ee46c9973918c612b40fd952711b6237c8f389af027d050e8428a1718ce1f4c1b2812b19060e1cb6786a118c61c4410392bb1e0a09c410e82f10e9e619209fc8310dae4b92086c7b7018503c640a8029101d0056100803519120f8400a8bf1008203a604d8420806b00545f883eb006a4ed45d180f11a4e0bcc22582150082026c09f802b2ab60c2494a80e9012632fc22c8db681e300545f8803501ab1c8418b84a305960a04a7891df07d620ac3e294bf13ea526c55681910b46004cbd48460806b00545f88577006a1d0c06a8a95197d035600a8bf1006a149c10095a10ede347435098f1008100d600a8bf129c20fac6938041013604fc22580d5006a32fa06aca9505ae4bda01acd1d0082080425c98f127ba1a8c22c84671a45005610083e5002a0fb48578006802b080401a8d272ab226bc46f89b11b7e) (ReplayFast.packedGroup 6 0x8b40b8841f11fa373c8318a7906024bfc18587c507ba21049324093810a024c1514091810a0a8c048822d01270c74a614091810a0a8c153841f2b2a0c02042c085142e0a12042c36501220a9c30087d9012a0a5439d8093108a04941b2808f010a07cc960832d032e516437b828b0a3e17cc98a97cb016605e40b640858c0a0214205901a812b0d9404a8091812208b204ac2a7011e024c4228365141e51640f981670a7218043ec884b2fce26f44e08197266622d428f81d481270a9c18094670c02239c2384091865e0eec1538125142e0a14300892103e6181404284072035018e2da8063271d022e0d78045034e2bcc09640678b6a18241e3403581ea019a00ed4d10459004602a83dd0022111c8508411229200d40cc819101220074c12829d06c100760c881991d0e05ec00e8e3b07225a1c2eb8292806b111c8508411229200441ee80350376022c2e7817b0722007600e93fc8117022c04a83dd088e00d4048801100aa3a1c73898b70ef60e4414f812e8117111c8508411229200443e28e871c7621044f24035888e428478d80cb0822452400887c50652015408c835121a200d4239809302fe022c0ff970d21da0a24504813d2039024e008811900aa024cb8694e13169024e0088447214210448a48f1b06a2434408c80cb0652022e7b9808b0146224c45f94f721da0e0c71d403582b609a48508e8716723dcc0e3825f234500460498189012200d40084093a14210448a4809303920042049c3dd2bf200d602d818680233eec02a83dd012600d419b8263053e086c8a4801108be03643f0867280230f7402a8091012600d414e81bb0002016c1ef8327037e004476380728127024c0cc919e8127024402d8001034e0f7422381bb037e004476381ae812301541ee80912292104485080d1286102461ee805523be0eec7dd800128620a04bae8203203a0244868803507ce04d2048d3e502c6057c3d1829d08c606ec0d4806280ab027c04883dd1fea42840af805513e61db202ac00101220f747fa90a1013e3c6c01580a9234606fc00f9199232a624431d84831f76063c2f4814720ca1364089809302ba43b4194803500aa1a52054c011233d027e1ee8ff5214206948cf409391ae535c09b4091848e4522042d2710e8a620a02ed60d109500b63e180f6803f077c048809f0c6e024c003801f142e187c31a8161005a203402e877900b601cc01591a31d4617fc26e83e1190900b604f81df0126285c30f86370c5618d40b091a3005a1d84567826d104a5dc475185b50d2609d2016d1a3010a16cc24d8f71005a3a8c13a405d8b7609f40ef8761159e01744f9409f8152203404f40a98126007c50b8637000e187c315807300b616d405791d2813f024c00f8a170812027c31b86352086101c0ef861f0c5605841d582d1005a16cc756827523a5007e049861f013e007a049c3ed0c6e18d42dd845f0b6a1fe44028a170c3e18ac0ef87610346063423d840704ca085c74280930bbe486c6db80c92345027e072809184d211da044c0bd07f101de10283df03d5015e1328254809307240dd40398002001a01ac20d000d00ce3ed84032fe900c62d68ac9074a0cfa010c6a90d56117411292d4802f2134c5392ab002d004e4da89c32409003e31c80a880170a044158311070a083c2a540098272387a000ca1707ba000401a8343062e0f94a7884a3001e004c0ef8031031e06240c58a5106f611dc03896e71f92002c2d191cd08e640e40a0800901de22a425f8933236616bc02b81588027003c0008035062e0f740098343021242dc03b804908260ebc01582d305fa0bec2918172801f000401a831709460b2c14083dd00260d0c41588370112003c19687e11ac60ebca4d83990b4604c41cb869500421d1c12e4021875e0f747cd846c801f00d4000831707ba003c0098837011201dc04e94f106861f1441583e52dce2bc4048802102de3a440c8841300650086000831709460f7404f85a303f6112ca7882cb001e20ac40489ed1a92202c01c9681299a104cbcf8020813f53c43b189ed1f99024641587c506865b9c57883170946027422591df05960b5417e82fb05ae0b3c23b9771100202443b188091a925a04a66849d0c423a4a048d77108aa2caa044c3170946477ca7882cb105600c41c5818914a20b5c224820f0b46097203bc3dd076a0b9403b403987ca3fcc83f8f97216a42b400480ef04ae121c25f88a50072395c4ae86b680673bc4459907f2002104409e90fb0386202440580331ebe44b489390c305be121c50490da802721c400980312f1e0a1c55683a280ef3a4420897c4806b003c00083e507ba042c044803517c22f5423492850e4e059c489807723e90226000810b001e00041f2823f092e01041ca87b727b64b744d48beb23ce4bf45f1932904c22fb4ba48bb280ef1d3c2fb4031862e00c4169403b8d9a11346e84031a97e0624a78400f80020f74347400590765902000c3e10002001450b800f0f8a0f7401d949b076a0edc333876d00ca00c40848077080e22cc8cf8e7b0fe617bc00c80f906aa4a54152855108665334166971280ef0da435d4031876a0edc33380652a3a04ac38c81df0ec2101c15c84672102320c01892dd0136303c1228c7e80cb1db43ef85b50c1209049c3876080770f84a8e812b000a285c00781fb0432)))) (q (q (ReplayFast.packedGroup 6 0x37643d8140809f13040278143008a03746eb404f851e0e6c09d804f0159050eba487d3061a26f44dd98ab17fa026206ec19b0d4603720a0cbdb308d04fe29185290f2904f604d8c7482734824307817f0b3d03f641587dd0f8a295c18b87b10e92423cbd98431046a03f209bc1a7073e0e02047c751011d0076994801c822f045c00e40658ea2019209ac75104650326064801c82631d44272412f8ea20f1a091c75106e504860a9801c822708c400e41118ea209aa087c751106d042625e801c820f1d4435241058ea2137207cc7512ce103be3a88d7c81d31d4434840e58e7a0072071c751098903863a894d281b321c400e40d58a4e0072069c305003903463bc801c815f034405785ff01a6631c1bc40d38bfe034cbc8804081a71edc2ff87110bf24f24bc88b6d09664b745cf40af815e285c03782da81a3285c06980d1325e2e8a068c5ff01a1034ec97808481a317f45ce40cb8646038a064d7ef01a903163d6810a818317cc1e240bb83061c1a05cc8670bb502ae43380aa8167219c7c440af90ce428a033c4bd00cd018e25e8062801f18d4007400b87d2002a054c07d03dd028e43384d6813f0fac1a14095820a1332042c845015d01760008b3480a71e9c12e40479b461a2a019c7df00a5007600e8047142e33da00ec047003a00cc02e81f1000217fca5c829b10fa335c28f8aa502ba26a43708cee80bb12e411f40338066021402e8047003a5fbc50b8bdd0caa33da047c495027251aa019c05d011e0d9404a82bb0066021204ac08f010a011c55d8b90811f023c0238cd700ba0d942038085011e00740928095013e49c40238605029e33da04fc8371206021204ac12506ca091480e810924e2240a049c46b0d3d017602e808fb18e021202ec05d010b011c020405d808e30a402e804719ee1f9c200975080bb011c66b805d0052608c023801d00024bf44dd887b135633a46388393257a2f7202ec01d0002001c1f6804719ae211400e8c71072602545ee4047808e285c02e801d25fa26ec43d808e808f285c023808500ba00747a98cfe810b64bc50b805d008e021463d87d107ea007442589bb10f64f6ca8e8c62810b024c042409590520fcc21f8d6301221a9416e8334812717a450b805d0c02024c00e4085810a000400e4085942e017402380851732025400e87b7106626a48f3922d0a324b5c2fc8d0d0dd21ad4aa991830d4207ec336988d1a0d025650b832f00ba011c00e87b700ea00741fa80010caa5d5c5e287190e2a318c33e8c8a812718140fe88cc810b021450b805d040e0072042c047010a64bc63d4085942e017422189bb10f600749ed951d010901760238d13003a017413a8d270f6e0004a318ccd303a027464c405db25e017400e800101d102461d784ba80bb300464c85e900ba5474666405d803a241c2294047b18e1f9402e8d270fca017400e8001294e26a491d8c990136011a02ec01d00023d4c02e87c9318e0f6a047c01d0002529a02ec01d1ea6631c00087b7065e628c32a8c8517da0fac18b87df0b6a0172042d92f18c501be000804787da001a008c011000d007600e8609008d01ae3ef8a350dda14dcc68404780de08b4042801d0b6a1f7c04883fb0546011c180831707d601761a1800900c9011e0358867050a01744b989bd11ce1f4c042801d0b6a011c0f98821061a59d4a60821d023e5efc29b808f06e21efc14c9465187e06f2048c06b106e01748cd406f80d6219c142805d008e07cc0b894af00dd02160358867050a017402381f3052a52ac4dd92c900df023c91c809e80d700743f2828500ba01bc0de87cf09b601ac2da949f0602011c0f98085045a023c960810b032d02161ef88fe80df01ac130801c80d701bc180806b003a1f9414285b50fbe0a8c02e804703e618240ee939908de023c0de84db0a76192c195406f803a16d43ef87c501062244409826d00c901ae033801c80bb011c0f9805d0bfe0a1202ec7e50039011ec63801d808e07cc00e808505460a9c300806f0509011e00e85fd054d0076023822d054e01740f9801d06020c3c1ef8a1c803b011c00e805d01220a14738808505461f9c41387c500d6289a048c05d03e6011c116801d02ce021415182a714f20c2c187830107e6085452083af293628bc21c839903f61154047829916fa031c0cb405d810a0a8c02e801d096220a41d78d630ba61754344405d854e024414287d1003a011c11681670602016c187805c81230214151806f8fce219cba84047803a011c0c081f2808f021415194c7050a0a9c3e885fd003a059c051979c803b0214151801d04260a1200ec2a70c02247c0f98091054e1f4404282a3012a02a400e845b00de0874425809312a1007604a8091054e0214151804713764b24af384a10126087400e806e812712840cb849f0e8e0254422809313c21022049c085054608e46e38a86808f5094153401d81260a9c29f87d10af215f40908123023e025447e808505460f4c0d981970a3e02e428a892d008e0074a1095e6803b0f4c0d986eb028a087c0f48295132a0072023c4830fa2011ca9180b304a222dc37193068173419c27e8dfd0c4a41a2059c0472a46074a054c1f3012a0a9c0de931f014726ec96495e70942027ea8e8196812b021415181712e9608b2049c2a70fa24ccc4de884a81230a9c04897470126) (q (ReplayFast.packedGroup 6 0x43403a400980ae002409d831d003a0b141f69821186a5b9c0a88167158e055200ec05f021200ec096800f02a20074004813b108a17fcbcd89bf13764a044ad92c9240256bc0958063063a20ac02c4063908a059c8fa4059801e0544061853b02aa0bcc3f685cb0dd61b6c1308609058e525c9fa8059016e1a8428798a12e2e02046e8405f807604b40078151003a002409d979b13764804ad793b5025500ee004813b00765e1c02bc00f00ae054201dc0090276042402f812b001e054401d91e080bf21141f5804f0015015e061853b2fc204aa004c057058a002400ec7330e6e0074081400980ae0b1400781510bfe1f4c91a89bd001204ac47f803b0211002602b82c511ce003c0a887d3001204b418690e3043a4b4c081864b152e030a004c057058a0d941f58317013e04243ef85b50012019202bc3650c02015c91a89bd11ce519c0968845001e0544490812b28b2059c4bb40578c022114371800f02a22484095897306ca26f44dd88e72592519caf398e7025900ee1ee83bb000201dc02b8063027601b439382192fa2421401d810300be0554c1f82fb02360edc1ac406d82765d244df8dbf137626f43e983130186132c0738f050c921eec0fa8acd05e25e8416281fb02a223b415740638002015c09d974913761f4c18983bb00ee030c350838701ce19243dd97a1001e054202bc3bb00ee1f1400083dd108a526c1d781fb0432132c073805701862b344af91e725ae634c95481030bf21f4425982c480af1a8435181750122040a028c001142e0fc439987130942059c286804b0bfe5e6c2da89bb13824b2445a85cb0a6e1e1c02b811f03a2075c20980510a1e182418140578b6a1824bdf404f82fa0a341eb404989322362012c0252d19011e171838106fa00f409d402983ba077c027847701ca18d406980d0803f09c4506836e801f1dac8f287990f5e1e8400f85230a520124078800f0eda2c9c13386ce801f64bc302801f01aa003c024812f00da016c8f287a10f3203c435080290a3e409c28787af123e059c3b585e90962018c41480572e8e064c5da84f3302e15ac35a80b90e1a011cc38405781aa285c0b2927104fe19ec0778747323e08dc02b84f301be5492036c605003e03540078049025e00a42f484b10d11012600f85290a4647943d7876b123e18cc2de866304160124054879503260d7a024c20b0f5e09fc0a581f902522c9c81d401fa3ca1e843cc85e9325e181448f8e5d02fe12c40078063142e20a4c2e863d005203640ab88070b7a16ec11e801f00fa547c06d80d71dfe0efc04b80490d1201b4bf582ab1cea04540f689cf1c9e39140939099082a4432036d017038a426a00fd00908ee061405f400f942e12c4302992f123e17a48f298f7031a062429287990f5e1e84036800f080e007c932805b22b101b63f08a170c0a64bc2f4876b23ca01b43cc800f003e0d6caf0401f8052007c31d407b8bfe18041c098c706f901e622084c280db02540c784cc80d3623468b406782560c3c59e405785220a4c0dd404f83ba03940904049823a3be2001c3cf079a03640878a17050220ac00182b52b96383415786210c3a013c075992f00921f7402b80690d3e5ecc3e3840b0ff61fbc4c6843c80af18741e68a1724ea019c205805704f5019e93a83cd01fa015e404833b0d8501261e6804924965b9c34a4049879e0f3450b882b00d2102c033805700921f841cb883f0119015e3f088090ff6015a033c7e10f8a09ec1d7805794ae03bc5238396809f013c1e696e7055e036408780572f763a44209844480af015c0dd404f879a0abc14082b50e1a000c30e86210bf2572c76e80d9021e285c2f5840b0c12181403f807b2996013c1d7804880b3039c15e8103007e0552027c7e1016e07ec1e780d9021e285c0b3882b1d160e5c35087ef24ea14dc04b81b931a626fc4e08dbf12b622d46ad81d3082a10b416280c3009e2b34bd78cb6809f26fc4ad844b07da5b9c02780fb06f252ec064404f863a01b461a40479312261c900887b23ce4aa43be87890fa2645c1e1835c804b1f141a08078801b0354023937d0222148c294863f00ce11ec3ca8163001a1fe440296ad0ac2101c60d8ef710560f341e7904109da1ec405d803909b20092023c0471056209c0278406808f011c027c3b307621db2023c05901b204cc50b851f0fe61ffc05083cf0f623f843d98047081614dc09f85230fe600a44048143299a0214a0898d301ba013a050c5230a5211ec433840707da148c29480d9022218e40508acf02b606d2050c05901b2147c291852908f6219c31c80470052202483e84cb10120e742878ab91cca029c205840707aa0b5427984ed0282000405e830b0f5e5a74399852b01960abc4df89bd086a028449388e7086e05140a382c51cd604ea0a3c4a1098d05161b58e6b0701050600084d480b303643f987ff101218e408885230a5204fc28f847b05de01642288081157e0f3c1e581b4808f202c4048597008e0ff46e940479016165c23297bf0a6e036440494b1122e011c051804f8fe6202c3ff88090a1e207c0878529027e147c23d82ef009d011e405859708ca036440494b10ace00a40a08529027e147c0a1847b17b60a3c06e92d7184e30f452284e1008e611a06ec0dd1375050606c80290282050e433813f00450506ba489bb027e) (ReplayFast.packedGroup 6 0x4c6c10e801102ce011c1ba804b0f4a0daa008c10f1e5e189427e8228800f1d1c003805523460044580813109fa1a6a01ac0312a3a001401186a1070e004c01289bd26661f1401b838f09a21e943e987dd29620c9c078835d0b42180409294dc80635474002802300561a8c35080132fde00c419287a5010d00c6009884523be102c07e94f08057008c3508387002600944dd83f3108a0a3c04c802b000a1cb405a80c509d2101c06683130b4a03ec02c94390bda1884349402b8026008c350838700620262011c013004a26fc4ad83f300460bc4179802b006a19f4a0d8219307e0014b5a82af2aa25c1438994172ca60acc1bb403587e603b404c96a7000a00c63d2800f01f500ae0098025137e36fc4ad802300560bcc17889bb24020fcc422870f30e2143c0188005287203144a796a704de09c41bc8171079100c60098025137e256c01182f313764b246df873312de0be4007874f008217fc2508031062e01ac016804a8063004c2ff82f305f20bc401289c1116a2114203803705d647840b880b70826074a015c2f107e602b407196a7307e00144b7828e804b5d2403d98d28047004c39988451ab61d7c36e87130e1e143c002867d28720314066828f01f605c4915401b8f865aaa00ac60900ca1db4a5f818902d5004e50b801b00260fcc01c80010136005409e87110eee00c200ad7ef013a112c00a800519da05243da8cdb0fbe108a009c0350046143c00d83f3002617cc04e94390085004e00d80230a1e00d41f8809b024600ac009882b2fde53c400a802501ea03fa015c3f101360fcc003802b1bfe104c40690aa806b006c1f8951d000a004c0078317002a53c4225816714a2228c1d0402380360fc404d8023006a01340278407232a1f7c2da852d0a621b12027c09d009b00d4007801500360fc400280130e261284a2c81672bca255449384c30882112c1d0403580360fc404d8035003a004a01ac01b00461fb400787c5013a015c06080a502320c82011c023005f5474002402380760ac400d83f101361f1425c8713002620ac1f597ef002a48e44aa895912b622dc9fa82db050e5b9c04f83a305c62bc40678167242e40e40eb8034803b0c5c1f5882b075e216ca4f87e129e2358ca5f893d145e16d4012802f09520e5c6ff868d00a5006e50b8023003a013c5e49559136a21fc4d492b900e604f463a951d001e001400a81492fb2006c63f841b191e0e743e1804c809f008c0278be1303a00c2027c0230e22007403987b9061e501c0b88031801e0052011c01d2a3a004a00ec01d00021c4450b882b02160fb4140992f000a00e400a84a1106a26a495c8031063a1f841ec81670b9214dc4e580228063007450b992f002a042c00280010e2220d44d889271b3626a495c89af11be0fb401c810f0136052425080b301562b9466d87b9061a4bc42da819f03b2076c8b980f3311600c200eca1707e2285c04d882b02160fb41658281000a1c4c03396e7063a1f8402791f505b660840b3873505e6005400e80f72bca27d4393813512aa19cc108895b0b120204946854b1ba61b6435083970eb611ec406850f03be048a033c10b142e64bc0d782e3073e001400a80f707a209341544063973e1ab4641405f80021c44b9c92dd187901662f6919e80af0fcc5208215018d00b661a816703c6579a014c60907620ecc3b6816b0ec21194c5085652e2900763e2802c8027004c156801d0dca1b8c39882a9001e080401482e300ae0ac40b886af266e0f22014c013003a1cd416d873105524bd401d8028803b004c002801d00b2003c2da80a3293e137a02cc013003a0ab43ef82e30626003c1008171000a182402b82a9084a0fc4a4080590f7e0e840d7821700c2020c03240598f76520202bc005001e0804250815d2962088c1f8850f0d4241441d0401d802600742038013003a0ac417182ad062600ec007820102e214fca3688e505c60ac43ec80cf298206bc1f981010146407200ec01300760ac415680050e26007400982b1055a208c002871300520aa4325800f0402128429f86af12aa254c4ac8345265e56bc0d7831507e2028c21083bd1e161eec4e483a08077003c26c4029aaa61a8411c87490fd6004c15882ad000a003c049820109421abc4ac932f2b5e06bcbe88220803b0b6c00782490401004e113860d10ce4f82002c013000a285c15e4013800a0ee4009806f0255004e50b80050026003c65f4013b03a030a002c005001303640148113022d00160078005001200040098cb70f6a4f0c6a7973919720d9c1308c148027002439985ff002d001606180090e66004c3db80050bf2365c30082c5003a0024388800125ba5ce465c84b3182900760c08607085500160028008802704ac004800123c20074162860125fa004c4dd932f0a41007600e812b0012003c08489ff170d007601d800f003a04ac00483670bfe000497a8cb90e6e1f3c9e186b3196e2f3c10c838707e61084404893c807704ac004800100264cbc28c85211375007600e812b001200ec54d8057001e2f3a02bc01d001200ec3e980671436030a01dc01d02562ec400483e3001e478460a401d803a0fcc09580090002001c01d8711021e26640618b6b0f6e570c6a792dd0f9a1f442fc8c19058a421411785b510920b2408d8064807700241f9800101b2001a00ec12b0012))) (q (q (ReplayFast.packedGroup 5 0x102c179801f07da18248ad4023802647842ff8007004a26ec9648003108a0cf406283fe8043004c8f08007108a0e3c06280050f4a02b2006c74f04fa004c0038025137a239c39988450fa6278cb3a94c12d06075c10e811f05e20b9c20383ed0b6a182435d800d1fdd00660098007004a270c43f89bd11ce000c1c08137034e1f4c20c841b2cea5304178810503ae087408f860904fa1d3c17485b506ae05aa003c0030026207c1b280070ace00640118029137e26f44dd932b12b6480400781a7064e10341f780410f7e0f7c1e0896520f21b74375827704f20de40b492f5064a073c29e8875123a231c01098712d6253fa014d2d7001e09841924023805e004c399979b1376480400c80030f4a007601b95af00890066003800300261ccc1f6831d2dce042c61a80050e2600642ff979b0f4a26fc17c895b00a24fd4486850f0c1210a200cc00302160014389831d186a60841f696e7000e004c1bc8105003217e425985b500520c943e7803f1e0a03ec350801a80331c4c399884d137e256ca4b86a1296216d401483250036281407d40078006004c39987e1002221344df895b000e20ac1f682cb063a5b9cc1084a3021630d400281670e260064a4b86a1003a13241928a0501f6374c77289ca803b1e9401e804a80330d8c01e8378802b0cf48f081a68023211401d40078026000c003805b002a000c003801300b60f7c1ae951d000a004401b4015867a06b40d38171007a00ba003c013000e0d748f0800f06d5001e0098003000e003ca8e8005002200dc0098003000e003ca8e800504b600463c287a5064d001e19e91e1001e069a001c3f3000e290418a82150026211400880030fc20ebca4d8019081247d434a8015054100661f98007148208540088003062a0ebc9f9876d073228bc22a949b297e1f843a7801911b203e4047848f0a0e0b0404484aa8033004c42280070022000c1f98315075e4fcc0838a410f8a09ec0ba85bb0c3a18dc01d82fb1b89000e18a83f3002621141d78a2f0006527c57c801d0811000e1f98a41042a119c03880b1075e28bc1cc845529361d1c0098845021e09840ef8091036e20ac59580028023001c1f9801104c20062008c3f3000e004400ccf9f297d0046003801107e6290418a82152aaa0ebca4d82c3073228bc9f9808f08aa022402480e92e25004600387c5075e05d2003c3f30f8a004c01289bf137a36fc01186a1070e00ac351951d000a00d4003839b010e134c3d281f503f60c9416c88290fbe17140ba801906320ed433c8138800f00d400988450062101ca8e800500461a8401289bd11ce0fcc007874729620214080800720fa) (ReplayFast.packedGroup 4 0x269c350801b0d0a01e40204019804e1d3c2878755080a0c7c8c192c703f601a200bd4b10d42269c287815c802b2ecc2598bea8023004c00180010f6e1ee402091e1177900363db8733008217fc00b91e10cfa4202003c00300265d244dd887b00b9000e0078013000e00944dd9201137a239c0018733108a207c0068011002a00640d8837d2b5e1f4429f838f07da0b2c0628005008e12840b3802d122647d418584550e9e2ff4951828e8033004c0018007004a26f4473800d002a00444228019035a248419e80c5011500660098007004a26ec90089bd11ce2114a3395af06ba031400287a5009500561c084cf08ea069a006c013000e00944de88e71376000c40f800d0702069c3e996752982087408f92d30fbe0c9432586090b6a16642178040801b005400c8015001a004c0038845018a00143d287df07ba00944de88e70c1216d402880ad08fe1e7a00cc013000e00944dd92012b5e26f44738003071e1f4cb3a830d043a4b4c641864b152e007200ac013000e00944dd92010006005419e84810b4a007200ac0070006004c4228022801b001c0018013108a00642ff91e10042007c0b38015001a0cf4011c0c5000a1e9402240158006004c399884523ea0054b9b8270803f004c00c80210fa617fc00380030e662114011800d2d06)) (q (ReplayFast.packedGroup 3 0xb22007c0130006000435380130006001c422800107da027400286df325e00e408785f9010a01043db915900be00cc205400b8026000c00388450002027400286df325e0a04a78804102fa1edc353808500162004196977300bd003600180010d4e004a003c00f0006000438880130e66211400383f3001a00e4a0a8d4f25ba043c3e685f90bfe0214020951d00c221248ac9161080e12cc79c4007aa3a001c009800300021c4439980050dbe0044c8b94151a9e4b744d889a9136a17e4042892712b648b443f8015010a17e43e886df00021c4400b8c83187a018c2da90790782059c0e086eb03ce106c20e839d0032) (ReplayFast.packedGroup 1 0x90026000c000800707da00e4087809d325e001436f800b001e1f8418e96e7186a00342fc8085015e16d41798041220a038419897eb2b76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41700 : (runProg 6 (evenMask 217) (s41700,get4 s41700 0) p41700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h46 h64 h78 h86 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41700 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3092 124),(R Z7234 u46 46),(R u1 Z4 1)⟩,⟨(R Z885 u22 22),Z4254,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1597,Z5414,Z1597,Z1597⟩,⟨(R u15 Z2420 15),(R Z6346 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u68 Z171 68),Z3341,Z7431,(R u68 Z171 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4419,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u4 Z1834 4),Z5560,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2621,(R Z6592 u31 31),Z2621,Z2621⟩⟩,⟨⟨(R u65 Z427 65),Z3601,(R Z7642 u64 64),(R u65 Z427 65)⟩,⟨Z1215,Z4618,Z1215,Z1215⟩,⟨(R u103 Z2023 103),Z5794,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2747 117),(R Z6825 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3806,(R Z7768 u64 64),(R u78 Z635 78)⟩,⟨Z1374,Z5234,Z1374,Z1374⟩,⟨Z2219,Z6102,Z2219,Z2219⟩,⟨(R u57 Z2917 57),(R Z7035 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 (R u53 Z3122 53) 57),Z7269,(R u65 Z25 65)⟩,⟨Z924,Z4296,Z924,Z924⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5464 u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u112 Z2488 112),Z6406,(R u112 Z2488 112),(R u112 Z2488 112)⟩⟩,⟨⟨Z228,Z3413,(R (R Z7460 u31 31) u64 64),Z228⟩,⟨(R u86 Z1116 86),Z4494,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u53 Z1879 53),(R Z5666 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2666,Z6646,Z2666,Z2666⟩⟩,⟨⟨(R u15 Z500 15),Z3651,Z7673,(R u15 Z500 15)⟩,⟨(R u121 Z1277 121),Z4646,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u103 Z2059 103),Z5830,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6873 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3854,(R Z7794 u31 31),(R u78 Z691 78)⟩,⟨(R u32 Z1399 32),Z5290,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2242,Z6170,Z2242,Z2242⟩,⟨(R u121 Z2937 121),Z7112,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3208,Z7295,(R u68 (R u65 Z63 65) 68)⟩,⟨Z968,Z4346,Z968,Z968⟩,⟨Z1729,Z5486,Z1729,Z1729⟩,⟨(R u112 Z2504 112),(R Z6478 u46 46),(R u112 Z2504 112),(R u112 Z2504 112)⟩⟩,⟨⟨Z334,Z3493,Z7501,Z334⟩,⟨Z1136,(R Z4558 u106 106),Z1136,Z1136⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨Z2699,(R Z6694 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z555 4),Z3719,(R Z7699 u31 31),(R u4 Z555 4)⟩,⟨Z1312,Z4703,Z1312,Z1312⟩,⟨(R u57 Z2097 57),Z5958,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6917,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u15 Z709 15),Z3885,Z7835,(R u15 Z709 15)⟩,⟨(R Z1469 u31 31),Z5332,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2308,Z6234,Z2308,Z2308⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7148 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3292,(R (R Z7366 u31 31) u46 46),(R u4 Z155 4)⟩,⟨(R u68 Z1006 68),(R Z4381 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,Z5527,Z1789,Z1789⟩,⟨Z2579,(R Z6534 u31 31),Z2579,Z2579⟩⟩,⟨⟨(R u68 Z372 68),Z3569,(R Z7579 u31 31),(R u68 Z372 68)⟩,⟨Z1173,(R Z4585 u106 106),Z1173,Z1173⟩,⟨Z1973,(R Z5764 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2727 53),Z6749,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3776,(R Z7744 u46 46),(R u68 Z590 68)⟩,⟨Z1339,Z4731,Z1339,Z1339⟩,⟨Z2160,(R Z6028 u64 64),Z2160,Z2160⟩,⟨(R Z2885 u64 64),(R Z6981 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z811,Z4206,Z811,Z811⟩,⟨(R u32 Z1504 32),(R Z5381 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2346,(R Z6292 u64 64),Z2346,Z2346⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7186,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3096 124),Z7245,(R u1 Z11 1)⟩,⟨(R Z890 u22 22),Z4266,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5423,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6358,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩⟩,⟨⟨Z175,Z3355,Z7441,Z175⟩,⟨(R u117 Z1065 117),(R Z4475 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),Z5565,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,Z6602,Z2639,Z2639⟩⟩,⟨⟨Z436,Z3616,Z7650,Z436⟩,⟨(R Z1233 u96 96),Z4628,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u103 Z2027 103),Z5805,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2751 117),Z6840,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3827,(R Z7773 u31 31),(R u78 Z679 78)⟩,⟨Z1384,Z5254,Z1384,Z1384⟩,⟨Z2225,Z6126,Z2225,Z2225⟩,⟨(R u57 Z2922 57),Z7043,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 (R u117 Z3148 117) 121),(R Z7277 u64 64),(R u65 Z29 65)⟩,⟨Z942,Z4307,Z942,Z942⟩,⟨(R u65 Z1689 65),(R Z5469 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2492 112),Z6418,(R u112 Z2492 112),(R u112 Z2492 112)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3420,(R Z7475 u46 46),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1120 86),Z4499,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u117 Z1903 117),(R Z5671 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2672,(R Z6658 u46 46),Z2672,Z2672⟩⟩,⟨⟨Z522,Z3677,(R Z7681 u64 64),Z522⟩,⟨Z1288,Z4674,Z1288,Z1288⟩,⟨(R u112 (R u103 Z2065 103) 112),Z5837,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u117 Z2787 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3873,Z7803,(R u78 Z695 78)⟩,⟨(R Z1418 u60 60),Z5305,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2264 u48 48),Z6186,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z2941 121),(R Z7124 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3233 u31 31) u64 64),(R Z7303 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),Z4354,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1738,Z5497,Z1738,Z1738⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6492 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3505,Z7514,(R u4 Z341 4)⟩,⟨(R Z1154 u31 31),(R Z4567 u106 106),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z1948 u46 46),Z5701,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2704,(R Z6708 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z563 4),Z3729,(R (R Z7704 u31 31) u64 64),(R u4 Z563 4)⟩,⟨Z1317,Z4707,Z1317,Z1317⟩,⟨(R u121 Z2123 121),Z5974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2845 117),(R Z6928 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z716 15),Z3918,(R Z7843 u46 46),(R u15 Z716 15)⟩,⟨(R Z1473 u31 31),Z5339,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2320 u46 46),Z6246,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z2979 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u112 Z3298 112),(R Z7387 u64 64),(R u68 Z159 68)⟩,⟨(R u68 Z1013 68),Z4389,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z1802 103),(R Z5542 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2585,(R Z6554 u46 46),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z379 68),Z3577,(R Z7596 u64 64),(R u68 Z379 68)⟩,⟨Z1178,Z4589,Z1178,Z1178⟩,⟨(R u103 Z2004 103),(R Z5775 u106 106),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2732 53),Z6776,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z611 15),Z3783,Z7751,(R u15 Z611 15)⟩,⟨Z1355,Z5207,Z1355,Z1355⟩,⟨Z2190,Z6046,Z2190,Z2190⟩,⟨Z2902,(R Z6997 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z825 1),Z4220,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u86 Z1531 86),Z5391,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6306,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u121 Z3039 121),Z7191,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3100 124),(R Z7253 u46 46),(R u1 Z15 1)⟩,⟨(R u86 Z897 86),(R Z4275 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u32 Z1618 32),(R Z5444 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u103 Z2441 103),Z6370,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u65 Z202 65),Z3373,(R Z7449 u46 46),(R u65 Z202 65)⟩,⟨(R u86 Z1104 86),Z4479,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u68 Z1857 68),Z5577,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,Z6618,Z2649,Z2649⟩⟩,⟨⟨(R Z461 u14 14),Z3621,(R Z7657 u31 31),(R Z461 u14 14)⟩,⟨(R u57 Z1245 57),Z4632,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2042,Z5812,Z2042,Z2042⟩,⟨(R u53 Z2755 53),(R Z6847 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3831,(R (R Z7783 u31 31) u46 46),(R u78 Z683 78)⟩,⟨Z1388,(R Z5273 u106 106),Z1388,Z1388⟩,⟨Z2234,Z6142,Z2234,Z2234⟩,⟨(R u57 Z2929 57),Z7074,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3180 u64 64),(R Z7283 u46 46),(R u65 Z33 65)⟩,⟨Z952,Z4311,Z952,Z952⟩,⟨(R u65 Z1700 65),Z5475,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2496 112),Z6442,(R u112 Z2496 112),(R u112 Z2496 112)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3433,(R Z7482 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1124 86),Z4509,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5676,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2689,(R Z6672 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R Z541 u79 79),Z3691,(R Z7686 u64 64),(R Z541 u79 79)⟩,⟨Z1294,Z4686,Z1294,Z1294⟩,⟨(R u112 Z2071 112),Z5859,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u53 Z2807 53),Z6902,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z699 78),Z3877,(R Z7813 u46 46),(R u78 Z699 78)⟩,⟨(R u124 Z1429 124),Z5315,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6206,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u121 Z2945 121),(R Z7133 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3246,Z7340,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),Z4362,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1760 u106 106),Z5502,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6506,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3538,(R (R Z7538 u31 31) u64 64),(R u4 Z351 4)⟩,⟨Z1161,(R Z4572 u106 106),Z1161,Z1161⟩,⟨Z1957,(R Z5753 u106 106),Z1957,Z1957⟩,⟨(R u124 Z2709 124),Z6725,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z574 68),Z3735,(R Z7727 u46 46),(R u68 Z574 68)⟩,⟨Z1328,Z4715,Z1328,Z1328⟩,⟨(R Z2131 u106 106),Z5998,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2859,(R Z6937 u31 31),Z2859,Z2859⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z3966,(R Z7849 u46 46),(R (R u15 Z728 15) u31 31)⟩,⟨Z1487,Z5359,Z1487,Z1487⟩,⟨Z2326,Z6262,Z2326,Z2326⟩,⟨(R u57 Z3011 57),Z7175,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u124 (R u112 Z3307 112) 124),Z7395,(R u68 Z163 68)⟩,⟨(R u53 Z1036 53),Z4400,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1815,(R Z5547 u106 106),Z1815,Z1815⟩,⟨Z2602,(R Z6566 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z392 1),Z3586,(R Z7611 u64 64),(R u1 Z392 1)⟩,⟨Z1182,Z4600,Z1182,Z1182⟩,⟨(R u103 Z2009 103),(R Z5781 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2738 117),(R Z6789 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z615 15),Z3794,(R Z7758 u64 64),(R u15 Z615 15)⟩,⟨(R Z1364 u31 31),Z5220,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨Z2906,(R Z7006 u31 31),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z843 65),Z4232,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1536 78),Z5396,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2388 112),(R Z6316 u31 31),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u124 Z3084 124),Z7197,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3104 124),(R (R Z7261 u31 31) u46 46),(R u65 Z21 65)⟩,⟨(R u86 Z908 86),Z4284,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5449,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u112 Z2484 112),Z6394,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3380,(R Z7453 u31 31),(R u65 Z214 65)⟩,⟨(R u86 Z1110 86),Z4484,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u68 Z1863 68),Z5583,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,Z6630,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z472 78),Z3641,Z7664,(R u78 Z472 78)⟩,⟨(R u121 Z1270 121),Z4642,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2054 u39 39) u48 48),Z5824,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u53 Z2761 53),(R Z6854 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3837,(R (R Z7790 u31 31) u64 64),(R u78 Z687 78)⟩,⟨Z1392,Z5281,Z1392,Z1392⟩,⟨Z2238,Z6158,Z2238,Z2238⟩,⟨(R u121 Z2933 121),(R Z7081 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3184 u46 46) u64 64),(R (R Z7289 u46 46) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z961,(R Z4329 u106 106),Z961,Z961⟩,⟨Z1717,Z5480,Z1717,Z1717⟩,⟨(R u112 Z2500 112),Z6454,(R u112 Z2500 112),(R u112 Z2500 112)⟩⟩,⟨⟨(R Z304 u39 39),Z3483,Z7486,(R Z304 u39 39)⟩,⟨(R u86 Z1128 86),(R Z4553 u106 106),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1924,Z5682,Z1924,Z1924⟩,⟨Z2693,(R Z6686 u64 64),Z2693,Z2693⟩⟩,⟨⟨Z546,Z3712,Z7694,Z546⟩,⟨Z1302,Z4693,Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z5868,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2819 53),Z6911,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z703 78),Z3881,(R Z7827 u46 46),(R u78 Z703 78)⟩,⟨(R Z1441 u96 96),Z5326,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u124 Z2278 124),Z6222,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z2953 57),(R Z7142 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3259,(R Z7358 u46 46),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),Z4367,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1764 u106 106),(R Z5522 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2560,Z6526,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z365 68),Z3550,Z7567,(R u68 Z365 68)⟩,⟨Z1165,(R Z4581 u106 106),Z1165,Z1165⟩,⟨Z1967,(R Z5759 u106 106),Z1967,Z1967⟩,⟨(R u53 Z2722 53),Z6740,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3741,(R (R Z7737 u31 31) u46 46),(R u68 Z583 68)⟩,⟨Z1335,Z4719,Z1335,Z1335⟩,⟨Z2152,(R Z6014 u46 46),Z2152,Z2152⟩,⟨(R Z2881 u64 64),(R Z6945 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4192,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1498,(R Z5374 u106 106),Z1498,Z1498⟩,⟨Z2339,(R Z6280 u46 46),Z2339,Z2339⟩,⟨(R u57 Z3015 57),Z7180,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3323,Z7418,(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),Z4414,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1827 4),Z5554,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2610,(R Z6582 u31 31),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z418 65),Z3593,Z7637,(R u65 Z418 65)⟩,⟨(R Z1205 u22 22),Z4606,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u103 Z2016 103),(R Z5788 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2742 117),(R Z6820 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3800,(R Z7763 u46 46),(R u78 Z631 78)⟩,⟨Z1369,Z5226,Z1369,Z1369⟩,⟨Z2210,(R Z6088 u46 46),Z2210,Z2210⟩,⟨Z2910,(R Z7026 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z859,Z4245,Z859,Z859⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5408,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2401,Z6326,Z2401,Z2401⟩,⟨(R u124 Z3088 124),(R Z7201 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3093 124),Z7235,(R u1 Z8 1)⟩,⟨(R Z887 u22 22),Z4257,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5417,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u112 Z2428 112),(R Z6348 u64 64),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u68 Z172 68),Z3351,(R Z7433 u64 64),(R u68 Z172 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4420,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u4 Z1836 4),Z5561,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,(R Z6594 u31 31),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),Z3613,Z7646,(R u65 Z428 65)⟩,⟨Z1218,Z4619,Z1218,Z1218⟩,⟨(R u103 Z2024 103),Z5795,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2748 117),(R Z6828 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z644,Z3808,(R Z7770 u31 31),Z644⟩,⟨Z1375,(R Z5248 u106 106),Z1375,Z1375⟩,⟨Z2222,Z6110,Z2222,Z2222⟩,⟨(R u57 Z2918 57),(R Z7036 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 (R u53 Z3123 53) 57),Z7270,(R u65 Z26 65)⟩,⟨Z935,Z4298,Z935,Z935⟩,⟨Z1659,(R Z5465 u106 106),Z1659,Z1659⟩,⟨(R u112 Z2489 112),Z6410,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3415,(R Z7464 u46 46),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1117 86),Z4496,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u53 Z1888 53),(R Z5667 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2667,(R Z6650 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u15 Z506 15),Z3671,(R Z7674 u46 46),(R u15 Z506 15)⟩,⟨(R u121 Z1279 121),Z4647,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5831,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u117 Z2784 117),(R Z6874 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3861,(R (R Z7795 u31 31) u64 64),(R u78 Z692 78)⟩,⟨(R u32 Z1400 32),Z5291,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2244,Z6174,Z2244,Z2244⟩,⟨(R u121 Z2938 121),(R Z7114 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3209,Z7297,(R u68 (R u65 Z64 65) 68)⟩,⟨Z969,Z4350,Z969,Z969⟩,⟨Z1734,Z5487,Z1734,Z1734⟩,⟨(R u112 Z2505 112),Z6482,(R u112 Z2505 112),(R u112 Z2505 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3495,(R Z7508 u46 46),(R u4 Z335 4)⟩,⟨(R Z1150 u31 31),(R Z4560 u106 106),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z1945 u46 46),Z5696,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u124 Z2700 124),(R (R Z6698 u46 46) u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z557 4),Z3725,(R (R Z7701 u31 31) u46 46),(R u4 Z557 4)⟩,⟨Z1313,Z4704,Z1313,Z1313⟩,⟨(R u57 Z2100 57),Z5962,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2836 117),(R Z6923 u31 31),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z710 15),Z3886,(R Z7837 u46 46),(R u15 Z710 15)⟩,⟨(R Z1470 u31 31),Z5334,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2316 u46 46),Z6238,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7151 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u112 Z3293 112),(R Z7367 u31 31),(R u4 Z156 4)⟩,⟨(R u68 Z1008 68),(R Z4382 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1790 u39 39),Z5528,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2581,Z6538,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z373 68),Z3570,Z7580,(R u68 Z373 68)⟩,⟨Z1175,(R Z4586 u106 106),Z1175,Z1175⟩,⟨Z1974,(R Z5766 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2728 53),Z6761,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3778,Z7746,(R u68 Z592 68)⟩,⟨Z1340,Z4732,Z1340,Z1340⟩,⟨(R Z2161 u46 46),Z6034,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2892,(R Z6988 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z814 1),(R Z4213 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1507,Z5382,Z1507,Z1507⟩,⟨Z2347,Z6294,Z2347,Z2347⟩,⟨(R u121 Z3036 121),(R Z7187 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3097 124),(R Z7248 u31 31),(R u1 Z12 1)⟩,⟨(R u86 Z891 86),Z4268,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5427,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u112 Z2433 112),Z6362,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3357,(R Z7443 u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R Z4476 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),Z5573,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2645,Z6606,Z2645,Z2645⟩⟩,⟨⟨Z440,Z3617,(R Z7651 u64 64),Z440⟩,⟨Z1235,Z4629,Z1235,Z1235⟩,⟨(R u103 Z2028 103),Z5806,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2752 117),Z6842,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3828,(R (R Z7775 u31 31) u64 64),(R u78 Z680 78)⟩,⟨Z1385,Z5256,Z1385,Z1385⟩,⟨Z2228,Z6130,Z2228,Z2228⟩,⟨(R u57 Z2926 57),Z7048,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 (R u117 Z3149 117) 121),(R Z7279 u46 46),(R u65 Z30 65)⟩,⟨Z945,Z4308,Z945,Z945⟩,⟨(R u65 Z1692 65),(R Z5471 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2493 112),Z6422,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u86 Z257 86),Z3422,(R Z7478 u64 64),(R u86 Z257 86)⟩,⟨(R u86 Z1121 86),Z4505,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u117 Z1905 117),Z5672,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2673,Z6662,Z2673,Z2673⟩⟩,⟨⟨Z529,Z3679,(R Z7682 u46 46),Z529⟩,⟨Z1289,Z4677,Z1289,Z1289⟩,⟨(R u103 Z2066 103),Z5855,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6882 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3874,Z7806,(R u78 Z696 78)⟩,⟨Z1422,Z5308,Z1422,Z1422⟩,⟨(R (R Z2265 u48 48) u60 60),Z6194,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨(R u121 Z2942 121),(R Z7127 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3234 u31 31) u64 64),Z7304,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),Z4355,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1739,Z5498,Z1739,Z1739⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6494,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3506,Z7520,(R u4 Z345 4)⟩,⟨Z1157,(R Z4568 u106 106),Z1157,Z1157⟩,⟨(R Z1949 u46 46),Z5703,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2705,(R Z6710 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z564 4),Z3730,(R Z7708 u46 46),(R u4 Z564 4)⟩,⟨Z1322,Z4708,Z1322,Z1322⟩,⟨(R u121 Z2125 121),Z5978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6929,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z718 15),(R Z3934 u106 106),(R Z7844 u46 46),(R u15 Z718 15)⟩,⟨Z1474,(R Z5353 u106 106),Z1474,Z1474⟩,⟨Z2321,Z6250,Z2321,Z2321⟩,⟨(R u121 Z2981 121),(R Z7171 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u124 Z3301 124),(R Z7391 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),Z4390,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z1803 103),(R Z5543 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2598,(R Z6556 u46 46),Z2598,Z2598⟩⟩,⟨⟨Z384,Z3579,(R Z7597 u31 31),Z384⟩,⟨Z1179,Z4590,Z1179,Z1179⟩,⟨(R u103 Z2005 103),(R Z5777 u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2735 53),Z6781,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z612 15),Z3786,(R Z7753 u64 64),(R u15 Z612 15)⟩,⟨Z1361,Z5210,Z1361,Z1361⟩,⟨Z2194,Z6050,Z2194,Z2194⟩,⟨Z2903,Z6998,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z828 1),Z4221,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u78 Z1532 78),Z5392,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2382,Z6310,Z2382,Z2382⟩,⟨(R u121 Z3040 121),Z7192,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3101 124),Z7254,(R u1 Z16 1)⟩,⟨Z899,Z4277,Z899,Z899⟩,⟨(R u32 Z1620 32),Z5445,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u112 Z2481 112),Z6378,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3375,Z7450,(R u65 Z206 65)⟩,⟨(R u86 Z1105 86),Z4480,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u68 Z1859 68),Z5579,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2658,Z6622,Z2658,Z2658⟩⟩,⟨⟨(R Z462 u14 14),Z3627,(R (R Z7659 u31 31) u64 64),(R Z462 u14 14)⟩,⟨(R u57 Z1248 57),Z4634,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2046,Z5813,Z2046,Z2046⟩,⟨(R u53 Z2756 53),(R Z6848 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3832,(R Z7784 u31 31),(R u78 Z684 78)⟩,⟨Z1389,(R Z5275 u106 106),Z1389,Z1389⟩,⟨Z2235,Z6146,Z2235,Z2235⟩,⟨(R u121 Z2930 121),Z7076,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3181 u46 46) u64 64),(R Z7286 u64 64),(R u65 Z34 65)⟩,⟨Z954,Z4312,Z954,Z954⟩,⟨(R u65 Z1703 65),Z5476,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2497 112),(R Z6446 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨(R u78 Z269 78),Z3441,(R Z7483 u46 46),(R u78 Z269 78)⟩,⟨(R u86 Z1125 86),Z4510,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5678,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2690 u60 60),(R Z6674 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z543,Z3696,(R Z7687 u64 64),Z543⟩,⟨Z1296,Z4688,Z1296,Z1296⟩,⟨(R u112 Z2073 112),Z5862,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u53 Z2808 53),Z6907,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z700 78),Z3878,(R (R Z7814 u46 46) u64 64),(R u78 Z700 78)⟩,⟨(R u124 Z1430 124),Z5319,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u112 Z2273 112),Z6210,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z2946,(R Z7136 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3247,(R Z7342 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),Z4363,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1761,Z5504,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6510,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3539,(R Z7545 u64 64),(R u4 Z352 4)⟩,⟨Z1162,(R Z4573 u106 106),Z1162,Z1162⟩,⟨Z1961,(R Z5755 u106 106),Z1961,Z1961⟩,⟨(R u124 Z2710 124),(R Z6730 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z577 68),Z3737,(R (R Z7729 u46 46) u64 64),(R u68 Z577 68)⟩,⟨Z1329,Z4716,Z1329,Z1329⟩,⟨Z2140,Z6002,Z2140,Z2140⟩,⟨Z2865,Z6940,Z2865,Z2865⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z3967,(R (R Z7850 u46 46) u64 64),(R (R u15 Z729 15) u31 31)⟩,⟨Z1495,Z5361,Z1495,Z1495⟩,⟨Z2328,Z6270,Z2328,Z2328⟩,⟨(R u57 Z3012 57),Z7176,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3317,(R Z7396 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),Z4402,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,(R Z5549 u106 106),Z1818,Z1818⟩,⟨Z2607,(R Z6568 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R u1 Z396 1),Z3587,(R Z7627 u46 46),(R u1 Z396 1)⟩,⟨(R u32 Z1191 32),Z4601,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u103 Z2010 103),(R Z5782 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2739 117),Z6790,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z618,Z3795,(R Z7759 u46 46),Z618⟩,⟨(R Z1366 u31 31),Z5221,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2206,Z6074,Z2206,Z2206⟩,⟨Z2907,(R (R Z7008 u31 31) u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z845 65),Z4233,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5404,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6318,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨(R u124 Z3085 124),(R Z7198 u46 46),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3105,(R Z7262 u31 31),(R u65 Z22 65)⟩,⟨Z914,Z4290,Z914,Z914⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5450,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u112 Z2485 112),(R Z6398 u64 64),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3382,(R Z7455 u31 31),(R u65 Z218 65)⟩,⟨(R u86 Z1113 86),Z4489,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u68 Z1864 68),Z5586,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2662,Z6634,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z478 78),Z3642,(R Z7666 u64 64),(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),Z4643,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2055 u39 39) u48 48),Z5826,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u117 Z2780 117),(R (R Z6855 u31 31) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3839,(R (R Z7791 u31 31) u46 46),(R u78 Z688 78)⟩,⟨Z1393,Z5283,Z1393,Z1393⟩,⟨Z2239,Z6162,Z2239,Z2239⟩,⟨(R u121 Z2934 121),Z7084,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3205,Z7290,(R u4 (R u1 Z38 1) 4)⟩,⟨Z964,(R Z4330 u106 106),Z964,Z964⟩,⟨Z1718,Z5482,Z1718,Z1718⟩,⟨(R u112 Z2501 112),Z6462,(R u112 Z2501 112),(R u112 Z2501 112)⟩⟩,⟨⟨(R u103 Z317 103),Z3488,(R Z7487 u64 64),(R u103 Z317 103)⟩,⟨Z1129,(R Z4554 u106 106),Z1129,Z1129⟩,⟨Z1925,Z5683,Z1925,Z1925⟩,⟨(R u124 Z2694 124),(R Z6688 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3713,Z7695,(R u4 Z548 4)⟩,⟨Z1305,Z4694,Z1305,Z1305⟩,⟨(R u57 Z2089 57),Z5871,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2821 53),(R Z6913 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z704 78),Z3882,(R (R Z7829 u46 46) u64 64),(R u78 Z704 78)⟩,⟨Z1447,Z5328,Z1447,Z1447⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6224,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R u57 Z2954 57),(R (R Z7144 u31 31) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3260,Z7359,(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z4368,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,Z5523,Z1765,Z1765⟩,⟨Z2572,(R Z6530 u64 64),Z2572,Z2572⟩⟩,⟨⟨(R u68 Z366 68),Z3563,(R Z7574 u46 46),(R u68 Z366 68)⟩,⟨Z1167,(R Z4582 u106 106),Z1167,Z1167⟩,⟨Z1968,(R Z5760 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2724 53),Z6742,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3756,(R Z7738 u31 31),(R u68 Z586 68)⟩,⟨Z1336,Z4720,Z1336,Z1336⟩,⟨(R Z2157 u46 46),Z6018,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2882,(R Z6958 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4194,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1499,(R Z5376 u106 106),Z1499,Z1499⟩,⟨Z2342,Z6282,Z2342,Z2342⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7182,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3331,(R Z7422 u64 64),(R u68 Z168 68)⟩,⟨(R Z1044 u22 22),Z4416,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u4 Z1828 4),Z5555,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2611,(R (R Z6588 u31 31) u46 46),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z421 65),Z3594,(R Z7639 u46 46),(R u65 Z421 65)⟩,⟨(R u86 Z1209 86),Z4608,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u103 Z2018 103),Z5790,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2743 117),Z6821,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3801,(R Z7764 u46 46),(R u78 Z632 78)⟩,⟨Z1370,Z5227,Z1370,Z1370⟩,⟨Z2212,Z6094,Z2212,Z2212⟩,⟨Z2911,(R Z7030 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z864,Z4246,Z864,Z864⟩,⟨Z1590,Z5410,Z1590,Z1590⟩,⟨Z2413,Z6330,Z2413,Z2413⟩,⟨(R u124 Z3089 124),(R Z7211 u46 46),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3094 124),(R Z7237 u64 64),(R u1 Z9 1)⟩,⟨Z888,Z4258,Z888,Z888⟩,⟨(R Z1601 u96 96),Z5419,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6350,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩⟩,⟨⟨(R u68 Z173 68),Z3352,Z7438,(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R Z4473 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),Z5562,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,(R (R Z6598 u31 31) u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z430 65),Z3614,(R Z7648 u46 46),(R u65 Z430 65)⟩,⟨(R u86 Z1221 86),Z4620,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u103 Z2025 103),Z5802,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2749 117),Z6831,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z645,Z3823,(R Z7771 u31 31),Z645⟩,⟨Z1377,Z5249,Z1377,Z1377⟩,⟨Z2223,Z6114,Z2223,Z2223⟩,⟨(R u57 Z2920 57),Z7038,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 (R u117 Z3136 117) 121),(R Z7274 u46 46),(R u65 Z27 65)⟩,⟨Z938,Z4305,Z938,Z938⟩,⟨(R u1 Z1663 1),(R Z5467 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2490 112),Z6412,(R u112 Z2490 112),(R u112 Z2490 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3417,(R Z7467 u64 64),(R Z250 u14 14)⟩,⟨(R u86 Z1118 86),Z4497,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u53 Z1891 53),(R Z5668 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2669,(R Z6652 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u15 Z512 15),Z3674,(R Z7677 u64 64),(R u15 Z512 15)⟩,⟨(R u121 Z1280 121),Z4648,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2062 103),Z5833,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2785 117),(R Z6877 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3866,(R (R Z7796 u31 31) u64 64),(R u78 Z693 78)⟩,⟨(R u32 Z1405 32),Z5301,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2246,Z6178,Z2246,Z2246⟩,⟨(R u121 Z2939 121),(R Z7117 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3211,(R Z7298 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,Z4351,Z970,Z970⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨(R u112 Z2506 112),Z6486,(R u112 Z2506 112),(R u112 Z2506 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3498,Z7510,(R u4 Z339 4)⟩,⟨(R Z1151 u31 31),(R Z4565 u106 106),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z1946 u46 46),Z5697,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u124 Z2701 124),(R (R Z6700 u46 46) u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z560 4),Z3726,(R Z7702 u31 31),(R u4 Z560 4)⟩,⟨Z1314,Z4705,Z1314,Z1314⟩,⟨(R u57 Z2102 57),Z5966,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2843 117),Z6924,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z712 15),Z3910,(R (R Z7839 u46 46) u64 64),(R u15 Z712 15)⟩,⟨(R Z1471 u31 31),Z5336,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2318 u46 46),Z6242,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7167 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u124 Z3295 124),(R (R Z7369 u31 31) u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),Z4385,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z1796 103),Z5530,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2582,Z6544,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z377 68),Z3574,Z7586,(R u68 Z377 68)⟩,⟨Z1176,(R Z4587 u106 106),Z1176,Z1176⟩,⟨Z1975,(R Z5767 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2729 53),(R Z6763 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z595,Z3780,(R Z7747 u64 64),Z595⟩,⟨Z1341,Z5194,Z1341,Z1341⟩,⟨(R Z2162 u46 46),Z6038,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2894,(R Z6991 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z817 1),(R Z4214 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1513 32),Z5388,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2376 112),Z6298,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u121 Z3037 121),Z7189,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u124 Z3098 124),Z7250,(R u1 Z13 1)⟩,⟨Z892,(R Z4273 u106 106),Z892,Z892⟩,⟨(R Z1605 u79 79),Z5429,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u112 (R u103 Z2435 103) 112),(R Z6366 u31 31),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3359,(R Z7444 u31 31),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),Z4477,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),Z5575,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,Z6610,Z2646,Z2646⟩⟩,⟨⟨Z450,Z3619,(R Z7652 u31 31),Z450⟩,⟨(R u57 Z1239 57),Z4630,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2029 103),Z5807,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2753,(R Z6844 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z681 78),Z3829,(R (R Z7778 u31 31) u46 46),(R u78 Z681 78)⟩,⟨Z1386,Z5257,Z1386,Z1386⟩,⟨Z2230,(R Z6134 u31 31),Z2230,Z2230⟩,⟨(R u57 Z2927 57),(R Z7049 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3158,Z7280,(R u65 Z31 65)⟩,⟨Z948,Z4309,Z948,Z948⟩,⟨(R u65 Z1694 65),(R Z5472 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2494 112),Z6426,(R u112 Z2494 112),(R u112 Z2494 112)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3424,(R Z7479 u46 46),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1122 86),Z4506,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u117 Z1907 117),Z5674,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2678,Z6666,Z2678,Z2678⟩⟩,⟨⟨Z535,Z3689,(R Z7683 u46 46),Z535⟩,⟨Z1291,Z4678,Z1291,Z1291⟩,⟨(R u112 Z2067 112),Z5856,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6900 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3875,Z7810,(R u78 Z697 78)⟩,⟨Z1423,Z5309,Z1423,Z1423⟩,⟨(R Z2266 u60 60),(R Z6198 u31 31),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z2943 121),(R Z7128 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3235 u31 31) u64 64),Z7305,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),Z4356,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1741,Z5499,Z1741,Z1741⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6498 u31 31),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z3524,(R Z7530 u64 64),(R u4 Z346 4)⟩,⟨Z1158,(R Z4569 u106 106),Z1158,Z1158⟩,⟨(R Z1950 u46 46),Z5704,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u124 Z2706 124),(R Z6712 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z566 4),Z3732,(R Z7719 u46 46),(R u4 Z566 4)⟩,⟨Z1325,Z4713,Z1325,Z1325⟩,⟨(R u121 Z2126 121),Z5982,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2847 117),(R Z6931 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z720 15),Z3942,(R (R Z7845 u46 46) u64 64),(R u15 Z720 15)⟩,⟨Z1476,Z5354,Z1476,Z1476⟩,⟨Z2322,(R Z6258 u31 31),Z2322,Z2322⟩,⟨Z2999,(R Z7172 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u124 (R u112 Z3302 112) 124),(R Z7392 u46 46),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),Z4397,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1805,(R Z5545 u106 106),Z1805,Z1805⟩,⟨Z2599,Z6562,Z2599,Z2599⟩⟩,⟨⟨Z387,Z3581,(R (R Z7604 u31 31) u64 64),Z387⟩,⟨Z1180,Z4592,Z1180,Z1180⟩,⟨(R u103 Z2007 103),(R Z5778 u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2736 53),Z6787,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z613 15),Z3787,(R Z7755 u46 46),(R u15 Z613 15)⟩,⟨(R Z1362 u31 31),Z5214,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2195,Z6054,Z2195,Z2195⟩,⟨Z2904,(R Z7000 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z833,Z4222,Z833,Z833⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5393,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u78 Z2383 78),Z6312,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z3041 121),(R Z7193 u31 31),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3102 124),(R Z7256 u64 64),(R u1 Z18 1)⟩,⟨(R u86 Z901 86),Z4281,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u32 Z1623 32),Z5446,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2482 112),Z6382,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3376,Z7451,(R u65 Z212 65)⟩,⟨(R u86 Z1107 86),Z4481,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u68 Z1860 68),Z5580,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2659,(R Z6626 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z464,Z3635,Z7662,Z464⟩,⟨(R u121 Z1265 121),Z4636,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2051 u39 39) u48 48),Z5816,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u53 Z2758 53),(R Z6850 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3833,(R (R Z7786 u31 31) u64 64),(R u78 Z685 78)⟩,⟨Z1390,(R Z5276 u106 106),Z1390,Z1390⟩,⟨Z2236,Z6150,Z2236,Z2236⟩,⟨(R u121 Z2931 121),Z7077,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3182 u46 46) u64 64),(R Z7287 u46 46),Z35⟩,⟨Z956,Z4314,Z956,Z956⟩,⟨Z1706,Z5477,Z1706,Z1706⟩,⟨(R u112 Z2498 112),(R Z6448 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3465,(R Z7484 u46 46),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1126 86),Z4511,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u117 Z1914 117),Z5679,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2691 u60 60),Z6678,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z544 u79 79),Z3707,Z7691,(R Z544 u79 79)⟩,⟨Z1299,Z4690,Z1299,Z1299⟩,⟨(R u112 Z2076 112),Z5864,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u53 Z2810 53),(R Z6908 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z701 78),Z3879,(R Z7816 u64 64),(R u78 Z701 78)⟩,⟨(R u124 Z1435 124),Z5323,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6214,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u57 Z2951 57),(R Z7137 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3256,(R Z7349 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),Z4365,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u106 106),Z5505,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6514,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3540,(R Z7561 u46 46),(R u4 Z353 4)⟩,⟨Z1163,(R Z4574 u106 106),Z1163,Z1163⟩,⟨Z1962,(R Z5756 u106 106),Z1962,Z1962⟩,⟨Z2715,Z6733,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z580 68),Z3738,(R Z7731 u64 64),(R u68 Z580 68)⟩,⟨Z1330,Z4717,Z1330,Z1330⟩,⟨Z2145,Z6006,Z2145,Z2145⟩,⟨Z2878,(R Z6942 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z3971,(R (R Z7851 u46 46) u64 64),(R (R u15 Z731 15) u31 31)⟩,⟨Z1496,Z5362,Z1496,Z1496⟩,⟨Z2334,Z6274,Z2334,Z2334⟩,⟨(R u57 Z3013 57),Z7178,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3319,(R Z7397 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1039 53),Z4404,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1822 4),(R Z5550 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2608,(R Z6570 u31 31),Z2608,Z2608⟩⟩,⟨⟨(R u1 Z398 1),Z3589,(R (R Z7629 u46 46) u64 64),(R u1 Z398 1)⟩,⟨(R u32 Z1200 32),Z4602,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u103 Z2012 103),(R Z5784 u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2740 117),Z6794,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z619,Z3797,Z7760,Z619⟩,⟨(R Z1367 u31 31),Z5223,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2207,Z6078,Z2207,Z2207⟩,⟨Z2908,(R Z7015 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z849 65),Z4234,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u86 Z1544 86),Z5406,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6319,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨(R u124 Z3086 124),Z7199,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 (R u53 Z3110 53) 57),(R (R Z7264 u31 31) u64 64),(R u65 Z23 65)⟩,⟨Z917,Z4291,Z917,Z917⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5452,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u112 Z2486 112),(R Z6400 u64 64),(R u112 Z2486 112),(R u112 Z2486 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3384,(R (R Z7457 u31 31) u46 46),(R u65 Z219 65)⟩,⟨(R u86 Z1114 86),Z4490,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1865,(R Z5663 u106 106),Z1865,Z1865⟩,⟨Z2663,(R Z6638 u46 46),Z2663,Z2663⟩⟩,⟨⟨(R Z490 u106 106),Z3644,(R Z7669 u46 46),(R Z490 u106 106)⟩,⟨(R u121 Z1274 121),Z4644,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2056 u48 48),Z5827,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2781 117),(R Z6859 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3840,(R (R Z7792 u31 31) u46 46),(R u78 Z689 78)⟩,⟨Z1394,Z5284,Z1394,Z1394⟩,⟨Z2240,(R Z6166 u64 64),Z2240,Z2240⟩,⟨(R u121 Z2935 121),(R Z7094 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3206,(R Z7291 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,Z4334,Z966,Z966⟩,⟨Z1720,Z5483,Z1720,Z1720⟩,⟨(R u112 Z2502 112),Z6470,(R u112 Z2502 112),(R u112 Z2502 112)⟩⟩,⟨⟨(R u103 Z323 103),Z3489,(R Z7488 u64 64),(R u103 Z323 103)⟩,⟨Z1130,(R Z4556 u106 106),Z1130,Z1130⟩,⟨Z1928,Z5685,Z1928,Z1928⟩,⟨(R u124 Z2697 124),(R Z6690 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z551 4),Z3715,(R Z7696 u64 64),(R u4 Z551 4)⟩,⟨Z1310,Z4701,Z1310,Z1310⟩,⟨(R u57 Z2091 57),Z5923,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2833 117),Z6914,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z706 15),Z3883,(R Z7831 u64 64),(R u15 Z706 15)⟩,⟨Z1452,(R Z5330 u106 106),Z1452,Z1452⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6226,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R u57 Z2955 57),Z7146,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3263,(R Z7361 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),Z4373,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1787 u39 39),Z5524,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2573,(R Z6532 u64 64),Z2573,Z2573⟩⟩,⟨⟨(R u68 Z367 68),Z3564,Z7576,(R u68 Z367 68)⟩,⟨Z1169,(R Z4583 u106 106),Z1169,Z1169⟩,⟨Z1971,(R Z5762 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2725 53),(R Z6744 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3763,(R Z7739 u31 31),(R u68 Z587 68)⟩,⟨Z1337,Z4729,Z1337,Z1337⟩,⟨(R Z2158 u46 46),Z6022,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2883 u64 64),(R Z6970 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4196,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1500,(R Z5378 u106 106),Z1500,Z1500⟩,⟨Z2344,Z6286,Z2344,Z2344⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7184 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3337,Z7428,(R u68 Z169 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4417,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u4 Z1831 4),Z5557,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2613,(R Z6589 u31 31),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),Z3595,Z7640,(R u65 Z422 65)⟩,⟨(R u86 Z1211 86),Z4613,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u103 Z2021 103),Z5791,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2744 117),Z6823,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3803,(R (R Z7765 u46 46) u64 64),(R u78 Z633 78)⟩,⟨Z1372,Z5230,Z1372,Z1372⟩,⟨Z2215,(R Z6098 u64 64),Z2215,Z2215⟩,⟨(R u57 Z2914 57),(R Z7031 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z873,Z4250,Z873,Z873⟩,⟨Z1592,Z5411,Z1592,Z1592⟩,⟨(R u15 Z2414 15),(R Z6334 u46 46),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u124 Z3090 124),Z7220,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3095 124),(R Z7244 u46 46),(R u1 Z10 1)⟩,⟨(R Z889 u22 22),Z4260,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5421 u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u112 Z2430 112),Z6354,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u68 Z174 68),Z3353,(R Z7440 u46 46),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),(R Z4474 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),Z5564,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2635,(R (R Z6600 u31 31) u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z431 65),Z3615,Z7649,(R u65 Z431 65)⟩,⟨(R u86 Z1224 86),Z4626,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u103 Z2026 103),Z5803,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2750 117),(R Z6835 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z651 u79 79),Z3826,(R (R Z7772 u31 31) u46 46),(R Z651 u79 79)⟩,⟨Z1381,Z5250,Z1381,Z1381⟩,⟨Z2224,Z6118,Z2224,Z2224⟩,⟨(R u57 Z2921 57),Z7042,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 (R u117 Z3142 117) 121),Z7275,(R u65 Z28 65)⟩,⟨Z940,Z4306,Z940,Z940⟩,⟨Z1680,(R Z5468 u106 106),Z1680,Z1680⟩,⟨(R u112 Z2491 112),(R Z6414 u31 31),(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3418,Z7469,(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1119 86),Z4498,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5670 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2670,Z6654,Z2670,Z2670⟩⟩,⟨⟨Z517,Z3675,(R Z7678 u46 46),Z517⟩,⟨Z1282,Z4673,Z1282,Z1282⟩,⟨(R u112 (R u103 Z2064 103) 112),Z5834,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6878 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3868,Z7801,(R u78 Z694 78)⟩,⟨(R u32 Z1406 32),Z5302,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2263 u48 48) u60 60),Z6182,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u121 Z2940 121),Z7120,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3232 u64 64),Z7301,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),Z4353,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1736,Z5495,Z1736,Z1736⟩,⟨Z2507,(R Z6490 u64 64),Z2507,Z2507⟩⟩,⟨⟨(R u4 Z340 4),Z3500,(R Z7511 u64 64),(R u4 Z340 4)⟩,⟨(R Z1153 u31 31),(R Z4566 u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1947,Z5700,Z1947,Z1947⟩,⟨(R u124 Z2703 124),(R Z6706 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z561 4),Z3727,(R Z7703 u31 31),(R u4 Z561 4)⟩,⟨Z1316,Z4706,Z1316,Z1316⟩,⟨(R u121 Z2121 121),Z5970,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6926,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u15 Z714 15),Z3914,(R Z7841 u64 64),(R u15 Z714 15)⟩,⟨Z1472,Z5338,Z1472,Z1472⟩,⟨(R Z2319 u46 46),Z6244,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z2977 121),(R Z7168 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u124 (R u112 Z3296 112) 124),Z7385,(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z4386,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z1797 103),Z5531,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2584,Z6550,Z2584,Z2584⟩⟩,⟨⟨(R u68 Z378 68),Z3575,(R Z7587 u64 64),(R u68 Z378 68)⟩,⟨Z1177,(R Z4588 u106 106),Z1177,Z1177⟩,⟨Z1976,(R Z5774 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2731 53),Z6764,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z599,Z3782,Z7749,Z599⟩,⟨Z1349,Z5206,Z1349,Z1349⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨Z2895,(R Z6992 u31 31),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z823 1),Z4218,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5389,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u112 Z2377 112),Z6302,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u121 Z3038 121),Z7190,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3099 124),Z7252,(R u1 Z14 1)⟩,⟨(R u86 Z895 86),(R Z4274 u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u32 Z1617 32),Z5430,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u103 Z2438 103),(R Z6368 u31 31),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u1 Z181 1),Z3372,Z7447,(R u1 Z181 1)⟩,⟨(R u86 Z1103 86),Z4478,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u68 Z1854 68),Z5576,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,(R Z6614 u46 46),Z2648,Z2648⟩⟩,⟨⟨Z456,Z3620,(R (R Z7656 u31 31) u46 46),Z456⟩,⟨(R u57 Z1242 57),Z4631,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,Z5809,Z2030,Z2030⟩,⟨(R u53 Z2754 53),Z6846,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3830,(R (R Z7781 u31 31) u64 64),(R u78 Z682 78)⟩,⟨Z1387,(R Z5269 u106 106),Z1387,Z1387⟩,⟨Z2233,Z6138,Z2233,Z2233⟩,⟨(R u57 Z2928 57),Z7071,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3179 u46 46) u64 64),(R Z7282 u64 64),(R u65 Z32 65)⟩,⟨Z950,Z4310,Z950,Z950⟩,⟨(R u65 Z1698 65),Z5473,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2495 112),Z6430,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3427,Z7481,(R u78 Z263 78)⟩,⟨(R u86 Z1123 86),Z4508,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5675,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2679,(R Z6670 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R Z540 u79 79),Z3690,(R (R Z7684 u46 46) u64 64),(R Z540 u79 79)⟩,⟨Z1293,Z4685,Z1293,Z1293⟩,⟨(R u112 Z2070 112),Z5858,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2806,Z6901,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z698 78),Z3876,(R Z7812 u46 46),(R u78 Z698 78)⟩,⟨(R u124 Z1424 124),Z5312,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6202,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u121 Z2944 121),Z7132,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3237 u31 31),(R Z7306 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),Z4361,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1744,Z5501,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6502,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3536,(R (R Z7535 u31 31) u46 46),(R u4 Z347 4)⟩,⟨Z1160,(R Z4570 u106 106),Z1160,Z1160⟩,⟨Z1955,Z5707,Z1955,Z1955⟩,⟨(R u124 Z2707 124),Z6716,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z569,Z3733,(R Z7723 u46 46),Z569⟩,⟨Z1326,Z4714,Z1326,Z1326⟩,⟨(R u121 Z2128 121),Z5986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6936,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u15 Z723 15),Z3954,(R Z7847 u64 64),(R u15 Z723 15)⟩,⟨Z1485,Z5355,Z1485,Z1485⟩,⟨Z2325,(R Z6260 u31 31),Z2325,Z2325⟩,⟨(R u57 Z3010 57),Z7173,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u112 Z3304 112),(R (R Z7394 u46 46) u64 64),(R u68 Z162 68)⟩,⟨Z1023,Z4398,Z1023,Z1023⟩,⟨(R u103 Z1808 103),(R Z5546 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2601,Z6564,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z389 1),Z3585,(R Z7608 u46 46),(R u1 Z389 1)⟩,⟨Z1181,Z4598,Z1181,Z1181⟩,⟨(R u103 Z2008 103),(R Z5779 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2737 117),Z6788,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z614 15),Z3789,Z7757,(R u15 Z614 15)⟩,⟨(R Z1363 u31 31),Z5218,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2196,(R Z6066 u31 31),Z2196,Z2196⟩,⟨Z2905,(R (R Z7005 u31 31) u46 46),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z840 65),Z4230,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u86 Z1535 86),Z5395,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u78 Z2384 78),(R Z6314 u31 31),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3083 124),Z7196,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3103 124),(R Z7259 u31 31),(R u65 Z20 65)⟩,⟨(R u86 Z903 86),Z4282,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5448,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u112 Z2483 112),(R Z6386 u46 46),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3378,(R Z7452 u64 64),(R u65 Z213 65)⟩,⟨(R u86 Z1108 86),Z4482,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u68 Z1862 68),Z5582,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,(R Z6628 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R Z466 u14 14),Z3637,(R Z7663 u46 46),(R Z466 u14 14)⟩,⟨(R u121 Z1268 121),Z4641,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2052 u39 39) u48 48),Z5823,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u53 Z2759 53),(R (R Z6852 u31 31) u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3835,(R (R Z7787 u31 31) u46 46),(R u78 Z686 78)⟩,⟨Z1391,Z5277,Z1391,Z1391⟩,⟨Z2237,(R Z6154 u46 46),Z2237,Z2237⟩,⟨(R u121 Z2932 121),(R Z7078 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3183 u46 46),(R Z7288 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,Z4322,Z958,Z958⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u112 Z2499 112),Z6450,(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨Z281,Z3467,(R (R Z7485 u46 46) u64 64),Z281⟩,⟨(R u86 Z1127 86),Z4512,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u117 Z1917 117),Z5681,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2692 u60 60),Z6682,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z545 u79 79),Z3710,(R Z7693 u46 46),(R Z545 u79 79)⟩,⟨Z1300,Z4692,Z1300,Z1300⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨(R u53 Z2817 53),Z6909,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z702 78),Z3880,(R Z7823 u46 46),(R u78 Z702 78)⟩,⟨(R u124 Z1436 124),Z5325,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2276 124),(R Z6218 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z2952 57),(R (R Z7141 u31 31) u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3258,(R Z7353 u31 31),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),Z4366,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1763 u106 106),Z5508,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6518 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3546,(R (R Z7563 u46 46) u64 64),(R u68 Z361 68)⟩,⟨Z1164,(R Z4576 u106 106),Z1164,Z1164⟩,⟨Z1963,(R Z5757 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2721 53),Z6736,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3739,(R Z7736 u31 31),(R u68 Z581 68)⟩,⟨Z1331,Z4718,Z1331,Z1331⟩,⟨Z2151,Z6010,Z2151,Z2151⟩,⟨(R Z2880 u64 64),Z6943,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z758,Z4190,(R Z7852 u64 64),Z758⟩,⟨Z1497,(R Z5373 u106 106),Z1497,Z1497⟩,⟨Z2336,(R Z6278 u46 46),Z2336,Z2336⟩,⟨(R u57 Z3014 57),(R Z7179 u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3321,(R Z7410 u64 64),(R u68 Z166 68)⟩,⟨(R u53 Z1041 53),Z4406,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1825 4),Z5551,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2609,(R Z6578 u31 31),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z415 65),Z3591,(R Z7634 u31 31),(R u65 Z415 65)⟩,⟨(R u32 Z1202 32),Z4604,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u103 Z2013 103),(R Z5785 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2741 117),(R Z6805 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z624 u14 14),Z3799,(R Z7762 u64 64),(R Z624 u14 14)⟩,⟨Z1368,(R Z5225 u106 106),Z1368,Z1368⟩,⟨Z2208,(R Z6086 u46 46),Z2208,Z2208⟩,⟨Z2909,(R Z7021 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z851 65),Z4238,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1545 78),Z5407,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2394 78),Z6322,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u124 Z3087 124),Z7200,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 (R u53 Z3116 53) 57),(R Z7268 u46 46),(R u65 Z24 65)⟩,⟨Z918,Z4293,Z918,Z918⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5453,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u112 Z2487 112),Z6402,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z225,Z3412,(R Z7458 u31 31),Z225⟩,⟨(R u86 Z1115 86),Z4493,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1871,(R Z5664 u106 106),Z1871,Z1871⟩,⟨Z2665,Z6642,Z2665,Z2665⟩⟩,⟨⟨Z493,Z3645,(R Z7672 u64 64),Z493⟩,⟨(R u121 Z1276 121),Z4645,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z5828,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u117 Z2782 117),(R Z6868 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3841,(R (R (R Z7793 u31 31) u46 46) u64 64),(R u78 Z690 78)⟩,⟨(R u32 Z1395 32),Z5287,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2241,(R Z6168 u64 64),Z2241,Z2241⟩,⟨(R u121 Z2936 121),Z7110,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3207,(R Z7292 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,Z4337,Z967,Z967⟩,⟨Z1723,Z5484,Z1723,Z1723⟩,⟨(R u112 Z2503 112),Z6474,(R u112 Z2503 112),(R u112 Z2503 112)⟩⟩,⟨⟨(R Z328 u79 79),Z3491,(R Z7492 u31 31),(R Z328 u79 79)⟩,⟨Z1135,(R Z4557 u106 106),Z1135,Z1135⟩,⟨Z1931,Z5686,Z1931,Z1931⟩,⟨Z2698,(R Z6692 u46 46),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z554 4),Z3718,(R Z7697 u31 31),(R u4 Z554 4)⟩,⟨Z1311,Z4702,Z1311,Z1311⟩,⟨(R u57 Z2095 57),Z5954,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2834 117),(R Z6916 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z707 15),Z3884,(R Z7833 u46 46),(R u15 Z707 15)⟩,⟨Z1464,Z5331,Z1464,Z1464⟩,⟨Z2295,(R Z6232 u64 64),Z2295,Z2295⟩,⟨(R u57 Z2956 57),Z7147,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u124 Z3291 124),(R Z7362 u31 31),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),Z4374,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1788 u39 39),Z5526,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2576,(R Z6533 u31 31),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z371 68),Z3566,(R Z7577 u64 64),(R u68 Z371 68)⟩,⟨Z1172,(R Z4584 u106 106),Z1172,Z1172⟩,⟨Z1972,(R Z5763 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2726 53),Z6748,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3775,(R (R Z7740 u31 31) u64 64),(R u68 Z589 68)⟩,⟨Z1338,Z4730,Z1338,Z1338⟩,⟨(R Z2159 u46 46),(R Z6026 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2884 u64 64),(R Z6978 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4198,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 Z1501 32),(R Z5380 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2345,(R Z6290 u64 64),Z2345,Z2345⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7185,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3339,(R Z7430 u46 46),(R u68 Z170 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4418,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u4 Z1833 4),Z5558,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2618,(R Z6590 u31 31),Z2618,Z2618⟩⟩,⟨⟨(R u65 Z424 65),Z3596,Z7641,(R u65 Z424 65)⟩,⟨(R u86 Z1212 86),Z4614,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u103 Z2022 103),Z5792,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2745 117),Z6824,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3805,(R Z7767 u64 64),(R u78 Z634 78)⟩,⟨Z1373,Z5233,Z1373,Z1373⟩,⟨Z2217,(R Z6100 u64 64),Z2217,Z2217⟩,⟨(R u57 Z2916 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z879,Z4252,Z879,Z879⟩,⟨Z1594,Z5413,Z1594,Z1594⟩,⟨(R u15 Z2417 15),Z6342,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u124 Z3091 124),Z7224,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41700 ok41700)
