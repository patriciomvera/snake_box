import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s32063 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666437472263) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 9371927873127721943092) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866543) (lf 882782497342128140) (lf 140200551866543) (lf 140200551866543)) (node (lf 1958119) (lf 6493974574551758274586) (lf 1958119) (lf 1958119))) (node (node (lf 11476770955) (lf 12482723845) (lf 11476770955) (lf 11476770955)) (node (lf 12550758539) (lf 16912449648) (lf 12550758539) (lf 12550758539)) (node (lf 14698586323) (lf 828740400520003598) (lf 14698586323) (lf 14698586323)) (node (lf 1024123) (lf 8560289137286418513952) (lf 1024123) (lf 1024123))) (node (node (lf 7896026202252887867526) (lf 125353386082400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97318457409704) (lf 124807857881108) (lf 97318457409704) (lf 97318457409704)) (node (lf 1794139) (lf 1153030365788028942) (lf 1794139) (lf 1794139)) (node (lf 3326229) (lf 8560289150480558047288) (lf 3326229) (lf 3326229))) (node (node (lf 52228882915351) (lf 119858310889516) (lf 52228882915351) (lf 52228882915351)) (node (lf 1405154423445192728) (lf 1022424878693253158) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8707908163813707907236) (lf 1044942872669356052) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260743))) (node (node (node (lf 1335431) (lf 11543830572) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 8486529194683838267446) (lf 100616656707747) (lf 100616656707747)) (node (lf 14161600707) (lf 6493974566855176880140) (lf 14161600707) (lf 14161600707)) (node (lf 2056439) (lf 8560117997202043240474) (lf 2056439) (lf 2056439))) (node (node (lf 9961376916589078724614) (lf 786437) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915728511141) (lf 1026940568519573594) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704818709) (lf 8559964868217642598414) (lf 5704818709) (lf 5704818709)) (node (lf 69826975096895) (lf 8191201135623248773156) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14563877015) (lf 6862999530218191224862) (lf 14563877015) (lf 14563877015)) (node (lf 12550824099) (lf 1022425977131155478) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 792718200033984532) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8560181070686570725444) (lf 3195173) (lf 3195173))) (node (node (lf 105014166282383) (lf 1135001672419639340) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178115550791936065562) (lf 1022424879901212728) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1908841) (lf 1153006177068728342) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 1613957) (lf 1035923580867362862) (lf 1613957) (lf 1613957)) (node (lf 3288670247) (lf 119860995244116) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 7010555458514021908492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852433461) (lf 6494001599448057430048) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 16912523388) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 1022421578413490188) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 7969714093854136991758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9408965512754617893054) (lf 1153040263003439142) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14698143899) (lf 138549069316126) (lf 14698143899) (lf 14698143899)) (node (lf 101167217918116) (lf 140752723329050) (lf 101167217918116) (lf 101167217918116)) (node (lf 17114587355) (lf 828752495148040212) (lf 17114587355) (lf 17114587355)) (lf 3440943)) (node (node (lf 8191210140627843104910) (lf 138550143057966) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548349) (lf 1022439173955239998) (lf 1548349) (lf 1548349)) (node (lf 614443) (lf 7231871356900223533078) (lf 614443) (lf 614443)) (lf 3457387))) (node (node (node (lf 598057) (lf 1144013270325116980) (lf 598057) (lf 598057)) (node (lf 12416589993) (lf 126458467762266) (lf 12416589993) (lf 12416589993)) (node (lf 1941645) (lf 1153025967607234572) (lf 1941645) (lf 1941645)) (node (lf 16577650871) (lf 1153022670414479392) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 981902375437156438) (lf 1237015) (lf 1237015)) (node (lf 105015105904783) (lf 1022425976594284558) (lf 105015105904783) (lf 105015105904783)) (node (lf 9076798002144061571222) (lf 7305703364793423233038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 1153029268558086192) (lf 3178765) (lf 3178765))) (node (node (lf 12617777306) (lf 9371981904228622581790) (lf 12617777306) (lf 12617777306)) (node (lf 105015642841255) (lf 1022408385884373028) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876195) (lf 999895880608120852) (lf 1876195) (lf 1876195)) (lf 3359035)) (node (node (lf 12013838499) (lf 116560312827956) (lf 12013838499) (lf 12013838499)) (node (lf 1135011022429913260) (lf 1044959923018727518) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 7315693613) (lf 1153024868766679062) (lf 7315693613) (lf 7315693613)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 10603446279) (lf 155659) (lf 155659)) (node (lf 6641602578041397330052) (lf 102266795671606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551833759) (lf 5903633720499123699724) (lf 140200551833759) (lf 140200551833759)) (node (lf 1958063) (lf 1153009475872096282) (lf 1958063) (lf 1958063))) (node (node (lf 765696608578928779) (lf 1026922978548154426) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 26941055082509) (lf 8412679184486756958292) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 140747017977870) (lf 14430134467) (lf 14430134467)) (node (lf 2072827) (lf 6789194542823244169252) (lf 2072827) (lf 2072827))) (node (node (lf 1677910037) (lf 138547525812320) (lf 1677910037) (lf 1677910037)) (node (lf 1466419) (lf 138004279394324) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1153049057485979662) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 7969876248729490063420) (lf 3277079) (lf 3277079))) (node (node (lf 34636696838159) (lf 11543642156) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416639157) (lf 1044959919260631078) (lf 12416639157) (lf 12416639157)) (node (lf 57731273252903) (lf 140750776483860) (lf 57731273252903) (lf 57731273252903)) (lf 3375445))) (node (node (node (lf 1597579) (lf 94566926385196) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 12483035194) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953868501719538221060) (lf 7305631306099873546252) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056419) (lf 1153025968546758682) (lf 2056419) (lf 2056419))) (node (node (lf 96217938911371) (lf 15301640197) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812916909) (lf 124805576613924) (lf 130304812916909) (lf 130304812916909)) (node (lf 118761551708356) (lf 6789095451536813932558) (lf 118761551708356) (lf 118761551708356)) (node (lf 14093884496544902398014) (lf 1153043561404153892) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 9371756724247253647390) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 140752723296278) (lf 33538930286629) (lf 33538930286629)) (node (lf 69825498701911) (lf 1044919782924828692) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 1153040265150922822) (lf 3162407) (lf 3162407))) (node (node (lf 105014032031895) (lf 7822239238048180518958) (lf 105014032031895) (lf 105014032031895)) (node (lf 105016045559963) (lf 1044959920468590648) (lf 105016045559963) (lf 105016045559963)) (node (lf 62129454227529) (lf 7010483406417541988374) (lf 62129454227529) (lf 62129454227529)) (lf 3514795))) (node (node (node (lf 319495) (lf 12080685108) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 14227996756) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 8560081960708442816524) (lf 127008023044291) (lf 127008023044291)) (node (lf 7986798679) (lf 6789194540624220913696) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 17046683655) (lf 10403111059) (lf 10403111059)) (node (lf 34637770711055) (lf 1044959917515800588) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441748119) (lf 6493992582353198022670) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 7969822198936891752496) (lf 3195139) (lf 3195139))) (node (node (lf 14698111115) (lf 8043744273325080887326) (lf 14698111115) (lf 14698111115)) (node (lf 34638441930791) (lf 1022413883174158368) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967038111) (lf 999889283538255892) (lf 14967038111) (lf 14967038111)) (lf 3260721)) (node (node (lf 53328528793625) (lf 981880382721572910) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810925) (lf 1022425980218163268) (lf 68723570810925) (lf 68723570810925)) (node (lf 2056429) (lf 7010555464011580047382) (lf 2056429) (lf 2056429)) (lf 3441009))) (node (node (node (lf 1253509) (lf 12214902838) (lf 1253509) (lf 1253509)) (node (lf 1400875) (lf 15301640288) (lf 1400875) (lf 1400875)) (node (lf 1958087) (lf 8191246158425383026700) (lf 1958087) (lf 1958087)) (node (lf 16577798361) (lf 7231979448788838760480) (lf 16577798361) (lf 16577798361))) (node (node (lf 84023517438318590189256710) (lf 1035945570965700694) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 140752723230734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 1153018271159943182) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 1153040263674527792) (lf 3293453) (lf 3293453))) (node (node (lf 18144022454295) (lf 95669054717996) (lf 18144022454295) (lf 18144022454295)) (node (lf 135802505322647) (lf 1022421580024102948) (lf 135802505322647) (lf 135802505322647)) (node (lf 1876069) (lf 882806686598234132) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 8338730055520019054755) (lf 125356405981236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705591) (lf 5534662810227242549260) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676909) (lf 7969876227838769135638) (lf 15906676909) (lf 15906676909)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 1134993976442454046) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 119858981978166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1144019321196298398) (lf 7231799293808627335180) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 974965) (lf 6494001596149522546714) (lf 974965) (lf 974965))) (node (node (lf 1206988890263601156) (lf 14228185172) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 90673421238059478307651596) (lf 1035944469373648980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8043744303020015894674) (lf 6493929531958414721038) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072701) (lf 8191147092427720228900) (lf 2072701) (lf 2072701))) (node (node (lf 2214797333) (lf 1135032459483644004) (lf 2214797333) (lf 2214797333)) (node (lf 3959840803) (lf 1022405086409916438) (lf 3959840803) (lf 3959840803)) (node (lf 137453853434010) (lf 828744798566531092) (lf 137453853434010) (lf 137453853434010)) (node (lf 3195163) (lf 1153040264479834172) (lf 3195163) (lf 3195163))) (node (node (lf 86441664369572064459407374) (lf 954857685445673004) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12416622745) (lf 1022424879364341808) (lf 12416622745) (lf 12416622745)) (node (lf 131407277777063) (lf 140752387293204) (lf 131407277777063) (lf 131407277777063)) (lf 3211609))) (node (node (node (lf 7158066364012550996100) (lf 11677319173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 138550948364346) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295802051) (lf 6789140486433576091660) (lf 14295802051) (lf 14295802051)) (node (lf 1859763) (lf 6125057710773940551712) (lf 1859763) (lf 1859763))) (node (node (lf 783713206178758790) (lf 15436128358) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739076749) (lf 1022399588180606988) (lf 130303739076749) (lf 130303739076749)) (node (lf 14497259716) (lf 8559982882616152113166) (lf 14497259716) (lf 14497259716)) (node (lf 141304358953151) (lf 8191147093527231856678) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10404224882845061103626) (lf 837756399626174494) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93091568025198314593337380) (lf 1022408385213284378) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232909938719) (lf 828750296124751892) (lf 52232909938719) (lf 52232909938719)) (node (lf 3309863) (lf 1153043564893814872) (lf 3309863) (lf 3309863))) (node (node (lf 122608365592731) (lf 7822257252446690033710) (lf 122608365592731) (lf 122608365592731)) (node (lf 105015911276715) (lf 1022421581634715708) (lf 105015911276715) (lf 105015911276715)) (node (lf 15638241449) (lf 8560009908611962896406) (lf 15638241449) (lf 15638241449)) (lf 3457381))) (node (node (node (lf 1368199) (lf 954862086109429812) (lf 1368199) (lf 1368199)) (node (lf 7046897705) (lf 14362083414) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 7305739392490930634764) (lf 5973286983) (lf 5973286983)) (node (lf 2023655) (lf 8191147090228696973344) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 116557293027412) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155303) (lf 1022399588314824718) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311441649815) (lf 6494001589552452780046) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 7010609521500759752752) (lf 3514795) (lf 3514795))) (node (node (lf 120409073901723) (lf 8412697169198452523038) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730989123407855654) (lf 1130507970812559392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338137) (lf 855775192826560532) (lf 6510338137) (lf 6510338137)) (lf 3408183)) (node (node (lf 1297089471455674384) (lf 100067638165556) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 139100906021045) (lf 140752723673156) (lf 139100906021045) (lf 139100906021045)) (node (lf 1958059) (lf 8560081966206000955414) (lf 1958059) (lf 1958059)) (lf 3359091))) (node (node (node (lf 1138699) (lf 963870384741597238) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 17046683744) (lf 11745468587) (lf 11745468587)) (node (lf 1958031) (lf 1153040261258608652) (lf 1958031) (lf 1958031)) (node (lf 17248886969) (lf 8560145022098342395936) (lf 17248886969) (lf 17248886969))) (node (node (lf 118208171548823) (lf 119855827910746) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959233624260750) (lf 124805307432980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103971162662587912732344344) (lf 8191201123528620867598) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260687) (lf 8560136028093227171896) (lf 3260687) (lf 3260687))) (node (node (lf 18144022421519) (lf 7896017206044386557996) (lf 18144022421519) (lf 18144022421519)) (node (lf 9076653869361651925142) (lf 1022439172210409508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598678076773038304280612) (lf 882808885621522452) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178821)) (node (node (lf 88255274378863047984037892) (lf 139650057355316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638307647519) (lf 7010402336126691033100) (lf 34638307647519) (lf 34638307647519)) (node (lf 1957999) (lf 8560181045397803286550) (lf 1957999) (lf 1957999)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 837764097616855084) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 12214730806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294659) (lf 1153003977374351372) (lf 4765294659) (lf 4765294659)) (node (lf 974899) (lf 7010555466210603302938) (lf 974899) (lf 974899))) (node (node (lf 11610988683) (lf 14630469637) (lf 11610988683) (lf 11610988683)) (node (lf 97318390292621) (lf 1135024762163822678) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 7231799294908138962958) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153060609606910140) (lf 8560118002699601379364) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5972959257) (lf 94568603549726) (lf 5972959257) (lf 5972959257)) (node (lf 12148170899) (lf 1022418280549646358) (lf 12148170899) (lf 12148170899)) (node (lf 8389402715) (lf 999881586956746772) (lf 8389402715) (lf 8389402715)) (node (lf 3178785) (lf 8191327250706466537534) (lf 3178785) (lf 3178785))) (node (node (lf 122606352326811) (lf 9371909854331165917228) (lf 122606352326811) (lf 122606352326811)) (node (lf 34638576115739) (lf 1044959919931719728) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076870068535266394310) (lf 7010456384819777716246) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391835))) (node (node (node (lf 303109) (lf 954858787440328750) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 1144016568389992506) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1026937276495052932) (lf 8191093036038052151308) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389566549) (lf 7010501426313609642016) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214731789) (lf 1089648) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 1022408384273760268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106488855) (lf 6789122473134578204686) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773386943) (lf 1153022670817132582) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404369013426299748362) (lf 10603986974) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 103915996995749) (lf 1022425977399590938) (lf 103915996995749) (lf 103915996995749)) (node (lf 12913288357932668993566) (lf 999887084514967572) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3440941)) (node (node (lf 122608365592719) (lf 119858445107246) (lf 122608365592719) (lf 122608365592719)) (node (lf 9224227824150620029082) (lf 1044959920737026108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 909411) (lf 7231862349700968775702) (lf 909411) (lf 909411)) (lf 3457383))) (node (node (node (lf 335889) (lf 1026919680013271092) (lf 335889) (lf 335889)) (node (lf 15637749927) (lf 138552827412566) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 7010609501709550452748) (lf 7047159881) (lf 7047159881)) (node (lf 17114783959) (lf 7010591498306157215776) (lf 17114783959) (lf 17114783959))) (node (node (lf 10182981044251920580612) (lf 1035944471454072916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 131404458762415) (lf 1022408384407977998) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976533143) (lf 6789194530728616263694) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 8191210149419573297200) (lf 3227913) (lf 3227913))) (node (node (lf 12684845197) (lf 1035914782559698974) (lf 12684845197) (lf 12684845197)) (node (lf 105015777091751) (lf 1022439171941974048) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457315872) (lf 846773490995822612) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211577)) (node (node (lf 10805821592) (lf 9297978767246163886132) (lf 10805821592) (lf 10805821592)) (node (lf 12685058221) (lf 140752723689542) (lf 12685058221) (lf 12685058221)) (node (lf 7584194661) (lf 8191183113528157863958) (lf 7584194661) (lf 7584194661)) (lf 3506547))) (node (node (node (lf 2885902347) (lf 100064618610742) (lf 2885902347) (lf 2885902347)) (node (lf 11745452195) (lf 139653278580836) (lf 11745452195) (lf 11745452195)) (node (lf 5839167571) (lf 693632409685622798) (lf 5839167571) (lf 5839167571)) (node (lf 140753999036600) (lf 8560181050895361425440) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 118209782145171) (lf 119855828041818) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672337) (lf 124806381305876) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384981) (lf 1153025967741452302) (lf 14564384981) (lf 14564384981)) (node (lf 3195157) (lf 8560172056890246201400) (lf 3195157) (lf 3195157))) (node (node (lf 52229017165839) (lf 102266124582956) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515577) (lf 1022413883576811558) (lf 1515577) (lf 1515577)) (node (lf 128108474179749) (lf 972881979022753812) (lf 128108474179749) (lf 128108474179749)) (lf 3342661)) (node (node (lf 99517145063587) (lf 9371909858729212428340) (lf 99517145063587) (lf 99517145063587)) (node (lf 105015911309487) (lf 675616911396077580) (lf 105015911309487) (lf 105015911309487)) (node (lf 8523735143) (lf 1153040261929697302) (lf 8523735143) (lf 8523735143)) (lf 3441023))))) (node (node (node (node (node (lf 90119) (lf 1105925) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 1035926877187604532) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866527) (lf 972854491231715340) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911023) (lf 7010483408616565243930) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403045515) (lf 12483338298) (lf 10403045515) (lf 10403045515)) (node (lf 6862972516324592599178) (lf 17046683760) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916739) (lf 855761998686879758) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 1153043561135718432) (lf 1040507) (lf 1040507))) (node (node (lf 7896026205551489900678) (lf 126452763508832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879694508) (lf 124809065988116) (lf 11879694508) (lf 11879694508)) (node (lf 6376087579) (lf 8191327224318187470862) (lf 6376087579) (lf 6376087579)) (node (lf 3162391) (lf 1153043562746331192) (lf 3162391) (lf 3162391))) (node (node (lf 34636696870927) (lf 11543511084) (lf 34636696870927) (lf 34636696870927)) (node (lf 1405154423310975000) (lf 1022425978204897318) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1044961022799544484) (lf 140750642249748) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3293511))) (node (node (node (lf 1597575) (lf 954857687928700972) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 116560715481146) (lf 127004935774371) (lf 127004935774371)) (node (lf 1017928977795809475) (lf 6789122472035066576908) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 2023651) (lf 1153022670011826202) (lf 2023651) (lf 2023651))) (node (node (lf 9961448974183116652550) (lf 1089632) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318390243469) (lf 1035947767908532314) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135043605) (lf 1153003977508569102) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438225983) (lf 8560136017098110894116) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416458905) (lf 98966650126366) (lf 12416458905) (lf 12416458905)) (node (lf 12550824083) (lf 972859989528608790) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 828746997589819412) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 1153030369411907652) (lf 3227941) (lf 3227941))) (node (node (lf 122606352326799) (lf 1144008871808598060) (lf 122606352326799) (lf 122606352326799)) (node (lf 94905178124557991190806554) (lf 1022425979412856888) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 62129454243941) (lf 6493974572352735019030) (lf 62129454243941) (lf 62129454243941)) (lf 3342687))) (node (node (node (lf 1105927) (lf 819754097288069172) (lf 1105927) (lf 1105927)) (node (lf 3825541159) (lf 14227865684) (lf 3825541159) (lf 3825541159)) (node (lf 12027736550504451858438) (lf 7305703363693911605260) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8523800679) (lf 7010510433512864399392) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 16912539772) (lf 1812111379) (lf 1812111379)) (node (lf 34637904994343) (lf 1022424876948422668) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511432038389123694614) (lf 8191075022739054264334) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249067261) (lf 1153043561538371622) (lf 17249067261) (lf 17249067261))) (node (node (lf 12550627475) (lf 139648580960286) (lf 12550627475) (lf 12550627475)) (node (lf 103366241173668) (lf 140754333941786) (lf 103366241173668) (lf 103366241173668)) (node (lf 14967070879) (lf 855774093314916372) (lf 14967070879) (lf 14967070879)) (lf 3457327)) (node (node (lf 8191210140627843072142) (lf 139649654702126) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064504365) (lf 1044959920871243838) (lf 33539064504365) (lf 33539064504365)) (node (lf 109412288176133264657432618) (lf 1153012774138593302) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391))) (node (node (node (lf 79791760605869320014184452) (lf 1144013270459334708) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 14630649946) (lf 15637815465) (lf 15637815465)) (node (lf 15906414733) (lf 7305793435686459179020) (lf 15906414733) (lf 15906414733)) (node (lf 17249001705) (lf 7969840204539308245024) (lf 17249001705) (lf 17249001705))) (node (node (lf 47830836371475) (lf 117656670437462) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015105872015) (lf 1022435872199081998) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076770979996205891734) (lf 7969786151448175050766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 8560181059691454447664) (lf 3195149) (lf 3195149))) (node (node (lf 12617728140) (lf 1144001175227334686) (lf 12617728140) (lf 12617728140)) (node (lf 105015642841239) (lf 1022413883442593828) (lf 105015642841239) (lf 105015642841239)) (node (lf 1892579) (lf 1044931877552914452) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 11476983971) (lf 117659824472116) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 140752723886174) (lf 1564735) (lf 1564735)) (node (lf 8389500973) (lf 7969849206241004863510) (lf 8389500973) (lf 8389500973)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 10604306462) (lf 286731) (lf 286731)) (node (lf 8412490009117514285188) (lf 837769592691966006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551768223) (lf 6493929530858903093260) (lf 140200551768223) (lf 140200551768223)) (node (lf 1657386792662171752) (lf 6493992588950267789338) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 1135009369605242938) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 9298122900026426048596) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 5682272792713718054926) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 6936768495413189017636) (lf 2089211) (lf 2089211))) (node (node (lf 2214797335) (lf 1035953267547095140) (lf 2214797335) (lf 2214797335)) (node (lf 3691421747) (lf 17181728788) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825607806998102042) (lf 693636807732150292) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293463) (lf 1153029269363392572) (lf 3293463) (lf 3293463))) (node (node (lf 52228882882575) (lf 138550008840236) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416639145) (lf 140752723427366) (lf 12416639145) (lf 12416639145)) (node (lf 108203214782563847118798918) (lf 1044953867785797652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424599))) (node (node (node (lf 1335443) (lf 810743599364210734) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 125356808634426) (lf 100617059360931) (lf 100617059360931)) (node (lf 11953940559313576148996) (lf 8191075021639542636556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056403) (lf 8560289133987883630618) (lf 2056403) (lf 2056403))) (node (node (lf 10671480971) (lf 15301910628) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577741) (lf 127558583541864) (lf 130304007577741) (lf 130304007577741)) (node (lf 14497259730) (lf 7010456380421731205134) (lf 14497259730) (lf 14497259730)) (node (lf 14093884496544365527102) (lf 1153049058962374692) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 32437673615371) (lf 100066161770526) (lf 32437673615371) (lf 32437673615371)) (node (lf 33538930286613) (lf 140754333909014) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332690001951) (lf 140747823333396) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 8560289158177139441734) (lf 3211559) (lf 3211559))) (node (node (lf 122606218076311) (lf 819750796135940142) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399648939) (lf 1130531062167699512) (lf 103916399648939) (lf 103916399648939)) (node (lf 62129454227497) (lf 7231844335302459260950) (lf 62129454227497) (lf 62129454227497)) (lf 3375461))) (node (node (node (lf 581639) (lf 12080021511) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 138552693194836) (lf 7046766629) (lf 7046766629)) (node (lf 15503909063) (lf 1153018271025725452) (lf 15503909063) (lf 15503909063)) (node (lf 7986798647) (lf 7010555469509138186272) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 17046757502) (lf 12013723795) (lf 12013723795)) (node (lf 91277957943850287122169894) (lf 140752723214348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881991) (lf 7231862345302922264590) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227907) (lf 8191183127821809025072) (lf 3227907) (lf 3227907))) (node (node (lf 14698373275) (lf 963857188119035934) (lf 14698373275) (lf 14698373275)) (node (lf 34638441930775) (lf 1022418281220735008) (lf 34638441930775) (lf 34638441930775)) (node (lf 140202699579551) (lf 1044925280483049492) (lf 140202699579551) (lf 140202699579551)) (lf 3309873)) (node (node (lf 1297054836638023696) (lf 9298140893534214635566) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1423205656064065580) (lf 1022435875822960708) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1941675) (lf 7231916392896497319958) (lf 1941675) (lf 1941675)) (lf 3457393))) (node (node (node (lf 1384581) (lf 12214255623) (lf 1384581) (lf 1384581)) (node (lf 3154485291) (lf 15435874400) (lf 3154485291) (lf 3154485291)) (node (lf 1630351) (lf 8560181039900245147660) (lf 1630351) (lf 1630351)) (node (lf 16577798329) (lf 7305766425083811184672) (lf 16577798329) (lf 16577798329))) (node (node (lf 84023517546404981246148614) (lf 117656804786262) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8781442908838841073806) (lf 140754333843470) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332287348821) (lf 8191183109130111352846) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 1153043562209460272) (lf 3162383) (lf 3162383))) (node (node (lf 18144022454287) (lf 9371729710346070769708) (lf 18144022454287) (lf 18144022454287)) (node (lf 135801968320663) (lf 1022424878559035428) (lf 135801968320663) (lf 135801968320663)) (node (lf 57731139018789) (lf 999900278654697492) (lf 57731139018789) (lf 57731139018789)) (lf 3244349)) (node (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 5903597691702104670220) (lf 34638576082975) (lf 34638576082975)) (node (lf 2072813) (lf 8191237156723686408214) (lf 2072813) (lf 2072813)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783720902088310828) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 12214599734) (lf 1368103) (lf 1368103)) (node (lf 1144019321196232862) (lf 7305586270103599759372) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 958515) (lf 8560036932408750424090) (lf 958515) (lf 958515))) (node (node (lf 1206988890464952324) (lf 14362001413) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 90673421238057828838834188) (lf 981902372954128470) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1744981) (lf 6789077437138304417806) (lf 1744981) (lf 1744981)) (node (lf 14020088513050675347516) (lf 8560081973902582349860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410069) (lf 126452763590758) (lf 3825410069) (lf 3825410069)) (node (lf 12282405043) (lf 1022407285433204758) (lf 12282405043) (lf 12282405043)) (node (lf 137453652033690) (lf 855766396733407252) (lf 137453652033690) (lf 137453652033690)) (node (lf 3244315) (lf 1153043563014766652) (lf 3244315) (lf 3244315))) (node (node (lf 88521357615255) (lf 9298113870836938735660) (lf 88521357615255) (lf 88521357615255)) (node (lf 833265998702641304) (lf 1022425978875985968) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 128108608413863) (lf 140753058463764) (lf 128108608413863) (lf 128108608413863)) (lf 3227993))) (node (node (node (lf 1089541) (lf 11678031918) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 139650460008506) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369543875) (lf 7010501415318493364236) (lf 15369543875) (lf 15369543875)) (node (lf 1728691) (lf 6493992592248802672672) (lf 1728691) (lf 1728691))) (node (node (lf 1140973581) (lf 15435874311) (lf 1140973581) (lf 1140973581)) (node (lf 130304812884109) (lf 1022401787203895308) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761367) (lf 1153006176531857422) (lf 1761367) (lf 1761367)) (node (lf 141304358887647) (lf 8560081975002093977638) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10404368998033136959498) (lf 116558836432926) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 93091568025196665124454420) (lf 1022413882771505178) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 69825364451359) (lf 846764694902669332) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326247) (lf 1153049062452035672) (lf 3326247) (lf 3326247))) (node (node (lf 105014031999119) (lf 837765194645454894) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911276699) (lf 1022424880169648188) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108541542568) (lf 1153009475603660822) (lf 128108541542568) (lf 128108541542568)) (lf 3539301))) (node (node (node (lf 1630343) (lf 963869285229969460) (lf 1630343) (lf 1630343)) (node (lf 11342766245) (lf 125358687682646) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 8191183108030599725068) (lf 7047028807) (lf 7047028807)) (node (lf 2023639) (lf 8560081971703559094304) (lf 2023639) (lf 2023639))) (node (node (lf 945853788618670227) (lf 1026937272199315540) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 97318524477583) (lf 1022401787338113038) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804250415255) (lf 6936723447322287325198) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 7969840213335401267248) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 9298140884738121613342) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 93696104730988573316399126) (lf 1022424878290599968) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510338081) (lf 972868784883023892) (lf 6510338081) (lf 6510338081)) (lf 3424567)) (node (node (lf 10625756950164884619280) (lf 819754094670823476) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685107373) (lf 1022435875957178438) (lf 12685107373) (lf 12685107373)) (node (lf 1859755) (lf 1153018271696814102) (lf 1859755) (lf 1859755)) (lf 3391859))) (node (node (node (lf 1006739467) (lf 981884783251111990) (lf 1006739467) (lf 1006739467)) (node (lf 11611234467) (lf 126459138850916) (lf 11611234467) (lf 11611234467)) (node (lf 14966907023) (lf 1153043559793541132) (lf 14966907023) (lf 14966907023)) (node (lf 17248755897) (lf 1153025968949411872) (lf 17248755897) (lf 17248755897))) (node (node (lf 118209782161559) (lf 1026940570734198874) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 137999446966292) (lf 1450033) (lf 1450033)) (node (lf 12691760790363645214744) (lf 8560136005003482988558) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293455) (lf 1153024871048380472) (lf 3293455) (lf 3293455))) (node (node (lf 34636831121431) (lf 6863008545114027376684) (lf 34636831121431) (lf 34636831121431)) (node (lf 9076626847213796245654) (lf 1044959919126413348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 107598382910851810972958756) (lf 972880879511109652) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3195205)) (node (node (lf 88255274414891845003001860) (lf 8412670159695316156468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672815) (lf 8190993956846249820172) (lf 69823216672815) (lf 69823216672815)) (node (lf 7584211047) (lf 1153030366324899862) (lf 7584211047) (lf 7584211047)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 11543085061) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 138550679928886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5033746499) (lf 6493947545257412608012) (lf 5033746499) (lf 5033746499)) (node (lf 811059) (lf 7969786158045244817434) (lf 811059) (lf 811059))) (node (node (lf 1417357) (lf 14630821978) (lf 1417357) (lf 1417357)) (node (lf 103915460059301) (lf 1144031961552781398) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973385285) (lf 7305586271203111387150) (lf 5973385285) (lf 5973385285)) (node (lf 140754468946108) (lf 7010609514903689986084) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 5973155865) (lf 774706003769131038) (lf 5973155865) (lf 5973155865)) (node (lf 12550856883) (lf 1022420479572934678) (lf 12550856883) (lf 12550856883)) (node (lf 8389353557) (lf 1044917583901540372) (lf 8389353557) (lf 8389353557)) (node (lf 3211553) (lf 1153040264614051902) (lf 3211553) (lf 3211553))) (node (node (lf 88521357582479) (lf 981879283209945132) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550665770) (lf 140752723509296) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870068535266394278) (lf 7231817313704694988822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539291))) (node (node (node (lf 565253) (lf 963865986829303854) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 8486529196882861523002) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1153011673955860492) (lf 1630279) (lf 1630279)) (node (lf 8389566517) (lf 7231862355198526914592) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473613) (lf 917511) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 792710506875322380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641470535) (lf 6936696425724523053070) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445881521099734106334) (lf 1153024869840420902) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671579283) (lf 125354929586206) (lf 10671579283) (lf 10671579283)) (node (lf 103916265447589) (lf 1022435873004388378) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070935) (lf 1044923081459761172) (lf 14967070935) (lf 14967070935)) (lf 3457325)) (node (node (lf 7010483411371519295630) (lf 11677728814) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227824150619963546) (lf 140752723607612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 909387) (lf 8191093041535610290198) (lf 909387) (lf 909387)) (lf 3539303))) (node (node (node (lf 598033) (lf 1026919680147488820) (lf 598033) (lf 598033)) (node (lf 11879653541) (lf 139652339056726) (lf 11879653541) (lf 11879653541)) (node (lf 1486237360089219082) (lf 7969840193544191967244) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 17114783927) (lf 7231952427191074488352) (lf 17114783927) (lf 17114783927))) (node (node (lf 83418980840614172431630340) (lf 116557158940756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131403519221903) (lf 1022413881966198798) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804116066455) (lf 6936768483318561112078) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 1153025970023153712) (lf 3260681) (lf 3260681))) (node (node (lf 12684894349) (lf 1134993975838244894) (lf 12684894349) (lf 12684894349)) (node (lf 105015777091735) (lf 1044959918857977888) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 855780690384781332) (lf 1859683) (lf 1859683)) (lf 3227961)) (node (node (lf 2617548835) (lf 9371765743541136310324) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 1022439175700070488) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389533805) (lf 8560117995003019984918) (lf 8389533805) (lf 8389533805)) (lf 3539315))) (node (node (node (lf 5033385995) (lf 100064484524086) (lf 5033385995) (lf 5033385995)) (node (lf 12550791339) (lf 15435956326) (lf 12550791339) (lf 12550791339)) (node (lf 6107603027) (lf 720654007852498958) (lf 6107603027) (lf 6107603027)) (node (lf 140753998905528) (lf 1153030366995988512) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 118209782210711) (lf 1135026961791287386) (lf 118209782210711) (lf 118209782210711)) (node (lf 11215841098488869093392) (lf 124806918242324) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384921) (lf 8560172033800502018062) (lf 14564384921) (lf 14564384921)) (node (lf 3227925) (lf 8560181064089500958776) (lf 3227925) (lf 3227925))) (node (node (lf 52231030448159) (lf 9371783753541599313964) (lf 52231030448159) (lf 52231030448159)) (node (lf 31339772813337) (lf 1022418281623388198) (lf 31339772813337) (lf 31339772813337)) (node (lf 130307497435301) (lf 999903577189629972) (lf 130307497435301) (lf 130307497435301)) (lf 3162439)) (node (node (lf 125905424130211) (lf 981883681256456244) (lf 125905424130211) (lf 125905424130211)) (node (lf 105015911309471) (lf 720652908340871180) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449927727) (lf 8560289131788860375062) (lf 7449927727) (lf 7449927727)) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 10603446277) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 1144013269855109172) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015642808479) (lf 1044912086343385100) (lf 105015642808479) (lf 105015642808479)) (node (lf 2089199) (lf 7231844337501482516506) (lf 2089199) (lf 2089199))) (node (node (lf 11476787339) (lf 12483354682) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 999877188910219278) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 1153049058693939232) (lf 1007707) (lf 1007707))) (node (node (lf 7896026205551422750854) (lf 126452897726560) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879694504) (lf 124809468690452) (lf 11879694504) (lf 11879694504)) (node (lf 6107521051) (lf 8560289127390813863950) (lf 6107521051) (lf 6107521051)) (node (lf 3211543) (lf 1153049060304551992) (lf 3211543) (lf 3211543))) (node (node (lf 52228882915343) (lf 125355869110316) (lf 52228882915343) (lf 52228882915343)) (node (lf 101717107974313) (lf 1022435873809694758) (lf 101717107974313) (lf 101717107974313)) (node (lf 1062975421309026468) (lf 972886377069330452) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342663))) (node (node (node (lf 1204363) (lf 954857688062918700) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 117660227125306) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 7010483400919983849484) (lf 1613893) (lf 1613893)) (node (lf 2023635) (lf 1153024869035114522) (lf 2023635) (lf 2023635))) (node (node (lf 9961448981879765196806) (lf 786439) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130304007577765) (lf 1144034160576036954) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974708232082422267924) (lf 5903651735997144842254) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 14093884496544902529118) (lf 1153024869706203172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563942553) (lf 810734800788160542) (lf 14563942553) (lf 14563942553)) (node (lf 6863008549520194945170) (lf 1022439171270885398) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 69825498701915) (lf 855768595756695572) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260709) (lf 8560289157077627813956) (lf 3260709) (lf 3260709))) (node (node (lf 122608365609119) (lf 98967723868206) (lf 122608365609119) (lf 122608365609119)) (node (lf 105016045559987) (lf 1022435875017654328) (lf 105016045559987) (lf 105016045559987)) (node (lf 57731273498697) (lf 6789122477532624715798) (lf 57731273498697) (lf 57731273498697)) (lf 3375457))) (node (node (node (lf 122887) (lf 837768495663366196) (lf 122887) (lf 122887)) (node (lf 7046766631) (lf 125358553464916) (lf 7046766631) (lf 7046766631)) (node (lf 14430036163) (lf 7969786150348663422988) (lf 14430036163) (lf 14430036163)) (node (lf 8523800663) (lf 7231871362397781671968) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570207763) (lf 17046683653) (lf 5570207763) (lf 5570207763)) (node (lf 26941189316623) (lf 1022425976460066828) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110882003) (lf 8560009904213916385294) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249059068) (lf 6936804530807277813808) (lf 17249059068) (lf 17249059068))) (node (node (lf 14698111123) (lf 8043735266125826129950) (lf 14698111123) (lf 14698111123)) (node (lf 103366442524836) (lf 1022407286104293408) (lf 103366442524836) (lf 103366442524836)) (node (lf 140202699612319) (lf 882795691481792532) (lf 140202699612319) (lf 140202699612319)) (lf 3211569)) (node (node (lf 8191210140077751713934) (lf 8412670156396781273134) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860085) (lf 140750239850558) (lf 68723570860085) (lf 68723570860085)) (node (lf 1958125) (lf 6789194535126662774806) (lf 1958125) (lf 1958125)) (lf 3375473))) (node (node (node (lf 1253511) (lf 837769595174993974) (lf 1253511) (lf 1253511)) (node (lf 15637881001) (lf 138553095848026) (lf 15637881001) (lf 15637881001)) (node (lf 15839297676) (lf 8191237151226128269324) (lf 15839297676) (lf 15839297676)) (node (lf 17249001689) (lf 8191201133424225517600) (lf 17249001689) (lf 17249001689))) (node (node (lf 47832447049751) (lf 117656804655190) (lf 47832447049751) (lf 47832447049751)) (node (lf 131403384938639) (lf 1022439170734014478) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 8191147080333092323342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 1153030368069730352) (lf 3244301) (lf 3244301))) (node (node (lf 12617777292) (lf 6715398563727063498796) (lf 12617777292) (lf 12617777292)) (node (lf 100617327796375) (lf 1022418281489170468) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859779) (lf 140749299908628) (lf 1859779) (lf 1859779)) (lf 3440955)) (node (node (lf 12013854883) (lf 119858847760436) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148527) (lf 140753059471464) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980484325) (lf 8560145016600784257046) (lf 16980484325) (lf 16980484325)) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 963857190602063902) (lf 548875) (lf 548875)) (node (lf 8412526037914533249156) (lf 116560447045686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 860289795624386718) (lf 6789077436038792790028) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13577312605488510992432) (lf 8560027925209495666714) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887652990688889487364) (lf 14227767301) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 8412697198885266473044) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569923) (lf 5903633721598635327502) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 7010555471708161441828) (lf 2056411) (lf 2056411))) (node (node (lf 3825410071) (lf 1035953267681312868) (lf 3825410071) (lf 3825410071)) (node (lf 3959857203) (lf 17181925396) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 720658405899026452) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 1153030368875036732) (lf 3326231) (lf 3326231))) (node (node (lf 52231030431767) (lf 139649520484396) (lf 52231030431767) (lf 52231030431767)) (node (lf 12416639129) (lf 140754334040102) (lf 12416639129) (lf 12416639129)) (node (lf 108203214782563847118798886) (lf 140751984590868) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490135))) (node (node (node (lf 1597587) (lf 819750798618968110) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 126456320278586) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681115941660810297348) (lf 8560009903114404757516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056371) (lf 1153043560733065242) (lf 2056371) (lf 2056371))) (node (node (lf 11745222795) (lf 15301927012) (lf 11745222795) (lf 11745222795)) (node (lf 103915460010125) (lf 1022395190134030348) (lf 103915460010125) (lf 103915460010125)) (node (lf 118761551708356) (lf 7231817309306648477710) (lf 118761551708356) (lf 118761551708356)) (node (lf 115457101795695841518534718) (lf 6789194543922755797030) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 50031738740763) (lf 8412535039611866890270) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638464533) (lf 1022405086678351898) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825498701855) (lf 738678302235164692) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227943) (lf 1153043563685855302) (lf 3227943) (lf 3227943))) (node (node (lf 105014032031887) (lf 8486322024702932336686) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399648923) (lf 140752723574840) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257893) (lf 7969714098252183502870) (lf 15638257893) (lf 15638257893)) (lf 3391845))) (node (node (node (lf 1171591) (lf 12080701492) (lf 1171591) (lf 1171591)) (node (lf 3825606697) (lf 139652204838996) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575395639430) (lf 7010591487311040937996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986667575) (lf 7231916398394055458848) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 963886877550231636) (lf 14161207443) (lf 14161207443)) (node (lf 105015240155307) (lf 140754333827084) (lf 105015240155307) (lf 105015240155307)) (node (lf 135804653084887) (lf 8191093037137563779086) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326211) (lf 8560118009296671146032) (lf 3326211) (lf 3326211))) (node (node (lf 102815008776339) (lf 9371909846634584522782) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772698647) (lf 1022420480244023328) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587295) (lf 140748494503956) (lf 17114587295) (lf 17114587295)) (lf 3424565)) (node (node (lf 10625756950164884619280) (lf 1135002771931267118) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916399665325) (lf 1022439174357893188) (lf 103916399665325) (lf 103916399665325)) (node (lf 1958115) (lf 7969786155846221561878) (lf 1958115) (lf 1958115)) (lf 3482023))) (node (node (node (lf 1384601) (lf 12214919222) (lf 1384601) (lf 1384601)) (node (lf 3959791659) (lf 917600) (lf 3959791659) (lf 3959791659)) (node (lf 1958111) (lf 1153030365653811212) (lf 1958111) (lf 1958111)) (node (lf 16577667257) (lf 7969849211738563002400) (lf 16577667257) (lf 16577667257))) (node (node (lf 84023517546408279848181766) (lf 1135024762768031830) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8781505959783715651726) (lf 124804636262420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287348809) (lf 8560117990604973473806) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 1153049059767681072) (lf 3211535) (lf 3211535))) (node (node (lf 34636831121435) (lf 98967589650476) (lf 34636831121435) (lf 34636831121435)) (node (lf 7010591510958326464662) (lf 1022425978070679588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64328208785445) (lf 1044936275599491092) (lf 64328208785445) (lf 64328208785445)) (lf 3350935)) (node (node (lf 55528894341157) (lf 12080513076) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705583) (lf 6493893502061884063756) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980484269) (lf 8560172038198548529174) (lf 16980484269) (lf 16980484269)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 810742499852582956) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 125356540198966) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019320927797406) (lf 8191029985643268849676) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 974947) (lf 6789194537325686030362) (lf 974947) (lf 974947))) (node (node (lf 11610988683) (lf 14362386518) (lf 11610988683) (lf 11610988683)) (node (lf 97318390292645) (lf 9371927891819419615318) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973385299) (lf 6936651389728249266190) (lf 5973385299) (lf 5973385299)) (node (lf 141304224653501) (lf 1153018272636338212) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972893717) (lf 1135033558995271782) (lf 5972893717) (lf 5972893717)) (node (lf 12550840499) (lf 1022408384944848918) (lf 12550840499) (lf 12550840499)) (node (lf 1126021967331868826) (lf 882787994900283412) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277083) (lf 1153049060572987452) (lf 3277083) (lf 3277083))) (node (node (lf 88521357615247) (lf 8043744281021662281772) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 1022435874480783408) (lf 1531963) (lf 1531963)) (node (lf 131407143297191) (lf 5903651740395191353366) (lf 131407143297191) (lf 131407143297191)) (lf 3277145))) (node (node (node (lf 106501) (lf 11677319175) (lf 106501) (lf 106501)) (node (lf 8486285992611741450374) (lf 8043735281518988918842) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377182403) (lf 7231862344203410636812) (lf 125908377182403) (lf 125908377182403)) (node (lf 1126035161941164210) (lf 6789140497428692369440) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214731791) (lf 15436144742) (lf 2214731791) (lf 2214731791)) (node (lf 6936768500368374268044) (lf 1022405085738827788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775721031) (lf 6125039686479826386958) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358887615) (lf 1153018272770555942) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10404369013426501148690) (lf 117658348077086) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916265447603) (lf 1022421579353014298) (lf 103916265447603) (lf 103916265447603)) (node (lf 69825364418591) (lf 855771894291628052) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375405) (lf 1153049062854688862) (lf 3375405) (lf 3375405))) (node (node (lf 122606218043535) (lf 116559910174766) (lf 122606218043535) (lf 122606218043535)) (node (lf 105015911211163) (lf 1022425979681292348) (lf 105015911211163) (lf 105015911211163)) (node (lf 909421) (lf 6789140491931134230550) (lf 909421) (lf 909421)) (lf 3408231))) (node (node (node (lf 139271) (lf 981883683739484212) (lf 139271) (lf 139271)) (node (lf 11879653543) (lf 126458199326806) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 8560117989505461846028) (lf 5973286981) (lf 5973286981)) (node (lf 2023607) (lf 1153018272367902752) (lf 2023607) (lf 2023607))) (node (node (lf 46732801155093) (lf 1026937269984591879) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221927) (lf 1022405085873045518) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609976631447) (lf 8191102044336818536462) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178761) (lf 8191201142220318539824) (lf 3178761) (lf 3178761))) (node (node (lf 10805797005) (lf 9371927861033094037534) (lf 10805797005) (lf 10805797005)) (node (lf 105015777091763) (lf 1022425977802244128) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690018337) (lf 1044926379994693652) (lf 53332690018337) (lf 53332690018337)) (lf 3522871)) (node (node (lf 1297089471455625232) (lf 8412535051706494795828) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139100906021037) (lf 1022439174492110918) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056363) (lf 6936804516513626652694) (lf 2056363) (lf 2056363)) (lf 3424627))) (node (node (node (lf 1812045835) (lf 981884783385329718) (lf 1812045835) (lf 1812045835)) (node (lf 12550774955) (lf 15301738596) (lf 12550774955) (lf 12550774955)) (node (lf 130856783495310) (lf 1153049057351761932) (lf 130856783495310) (lf 130856783495310)) (node (lf 15638143161) (lf 7305793446681575456800) (lf 15638143161) (lf 15638143161))) (node (node (lf 100615985488019) (lf 1035947769988956250) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695688749) (lf 124805575901204) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691792317210438467608) (lf 1153024868229808142) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326223) (lf 8560145035292481929272) (lf 3326223) (lf 3326223))) (node (node (lf 52229017165847) (lf 100067101294636) (lf 52229017165847) (lf 52229017165847)) (node (lf 9076653869361651826838) (lf 140752723410980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 107598678076771388835266596) (lf 1044938474622779412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227973)) (node (node (lf 88255274414894044026257412) (lf 8043744285419708792884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216672799) (lf 8559928838321111941132) (lf 69823216672799) (lf 69823216672799)) (node (lf 8523751535) (lf 8191327228716233981974) (lf 8523751535) (lf 8523751535)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 11543814188) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 139650191573046) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13356277955) (lf 6789095450437302304780) (lf 13356277955) (lf 13356277955)) (node (lf 679987) (lf 8191147086930162090010) (lf 679987) (lf 679987))) (node (node (lf 1171471) (lf 14630469639) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 8486529212276024311894) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973385237) (lf 7969669057857863204878) (lf 5973385237) (lf 5973385237)) (node (lf 139105000063164) (lf 7231970443788607258660) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10805780631) (lf 95668115193886) (lf 10805780631) (lf 10805780631)) (node (lf 12282388643) (lf 1022421579084578838) (lf 12282388643) (lf 12282388643)) (node (lf 8389402709) (lf 140747554865172) (lf 8389402709) (lf 8389402709)) (node (lf 3244321) (lf 1153043563148984382) (lf 3244321) (lf 3244321))) (node (node (lf 105014166282391) (lf 9298140892434703007788) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550665754) (lf 140754334122032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076843046387410583718) (lf 8191048005539336503318) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195229))) (node (node (node (lf 1155205) (lf 981880385338818606) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 1144016568390123578) (lf 1384489) (lf 1384489)) (node (lf 12027664485213765386246) (lf 6494001588452941152268) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564565) (lf 8560027928508030550048) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288604689) (lf 1106032) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 1022413881831981068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641372183) (lf 7010483402019495477262) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099734106302) (lf 8191210143922015158310) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10671579275) (lf 126454441230366) (lf 10671579275) (lf 10671579275)) (node (lf 846777897163571364) (lf 1022439171539320858) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 140202699612375) (lf 140748226035732) (lf 140202699612375) (lf 140202699612375)) (lf 3522861)) (node (node (lf 8191075032088930599054) (lf 125356003328046) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224218816401005428890) (lf 140754334220348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 909355) (lf 8560027923010472411158) (lf 909355) (lf 909355)) (lf 3359083))) (node (node (node (lf 335897) (lf 1035926879402246196) (lf 335897) (lf 335897)) (node (lf 12416524453) (lf 14630518874) (lf 12416524453) (lf 12416524453)) (node (lf 1941701) (lf 8191201122429109239820) (lf 1941701) (lf 1941701)) (node (lf 16577781975) (lf 8191183119025716002848) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645083369476) (lf 1135023663256404052) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015105904807) (lf 1022418280012775438) (lf 105015105904807) (lf 105015105904807)) (node (lf 9076798002144061571270) (lf 7010555459613533536270) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293449) (lf 7305793455477668479024) (lf 3293449) (lf 3293449))) (node (node (lf 103364831690892) (lf 1144001175227203614) (lf 103364831690892) (lf 103364831690892)) (node (lf 135802505339063) (lf 140752723378208) (lf 135802505339063) (lf 135802505339063)) (node (lf 827491) (lf 882802288551657492) (lf 827491) (lf 827491)) (lf 3277113)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (node (lf 16980091061) (lf 1044959922616074328) (lf 16980091061) (lf 16980091061)) (node (lf 7584194605) (lf 1153022669743390742) (lf 7584194605) (lf 7584194605)) (lf 3252619))) (node (node (node (lf 9597722763) (lf 1135007170581987382) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 138553901154406) (lf 11745452171) (lf 11745452171)) (node (lf 6107619411) (lf 747675606019375118) (lf 6107619411) (lf 6107619411)) (node (lf 135255501242552) (lf 8191327234213792120864) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 6715326495144419672198) (lf 1135026961925505114) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318524526761) (lf 124807186710548) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564368537) (lf 1153029266276384782) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 8560262128882793775160) (lf 3277077) (lf 3277077))) (node (node (lf 17044242358287) (lf 116559775957036) (lf 17044242358287) (lf 17044242358287)) (node (lf 11511025036863824265240) (lf 1022420480646676518) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1062977070778040516) (lf 1044939574134423572) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211591)) (node (node (lf 99517413499043) (lf 8486484157588052852788) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866551) (lf 792710503452540940) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523735087) (lf 1153043560464629782) (lf 8523735087) (lf 8523735087)) (lf 3506559))))) (node (node (node (node (node (lf 548871) (lf 10604290078) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 9372080995515052818484) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551833775) (lf 140746883760140) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114718383) (lf 8191075029336124031002) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476885643) (lf 954865384510095418) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350181) (lf 8043744303011894837332) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 1044913185855012878) (lf 14698602707) (lf 14698602707)) (node (lf 1007675) (lf 8560036937906308562980) (lf 1007675) (lf 1007675))) (node (node (lf 1253401) (lf 9060614240) (lf 1253401) (lf 1253401)) (node (lf 11879678120) (lf 127558583386132) (lf 11879678120) (lf 11879678120)) (node (lf 52232909840411) (lf 1153043559927758862) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 1153025970828460092) (lf 3227927) (lf 3227927))) (node (node (lf 52231030431771) (lf 126455380754476) (lf 52231030431771) (lf 52231030431771)) (node (lf 101717107974297) (lf 1022439172344627238) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892455) (lf 1044943972181000212) (lf 1892455) (lf 1892455)) (lf 3244363))) (node (node (node (lf 1335435) (lf 963864887183458348) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 119859250413626) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042054213) (lf 7231844329804901122060) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023603) (lf 8560145018799807512602) (lf 2023603) (lf 2023603))) (node (node (lf 9961448981879698046982) (lf 1106016) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915728511117) (lf 8486529214475047567450) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530437) (lf 6493947546356924235790) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544902529086) (lf 1153030367264423972) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139161) (lf 8412526032412612132894) (lf 14564139161) (lf 14564139161)) (node (lf 1482805) (lf 1044959918186889238) (lf 1482805) (lf 1482805)) (node (lf 53332690034719) (lf 999883785980035092) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309861) (lf 1153043563551637572) (lf 3309861) (lf 3309861))) (node (node (lf 87421577519247) (lf 100067235512366) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559979) (lf 1022439173552586808) (lf 105016045559979) (lf 105016045559979)) (node (lf 62129454243913) (lf 6936696430122569564182) (lf 62129454243913) (lf 62129454243913)) (lf 3490145))) (node (node (node (lf 188423) (lf 12080021509) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 126458065109076) (lf 3288670245) (lf 3288670245)) (node (lf 15503777987) (lf 8191147079233580695564) (lf 15503777987) (lf 15503777987)) (node (lf 8523800631) (lf 8560036935707285307424) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 17046741118) (lf 1812127763) (lf 1812127763)) (node (lf 34637904994319) (lf 1022439170599796748) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441748167) (lf 1153009475066789902) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 7231952435987167510576) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 9298113863140357341214) (lf 12550627467) (lf 12550627467)) (node (lf 1499191) (lf 1022408385615937568) (lf 1499191) (lf 1499191)) (node (lf 17114587351) (lf 972867685371379732) (lf 17114587351) (lf 17114587351)) (lf 3244337)) (node (node (lf 1318945) (lf 9371900848231422787630) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 140754334236734) (lf 68723570860077) (lf 68723570860077)) (node (lf 1941731) (lf 6936768487716607623190) (lf 1941731) (lf 1941731)) (lf 3408241))) (node (node (node (lf 1384583) (lf 12214255621) (lf 1384583) (lf 1384583)) (node (lf 8560118009301034123428) (lf 139652607492186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1827015) (lf 8560172032700990390284) (lf 1827015) (lf 1827015)) (node (lf 17249001657) (lf 1153024869437767712) (lf 17249001657) (lf 17249001657))) (node (node (lf 84022336846697872777953286) (lf 1026938371710943318) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010555477762724118670) (lf 1044959917650018318) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798001593970114710) (lf 8560081961807954444302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260685) (lf 8191327243009885143088) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 6862972516317008347180) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 1022420480512458788) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859747) (lf 855785088431357972) (lf 1859747) (lf 1859747)) (lf 3473723)) (node (node (lf 12013887651) (lf 12080382004) (lf 12013887651) (lf 12013887651)) (node (lf 34638576148511) (lf 639588114242846732) (lf 34638576148511) (lf 34638576148511)) (node (lf 1941733) (lf 1153025968278323222) (lf 1941733) (lf 1941733)) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 1035914784774340638) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 117659958689846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196298414) (lf 7010438364923710062604) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1657386792662171696) (lf 1153011674895384602) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1206973497100812292) (lf 14228168788) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 90673421238059478307651620) (lf 8486484175180238897236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698569875) (lf 6124994650483552600078) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 7969786163542802956324) (lf 2056379) (lf 2056379))) (node (node (lf 5972893719) (lf 125353251962980) (lf 5972893719) (lf 5972893719)) (node (lf 3959873587) (lf 1022401787874983958) (lf 3959873587) (lf 3959873587)) (node (lf 137453853434066) (lf 792716001010696212) (lf 137453853434066) (lf 137453853434066)) (node (lf 3162395) (lf 8191327249606954909756) (lf 3162395) (lf 3162395))) (node (node (lf 52231030431759) (lf 8043735273822407524396) (lf 52231030431759) (lf 52231030431759)) (node (lf 12416622761) (lf 1022418282294476848) (lf 12416622761) (lf 12416622761)) (node (lf 108203214782563297027211302) (lf 1044957166320730132) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178841))) (node (node (node (lf 1597603) (lf 837765197128482862) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 12483166266) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953940565910847266820) (lf 1153009474932572172) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1859795) (lf 1153049058291286042) (lf 1859795) (lf 1859795))) (node (node (lf 11745353871) (lf 15435874309) (lf 11745353871) (lf 11745353871)) (node (lf 130304812884133) (lf 124803965157388) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295908548) (lf 8191048001141289992206) (lf 14295908548) (lf 14295908548)) (node (lf 141304358953183) (lf 6936768496512700645414) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 50031738707979) (lf 102265185058846) (lf 50031738707979) (lf 50031738707979)) (node (lf 33538661720085) (lf 1022407285701640218) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825364451415) (lf 792721498568917012) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 1153049061244076102) (lf 3260711) (lf 3260711))) (node (node (lf 122606218076303) (lf 102266258800686) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916399583387) (lf 140754334187576) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638257833) (lf 8191075027137100775446) (lf 15638257833) (lf 15638257833)) (lf 3424613))) (node (node (node (lf 1237127) (lf 954862085975212084) (lf 1237127) (lf 1237127)) (node (lf 7046832169) (lf 119861129461846) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 7231952416195958210572) (lf 4899528773) (lf 4899528773)) (node (lf 2089207) (lf 7969786161343779700768) (lf 2089207) (lf 2089207))) (node (node (lf 12013756563) (lf 981901276059746388) (lf 12013756563) (lf 12013756563)) (node (lf 97318524510351) (lf 124804099375118) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110881943) (lf 8560027918612425900046) (lf 122610110881943) (lf 122610110881943)) (node (lf 3416479) (lf 1153022671488221232) (lf 3416479) (lf 3416479))) (node (node (lf 102815008776331) (lf 981871586628550686) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638307581975) (lf 1022421579755667488) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144036915530088606) (lf 792724797103849492) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3522869)) (node (node (lf 1297089471455674392) (lf 1144009971320225838) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12685107381) (lf 1044959921273897028) (lf 12685107381) (lf 12685107381)) (node (lf 2056431) (lf 8191147084731138834454) (lf 2056431) (lf 2056431)) (lf 3539313))) (node (node (node (lf 92369178378372) (lf 954863185621057590) (lf 92369178378372) (lf 92369178378372)) (node (lf 3959808043) (lf 16912449632) (lf 3959808043) (lf 3959808043)) (node (lf 1826959) (lf 8560262104693537964044) (lf 1826959) (lf 1826959)) (node (lf 17248887001) (lf 8191210140623480274976) (lf 17248887001) (lf 17248887001))) (node (node (lf 100615985504407) (lf 1135024762902249558) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715618958) (lf 124804904730644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287332425) (lf 1153022669206519822) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 7231970454783723536440) (lf 3244303) (lf 3244303))) (node (node (lf 52229017165851) (lf 7822230229749414133804) (lf 52229017165851) (lf 52229017165851)) (node (lf 9076653869361651925158) (lf 1022435873675477028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076773038304280644) (lf 140749836845076) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 138550545711156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705567) (lf 6789041407241773760524) (lf 69823216705567) (lf 69823216705567)) (node (lf 1941677) (lf 1153029266813255702) (lf 1941677) (lf 1941677)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 810742494416699399) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 126456051843126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 8559964867118130970636) (lf 1597507) (lf 1597507)) (node (lf 974931) (lf 6936768489915630878746) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 14362402902) (lf 1155211) (lf 1155211)) (node (lf 103915728511147) (lf 117655261151318) (lf 103915728511147) (lf 103915728511147)) (node (lf 5704933397) (lf 7010438366023221690382) (lf 5704933397) (lf 5704933397)) (node (lf 140754468946156) (lf 7231952429390097743908) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 3825475609) (lf 138547525812336) (lf 3825475609) (lf 3825475609)) (node (lf 12148170915) (lf 1022413882503069718) (lf 12148170915) (lf 12148170915)) (node (lf 6510305365) (lf 972859988789870612) (lf 6510305365) (lf 6510305365)) (node (lf 3408159) (lf 1153030369009254462) (lf 3408159) (lf 3408159))) (node (node (lf 105014166282395) (lf 963864884700430380) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638710399003) (lf 1022439173015715888) (lf 34638710399003) (lf 34638710399003)) (node (lf 135805189808295) (lf 6493947550754970746902) (lf 135805189808295) (lf 135805189808295)) (lf 3342681))) (node (node (node (lf 172037) (lf 11678048302) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 9298140900131284402234) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369674949) (lf 7969732107153134878732) (lf 15369674949) (lf 15369674949)) (node (lf 8389566565) (lf 6936714450018637217824) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 917509) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488486564) (lf 1022407284762116108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775720983) (lf 6493974567954688507918) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358756543) (lf 8560118003799113007142) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10404369013426501148682) (lf 119857371365406) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 101716973740197) (lf 1022424877887946778) (lf 101716973740197) (lf 101716973740197)) (node (lf 12913153249393756520478) (lf 882793492458504212) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3391789)) (node (node (lf 122608365592727) (lf 117659421818926) (lf 122608365592727) (lf 122608365592727)) (node (lf 9224227824150620029098) (lf 1022435875286089788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 892971) (lf 6936714444521079078934) (lf 892971) (lf 892971)) (lf 3424615))) (node (node (node (lf 204817) (lf 98964972765236) (lf 204817) (lf 204817)) (node (lf 12416524455) (lf 14362214486) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 1153022669072302092) (lf 7047028805) (lf 7047028805)) (node (lf 17114783975) (lf 6936804522011184791584) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182836929063844724740) (lf 1026937272333533268) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015240155279) (lf 1022407284896333838) (lf 105015240155279) (lf 105015240155279)) (node (lf 118211661586583) (lf 1153012773601722382) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 1153024870511509552) (lf 3211529) (lf 3211529))) (node (node (lf 12684894363) (lf 1026907583170740254) (lf 12684894363) (lf 12684894363)) (node (lf 101717107957911) (lf 1022435873407041568) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288929) (lf 828759092217905172) (lf 6510288929) (lf 6510288929)) (lf 3178809)) (node (node (lf 10805829785) (lf 8486322028001467220020) (lf 10805829785) (lf 10805829785)) (node (lf 16980091067) (lf 1044959921408114758) (lf 16980091067) (lf 16980091067)) (node (lf 1126030764565872810) (lf 7231952421693516349462) (lf 1126030764565872810) (lf 1126030764565872810)) (lf 3473779))) (node (node (node (lf 1812062219) (lf 100064484393014) (lf 1812062219) (lf 1812062219)) (node (lf 11611234443) (lf 138553766936676) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 675618010907705358) (lf 1728595) (lf 1728595)) (node (lf 140753999036632) (lf 8560172043696106668064) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 118208171532435) (lf 1035947770123173978) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695672361) (lf 124805710135316) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691792317210304249880) (lf 8191210130727875624974) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178773) (lf 1153025970560024632) (lf 3178773) (lf 3178773))) (node (node (lf 34636831121423) (lf 9371765739143089799212) (lf 34636831121423) (lf 34636831121423)) (node (lf 9076653868811560468630) (lf 140754334023716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 130307766132901) (lf 140750105313300) (lf 130307766132901) (lf 130307766132901)) (lf 3260741)) (node (node (lf 88255274414894044227608580) (lf 963869282746941492) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 69823216607263) (lf 1152999579327774732) (lf 69823216607263) (lf 69823216607263)) (node (lf 7584210991) (lf 8560262110191096102934) (lf 7584210991) (lf 7584210991)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 11543085063) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 1144014369366736950) (lf 96218610196643) (lf 96218610196643)) (node (lf 14161584323) (lf 6051252709085342334988) (lf 14161584323) (lf 14161584323)) (node (lf 111830139851395718072385586) (lf 1153018271965249562) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81604190059559036492267526) (lf 14630838362) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915460059277) (lf 9298194958719975735382) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972254741) (lf 8191029986742780477454) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 7969840206738331500580) (lf 2089087) (lf 2089087))) (node (node (lf 12416393367) (lf 783713203023888414) (lf 12416393367) (lf 12416393367)) (node (lf 12282388627) (lf 1022424877619511318) (lf 12282388627) (lf 12282388627)) (node (lf 191321466421332) (lf 720660604922314772) (lf 191321466421332) (lf 191321466421332)) (node (lf 3277089) (lf 1153049060707205182) (lf 3277089) (lf 3277089))) (node (node (lf 122606352326807) (lf 9371927868729675431980) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178124558541550600218) (lf 1022420481854636088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870067985174806694) (lf 8559982887014198624278) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162463))) (node (node (node (lf 1351813) (lf 1026916381478387758) (lf 1351813) (lf 1351813)) (node (lf 2751782949) (lf 117661971955796) (lf 2751782949) (lf 2751782949)) (node (lf 12027736542807803314182) (lf 6789194529629104635916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564533) (lf 1153011675298037792) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 16912449541) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488437388) (lf 1022418279878557708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151174) (lf 7231844330904412749838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445881521099733975230) (lf 1153025969352065062) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12550660251) (lf 10604118046) (lf 12550660251) (lf 12550660251)) (node (lf 103366442524850) (lf 1044959918455324698) (lf 103366442524850) (lf 103366442524850)) (node (lf 122610245099679) (lf 792723697592205332) (lf 122610245099679) (lf 122610245099679)) (lf 3408175)) (node (node (lf 8191210140627843104918) (lf 11677859886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227823600260169882) (lf 1022424880303865918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811051) (lf 7010510428015306260502) (lf 811051) (lf 811051)) (lf 3391851))) (node (node (node (lf 598041) (lf 98964972896308) (lf 598041) (lf 598041)) (node (lf 15637749925) (lf 125358956118106) (lf 15637749925) (lf 15637749925)) (node (lf 1613965) (lf 1153024868095590412) (lf 1613965) (lf 1613965)) (node (lf 16577781943) (lf 8560118000500578123808) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981059645284720644) (lf 1135023663390621780) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 96218744414351) (lf 1022424877082640398) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 7231916388498450808846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326217) (lf 8560172052492199690288) (lf 3326217) (lf 3326217))) (node (node (lf 10738679948) (lf 8486529181489698734110) (lf 10738679948) (lf 10738679948)) (node (lf 101717107859607) (lf 140754333990944) (lf 101717107859607) (lf 101717107859607)) (node (lf 843875) (lf 972874282441244692) (lf 843875) (lf 843875)) (lf 3309881)) (node (node (lf 11476967587) (lf 8412553066105004310580) (lf 11476967587) (lf 11476967587)) (node (lf 16980091053) (lf 140752723837016) (lf 16980091053) (lf 16980091053)) (node (lf 8389501029) (lf 8191201127926667378710) (lf 8389501029) (lf 8389501029)) (lf 3449251))) (node (node (node (lf 10403029131) (lf 1135007170716205110) (lf 10403029131) (lf 10403029131)) (node (lf 12550758563) (lf 139653412798566) (lf 12550758563) (lf 12550758563)) (node (lf 14430150867) (lf 792711602964168718) (lf 14430150867) (lf 14430150867)) (node (lf 140753059381432) (lf 1153040262600785952) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 7895918115861830975622) (lf 125353251864672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318457409704) (lf 124807723646996) (lf 97318457409704) (lf 97318457409704)) (node (lf 119311374647448) (lf 8560181040999756775438) (lf 119311374647448) (lf 119311374647448)) (node (lf 3293461) (lf 1153040264211398712) (lf 3293461) (lf 3293461))) (node (node (lf 34636696870935) (lf 117659287601196) (lf 34636696870935) (lf 34636696870935)) (node (lf 11511025036863824265240) (lf 1022421580158320678) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1062977070778040484) (lf 140750239547412) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227975)) (node (node (lf 125905692565667) (lf 9298140896832749518900) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911243935) (lf 828739301008375820) (lf 105015911243935) (lf 105015911243935)) (node (lf 17114718439) (lf 1153049058022850582) (lf 17114718439) (lf 17114718439)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p32063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eec3f947618a5e1a92369c6d30ec13fd63408ff50d25419e24f9066a1330c9431a50978d0e09bc1f2839aa12b1ffc7f950938f5e1f7c39c47d58fbe11dc3ea4f799ef2187a848c03f211f0c4c1c48340a11b07b45b3508b847e2e22832c06320ca024a844c06b05fd035606a8fb491f723ec843c481095d421627c84dc8f631f343d85083973a2ddc1448acc8dd701143f086eb01414206497907f87ea282283ec3e91255162e2fc858a8db31f7436c8062a0f724741f6892ea08b018c82281eea0f318dc2ef855d06820cfc0f583c10ae21a4c83bc7af0fbe1faa83ac11f00dd41ce1688234a0e3132c26881c2a0df411c836867a8e071f84381506d824601ba3e9c7e90fa6187a835d06b12f20f144b6506b878e0f244ee46db8db6018a828d0510e0d419e83380d920d31e4437cc7e30df1419e22a84f6a0cb412436b47938f261f74831c71d03a9418606080e8a0bf297482ec51b14851b8e09080fc826f04dc371505b889a11d23a9c7df0ea5416631f90578fbe1f563ea861ea0ab1f743c950538fc21baa828c7dd0e39413e17582e9209b02bc208504b8c8617e427184e10a4210ec35687b70b1541263f186e2a08f04940374815878e0f1440a50458e421b5a36dc6db01b21f0c37e504389ee3ec60318fb10f291c8e3ee8722a083084c1b9503f824e01ba81ec26d078e0e7a34ec6890d391e6e1cf879b0a1540ee1bb836f0192047c07f50398d1a181436086250a1d144e81185130bae123c2468277206f09cc0185035827e3d2e1e98f4a9fdf1a2c3038fee8f371da43b7879aa0671a1c1f487a6a043193481046978d121a5a3c5c7df0f1540c6240850ea05f1dbc3b447b98f9a1ee27e0c68707d23f02816c687061e0f9c1cd47f38fe61d84353c6830d4e18641cd502b9ee61f92814c60d05e60ba2813c28d1881409632185f90d49408e3178512a04303941a9501f886200c280ec4810a25406e3478f3f1e811c3e3f0870ea0331c7c80bcfb100c53cfe347827f05023cfa80ac71d0eb71f743ad475f8f421d7a809c47d09811f062fa86a48b871f042e150118cb21aea3f3c68f02961442367c6cf0fcd1b4e36987e50d25403e13d85d6a01b1a3c13d84010c0e1b0431383be9ffb04fc7fe50098bde4022805c27507a6402604d82ba8d571a0c355500788963cea3d3c6470d511b4636887a69f67018c7d98382a00b032408250038bea191c352500187a60c0a7ffc4eb09813ff6347831b07f60ee27fdc483090a00c27fcc68f08061b027f1c68f02a23f8a272c66101f60dda10fc21f05e1137e272862509bd3fde2fe86830c8e0fcc3534ff59f923fce34186430bf21a9a2c7c55f0b1d3fc62b18601089619742cf4fef88021af27f6c4070d793fae12c82530afd3fa62b1856704691ef636987bd0b851efe2e182cb0f7e1fa439f4fdb8d1e3f6a7f3c7e90f310f561ea85ed056d1ede3db87f89fcb15942b380309fc7121c29f85149fc31f9c3f487c69fbf3d0c3e24fdd8bde3e4a7edc3d70d393f662fa8fd78d061a9a7eac5e70bad3f4e2b085e50afd3ef63478fbc9fa302bc13d83ff05d93f3e13d82ec9f9b15842f48f929f97026c15c4fc99f761fca7e3c63309cd1d063a087b78fbe1eda7e2c26b05ea0b2a7a2cf450b853f0e04d82bc9f830c3c1cd4fbf84de0c3c1d144bf88f212fa352c6830d493ef609f83be9f771fd43f247438f9a1d0a7dcc2330c0608da7dbc0510466180c3bd4fb58702018c7d9c75d1f631f0c36d4591863e18d4066837085ab01442c882d504693ebe01f825303ba08327d6c35b07253eae37c81378fc61c6a09ac137001204d27d4c0b903953e9e18a83b69f4b0c4c1b84f3b8cbe3cea7d1c6270c661372266c4c5099a18d27d0cfa11c9209447294fa1849a093c72f4f9f81a2129c28684909f0b164c7c245958ac616542eb4f9d83ba082a7cdce6b08a639c27ccc25504a60ada73cc5e70b6539d673a8e79089e39da73ac45308ae39d27cbc2dd076a3e560f182829f271a3c13a85d69f2318042eb4e319c62391c11f8e3c9c6309141258e309f0b01447c24f8f849e092c7194f8d80a2095c0374f8b849a0df27c4c1591a653e1e13885ef0bad3e1611b802f08993e0e029806e9f030a9c1834f7f82ae0d0a7bec15b06851c863f187208ef7094c3bd4001801600040f785e103e5307609181d88ef701440ee82368ec7056c0ab8c1c8e2f1f843bd4191874606443b187e90e2d3dee341864707ea1ab27bcc7d50fbe1d927bbc47909d612fa7bac60908e93dce3fa87609ee31a0c187864707463d5c3534f6f81f6071279ecf3d0a293db622280309ed71a0c1f685fd04de1aac7ab839e9e9f157431f85e11e9d3da618a83428afb15842be4f678e0e1f743774f658cc218d27b1c68d0a253d263468f488f4b3d0c3d24f61886600c27afc68d090e14ec2874f5d8d1a121c29d85149eb7158421b85849eb318ec2f183c90d253d4e3418f589e9b1a0c7a986d30fca3d343b186cf0fee3d6635486ab0c2216d43494f4d873a184c7a64f578fee3d563f487629ea71a0c3b087f3073a18643544f51861a0e6a7a7c1ed0ae93d361cf85b70d253d2e13a83ba9e93121c28a4f478b861fdc7a2c7e90f7d3d0e3fa87f29e83144c31983bc9e7f144c79ec48d091e00c279dc5630c0608c42cf4f398cb61b0279bc06d060d) (ReplayFast.packedGroup 6 0x40640e547878f0e130288cc0e50c9a3ffe23c8ffea02703948095117861e0e7288ac1210205444e12b8238a22311fc255510f886212a2886c09b02c9442e18a833ea1b30f4c86c4d039bea05c46815109855e175a883c11d01f944162f48584a037052c80d510384da0f0c1d051018bda43fe1ef869ca1fb18242eb50fb84ea3e9a87cc27f05023fea80fc651203d43de2d69078a1eb190482b501f8b5a16642ce85c50c063fae7f5901f046543ce7e48692a1e3180c2cc50ef83c2082280fc1dd0afd1e3618b901f095d1e1e3c68786a1db11fc25450eb8efa1dcc21550e984b208ca873c4290ef2018a73dce7f1cf612e46d950e58d060fbc18686ad21c71f4c3fb50e18bca15f286fc08301614376064811f01f9436e13285b2a1b309d41de50d784c20e4a86ac6d70e62085a869c2ed05de09e411b50d184f60eda861c5b30ced42e62408437095142b6303864f0d7541e62f384370af941ce2f28696a0cb181480850618bd61a5a82dccc702e6328a825c24d1f6940f613185b2a077032407e4fed890e143a7e2c26f07453f0e3278fbf8c0a1aea760cec10b123ca27a2c41d08991ed67a287b49f5b1a0c8254f9f806a41927c4c68120f1144e34685128f371a1c3cd41918d0e06427b8c04d21a13d462b090b89e83007482d4f3d9c0a40ea3fac68d1e791fa63478f408fc70fa47b847e18abe430a3efc68d21591f763458fec8fb71a1c7a847d9808e41822c5c55f0b151f5e02890728fa3098483647cd8d0e40f23e5c11f1f591f0e2fb8fc48f5f17bc7e1421f84f2087a3d6c3e51f7d1e9e34187a68f5305547c447a3898a3e7a1cfc687073d15be2ae856e81af00dc06b41f5807207d20f8c03903e107ce01c81f283df00e40f7442b807610aa214c03b085110b601d842c812300d4048408d806a0232047c035011d024e01a809281d7011c07540e9808e03a2076c04701d9039e02380e681b700dc06d409f808a027a051c0450145028602280a0814f011405340a5808a029210cc0490431086e024821a842f012410b40df806e037a217c03b085d07de01c81f6843b012410e40dd806e037206cc03701b110fe025843e8883012c220443d809610f2221c04b08851aa634186a88b1b157c2c647378fd21cda3c0c7e90f591b763fa86dc8eef1f0c3bb472f8f861cba392c7c30e491b9e3e186e68e931f0c3a446f18f861bc23bfc7c30f011b2e3ee86ca8eeb1f743ba472d8fba1cb2383c7dd0e0d1bee3ee86fa8edf1f743bf47558ede1d523a7c76f0e9d1cf63b7873c8f1b1ea43c645c38f9a170a3d0c7cd0f951d363ef874c8f3f1f7c3d7476d8eda1e8a3bcc76d0ef11e5e3b687968f0b1db43c2474b8f421d2a398c7a10e611c9e3d087268d931f8c364479d8fc61e723b9c7e30ee51c463f187108d8f1f8436347998fc21e7a394c7e10e51187e3ed861e8f0f1f6430f46df8fae187a36ec7d10c3d116e3c3845a80c71b7c03146d78dba018a36ac6d700c51b3636a806280271b3400946cb8d96004a364c6c90025187629983ef025a0e7430e8683073e170430c85bd0d5a1fdc3f487990a150e6e343839a87471a1c1d1439d8d0e0e721d0c68707411ab634186ac8a171a1428545718aba15c22b9c55d0ae515d62ae85748dc7013c371500b8bde402a7a5c68f1e9540d63479034a073150481c50118d16404216ac25505a93ede1298fb69f7301447dc4feb8ac23faa1eac27507a93f463048fd0a00b013c8024fa78d1e3e9a7cec2531f393e5e0438f969f0b09647c2423380a208ca11ac051046908de02882368477014411d444d80a6113235fc68b0d7d1af634586bc8d771a2c35d46c18d161b0279cc68b1e7108e60288238841700fc10545118d1a14421dfc68f077d145634685148a1f1a3428750318d1a40c234dc6890d3507a62b381e888471594211459f8ac6167a07fc04f01fd04060278100820b013c0824103809e040a058c04d016103f602780fc8aff15842bf45838ac2160a2cec5630b39166e2b1859a8b33158c2cc4209807e0822108c03f0421083601f820c841f00fc1074439808210e21dbc68f076d0ee634783b887771a3c1dd43bd8d1e0ef27acc6811eb116062b085808b0b15842c246998d121a6251bc681146d4076346901ca12b00fc84a50238d1a408a7f4c0511fd130ee145828718751b1e3638012a1a302c404285d69c5f34240b58e2ea19f2a044e082f5131543362268565084218d2865c63501a64312864c5d3050209fc31a90c78912122c01850c58ba64312833c1150076419a862c0891fc906de1b781b706e5430e2fc858ca183188c33b50bf809a01441754a378d0a1a1c51b50bd8bc207b414750bb80a6137a85cc5670ba6083415c4a9f8c86191454f50ab99f20b1475f438d871a42aa079c0f3215d416e014905aa16f02ac04450b58242047c33d50b38cee19e4858c127072542be27d84dea15b120431a50ab871601ba84ac06700420832702c04f00a20dda65fccbf1b5605f470240ef8caa0e3407783708ed31da43b790948da71a0436950a99e861eaa852c55f0bf6192c85250a784de428e1f690a2a14b08542c650a38bfa1fce34087f2a143044c7da509f8c6e177c349c6810d253fbe3278fee8e771f3439d509d9d4a35dc1968ef2a1370f3c7b4c03f1ed13d461378f509f770a5c2eb47f38d26)) (q (ReplayFast.packedGroup 6 0x197c30182310b3538e62f6869c9a6b11842eb4375849200e4023810d202d0db61ba862706d9309608a80c1097203aa43fc75f06fd21e6328863490df129c31a458b821203040c580d916a20282011c0231c96162c4378e6908ae113c7388e6b04c63e0c01e846908d611942e58e790bde164c178830090df01040118e4b0b163094131806f009e01346d48cbd10de124c8e78d3490df014472191af1cda013c6d4858b08ba13fc329866f0d2e19d41ba8e59069a21bc028804f06f20d341ba88790a3a21fa612c0410046392c2c58f9b00a61074037825b08ba30942bf8438984b3e6c0118e4b0082162c029806f04b638e41308e59234e309402f805b092634d419680df0dfa1b9c0478073238d46ae3dc86de8047008c61291ab234f39c422b845f1cd12d4637d86ee804746bc736858b1a6a008c8d58f9b09fe471c02d8073234e46bc736805f0966132c2688e6f1b5203040c580e88b4b15e421c4023804638e401f858b0b4a007c5a8825f00dd46ce067863496a3169405f84931ce23e6c22b8e6908d646cc65e45a58926008c71c8b511f36169412991c71c8639c422b8e691f3634d42c5805f00b601cc8e282c51e8a18042cd80a30cbe1bbc08086fb1b52472606080d88b4b16947cd51c5a35e39b402f84b3099613447378da9018247125a8c0231c72097c2498d35235e39b402f8061169e2d448e48e6b089e39a425385790cd218d40f0820d064e0cdc06f8e5923af1bfc3af8382a393008c71c825f0b4b162c01f8f828437078410640239a6a086c144858b0046076c8de8e4300a2096482684a11cd1008e8e4821b0512162c2d28727065a396413284a11cd2008c826472780be016c03081ef0e4e1bfc37491cb81ae0024046402380b601840268023197a10e403985692395473e06091b2a393124c2d251bd80be016c005800f2379169610d8289235e39b402f85a50dfa473a2d2c05b0dce024a10dc28900b639c47cd91d704361b94049421ba35e39b422b8e691a6a124c020858b00be018437d872d01b2037c05f8009001e030419691c91b5239642d284d11f1a040472183470435475e7cd8e7108ae39a420e81eb23ab10e48e9c5e70afd474625984fea39f037c19686751cb1472602d80612392003c8e551cd8e4e1ba28e5c1f10e461b9404651aba35e46ac73651c980be016c2498d35237b02348b380d8a373030c06c51af88a239ac02984551cd21164738858b00b611ac65e845f184a4134039825904be098c7218e391c960b1414491af12b346d4046458ba37239b422884551cd639a420e858b12b246de255843892b346e473684511cd62564233846b089639bc65e8551236e36a40e1818b096e252a8dbd1b91cda114473584591ce225642c98e4308aa39a42bc8e3903b615a408f8e591a6a0cb424e91bc92b3162c8dc8e6d08aa39a42288e6b083a01940348b4f16a23d14233846908be11742eb86530c6a13840f380cb0062021c0af458ba36e36a431291b91cda1144735845908ce11ac2348e6f0d8232f40e184b70aa2062c4ae894b0896162c4ac51c788d632f28dbc6250c6646e473684551cd2114473584591ce2016c08f84d7019a3d142c9846b06de32f40828167236d47160c591c38fb2470638291bf8df203628dec05f00c207cc06f87270dfd46e60908da9235646e28ddc34d03b6086a8dcc05b1ce23e6c22b846708d639a47378cbd031646de22f8c25235b01cc8d651b5a0921bb28d9cd3500be016c22f8c2500e603648b3808ea363035c8b880e8a35f01cc05151ad814246968d286eca35719bc73951a9818e04cc07487070e25469e38291a5a092023a8d1c075011a04cc38786e08d4f18c431183728c371a1c30a85c30ece1fec35346158c2a186c8d0cfd7233f3d5c1cd519d8a8614527b6d0c7230a137407b8f6ca337096c1065199867e0d0c8cbc25d0415465632a836ea32705c40859191018e1bbc38380e8a09b01040374aa3a0d627bc4c583c314612a46826840e951f29f45518a910a322a3a551c51d0a362a8a83bc48709c12a86294852f154115be83b856e8c3318641cd519180ee02828c7c037007600e46a2518d97a62e142c48bdca317127406c518986b6040a8c3c5e30c721a4a3b6c76d0e19461686384e08b17190c7f987b70b15460e0698030a303076c0f7517f8546082a8bec2d705fd45ee1ac82d1222545e6347831b1ec9459618d9164a2ef047408151758c0208bc2cf517381ae45c637c8704a2df17f4356516d82fa32f2891c30b224545ae18d8370a27709ec89d51698496405a8b3c6e70df945961fc916384f60efa8b0d0c9076d451e32a9146a2bf08c41bb515d819203fa8adc3892295456613a83d3076d455e1f78a2ea2ab0c6c31a51538c0219742258598a2a307b431f85708b8317041d1514d87ee45328a7c3c50fb545362fe86aaa2970c4c19f47dd8cb6181c3ee5149863a08d28a3c3890cf5451605c8092a28704b41d0514183da0cc289fc60708021b0289ec207068544ee1e78fa6a2430f3c890513984b60c1289bc3ad0c69408610a9020a26b1d5430f51338eb60e0a898d0c9077944be32e8634a25b179c2be512b8c9e1afa894c07d0061449e328859ea24b081c1a251238abe192c82b5121862a0ee251ec3e71479447e2d0859aa23b041480280cb0771446e36e87e4a033) (ReplayFast.packedGroup 6 0x340475321809639aa98fc017003e01ba98ec1e106494c6e00a801d00dd0cde19b8634a61306ac98451cba092472a98cd20325bd4c5e329865108994c56025841921cd4c4e0308289237a07c439187250dca1bf4046800901b14c4619b820ca61f05d4946530d9e8a4c2e300859aa37304448dc40818102175a984c4cf25f54c1e09084cf09fd4c16164809ea4b7094c92d53038e3a072a980c17d058a027a97fc17d23211b6e01b86da887f10642c4843ea5fb06b486f52fb8242457297cc03d00dd4bde23885d6a5eb113c20c843d08521dcc3be52f38c0a1b02978c609255d4bbe2a3913ea0cb151c8324e3987b638e2976c5430a1d4bae16782db0bad4ba606192e7894247ca972c1ab22b9473625c80e8a30302448e69180a5c7030c19680d6a5c300bc2238234a56b090c95a52df8242133c07f46d7809221fc36b52dd8072043c023845922d141a606c906909e14b6e26a80cd01fd4b6606486e283e708fc0ed81f2a5af11fc27c84aca5ab0424060818123854b4e0e68fab01b14b4603b809ea59f2bdc2c48b00a59b29a42d18a6aa597020c7f25193816a464a964c38924dd4b1e02780510d4d42068408a33143a0f9c4a15081a1020fa41f7892aa58b013c0648fe5027a03f2961c3ef12454b069518b65173e0cbc57d52bf95e204545ab4f999f3208da95ec32b0226035a95dc1092573030407352b78c4618c40d0819b06ed4ad61a4837ca543034c7f2508ba542422c5b941ef801e07ba959c32f23014ac608c811116054abe03e80b0a55b00fc01e82bca55702e4954c07501194a9e2b0856723354a9619789f2a5474a8c57e832915e94a8e195832d16cd4a86125824516c14a7e01d803916d541160ed9044a3971be48e5529d806e00ec57f529b85ae0c1294cc049008a2b625ccd299173209045c45299849e09145bc52978e1203a294acb0109722bb2833c0c320cd4a4e5c48b99058a2b9a09bc13703994a4638c870301cd49be2b0856724dd4a3e2b58b52a51b042c074528b8096011c59052898c4618bc271846709c14a1e25089f2a50b188c31885630ace08dc11a840706e14a0e2b0856704be0832940cb53093e2d5a93fc5630aca132c226527da092023293dc34d162149e65b98b07065a2ea23bcc0630ef210ba3b4c3ed0ed21f6a93bcb650ad62e8293ac5610ac6241448085a3120d3e1636c8f84a4e7049c037826104ba0ae2938c6230c62158c2b3806d024e08d41b9526f84ba0832936cb4b168a0cb4578526b8ac2158c934c06d0b65499e0a4814500614996302854d1e71135e02384d719453ec67d884f0a4c717142e582eca4c30794192525d9f5e496c66bc5e90af919fe09084d10201165e20e843889af012466b804b1a022bac57484d70242134433f8101005a480c2cb844c8cff013c1b5836506be19e42c990cc89af012466b804b1a022bac574867f09ae136c31a836503ca497411b82590ced4976025844b1a0119fe0248cd70096340492e867e9f0b1c740e9467f8092335c0258d0124c63e14930811f0cfd498e1b5835f0cf549860808f85005619fc92fc257046d49762c985970ced496e0ee82089d5f0b24757459d84aa098c2ce5259841a3ebc12f859aa4af0c8413f83b6a1d3167c8748598a4ab161412f857ca4a7179c21985849d4317bc15e4c5d98ba3a841448ed4a4a3199c31a524f809e01340e2524ba4960ef2926c6330a29492e13f82810fe949261fe8f38a48f191c7eb52458ac6197492052438de21c52920c47f0c6948fe32a8370a47b43cc352523b823a03fa79fc6330a1a3cfc1df52398c0a15347fc52378d86418291ac7ed0f42182a3b0c6450ec1418e36c9062a2ab19548aa52338b42182a7c8c5631f2145563479154a4633d0c812522fa05e1ffc7eb474581760bec04690490e8948b67eb85bd073548ae18d83b6a4531e7c2b847bd8f7a1cd2913c5c30dbd489612f8210a44716b433e52218d16196c90fc3130c694876136839aa437149481252198b420bcc306521783ba08ca90ac437095d1e063c087c6a42704940ec521186320cfa907c5e70afa16c40374fdf857e0aec0fe827700613e9624084aa934319541c48fa4933b18ec1e286928f773f7c3524755829640721a9d0a5042a1eec3aa83529327483c09080ff0dc613241b1920c932303fc2048100931f26444ce898f0a32264a4cec5170a3a26724c8c9911336146c4d0520f81960334906c6690c6947d60be91ac81b7017c030837f23ea036a905c2c9042d482619681eea40f3e4422652058202480e06680cb0c6948063048f868deb10f43c286f4a3ff048426880fea24f449c2d951fd862e0c741c951fb864209fc1de51f981ae47de1be91f58ebe1bfa8f9c44f083203643808428a3e3162410c51ef8bd215fa8f6c0b9006a044406f86fd0dce405c8f5c003011d1cce2c4821908861e1439951e99faa10e28f3c7030e52039c10b8167058202c28f2c0b9006a011c06086daa3c7048c826405d80c2017402c879309e147863c2870ca3bf0cb424f84ad068227ca8eec5ff0d813b067608f32a3b701b418251d981ce003c10b51cf8c0a175a8e3c30504c2098c33f51c5890246be0a08514a34f189425551a383023f1e28191a28e031de4380442b8b4610aa7cdc0770dd539ae22986d89cd30c4c8ca4e598cc203ec7e384e49c87))) (q (q (ReplayFast.packedGroup 6 0x509e32a83890cf950961bc867ca84700f40af537588aa4dd2a10c27b283f0ffc1dd541d8ca21662a0dc6270cf9506602880530b3d1cbe39787088f8708543e15417879e406a09bc075017204da8b9d17301cd505606180d6a8273eac0e647418abe1d02a08c02d005e4262a07c27d04f200c2a06c40522bd502e2438634a81300bc21993d2a80f0c7c01854058bd64eea3c0c7810c15500e0a08510a23f095c17347418c92415a165c2cb0e8216323a1c7430f420b2c3068213223d50062ff86570b354ffe07083729d033a04662818b1b614ff613c822d03d14f569ea8152a7f700fc01e82b49e73181c2038f38a76705e466e4e5d805a054a6efc0d102a537667288e010302368a6d3c26105fd07f60fe82bc998336b40c58cc0997732ec6d3818b1cc933c60649376992b33c46ef8179192933c60ba817119e132e66ec8e5d1b4a062c65c4dd9a76637640bc8c929a73343469c818b18f54fe66158beb0316302287dc3cd21f54fde0bc8c90a7eb09ec1dd53f38c4a1452231c4630bad458e20091628ea3157c32582150ea14fc632984e0a7df1b743d553ed8b5a4fae328859a9ec3179c2be8f610afd43461fc90d0a7d3048496d53e78b5a474a9f2c053089200c29f1c25704694f867ce82e904b60c1a9efc60905d14f7609080fea2bf197c8af53db8c0608b40f492250b354f6618382eca7af013c02681c29f473e8c37184e68523177414853d5805212427b0c2011ec14f4e2c2925504114f4609f9164a79f0c6c1fd83bea79b09ec1ff83bea7971ec43d08571050e183290cc60305d248642cd53c98b421832925c1512495445e187812d08fa3de488b53c7a78a499c28853c5891a143a9e1c09b278317bc232502d862a4362814c693205640b23cdc26b2179185e3018e430462168481445bb8a6604b435586a90b7a16ec30b879aa33717bc750919b05751ef617a826b0f7a0a423f8c3c904d60bd47ac90bd0e7a1fc2879d0f31fad453e4ce902b229d4d9e2d190a4a43b0c341e1921c90f3158c43c4f6d8a923db2898c68f2261458634791609f5b157c7d64f478d063d1a834c5db20d14cbe085932e89e704542795315889e4c528c0c23f23014b4e08892d2a3f3044c8fc473388a61cca864c68f2191433602990cca45f191c917420787b2081a177c17d05dd4c8e05c9322a6a3154c9a8530180ee4c028fac10b26cd479605991f48c2b042c8f243538c960d4a2dcc5b90c293d462e38f50a76f0c3c9db53b58bfe4ed2923c5f5248d4e9e08993a6a72b013c9ca52e382264b8a21fc457087d4efe2b0921ea39b043c8e652b3847e4aca9dec11101b1478e13291e2a3e309148f85209849248229ddc3dd0d394e2e1e8938aa6230974988535b84b24d6a977c65925dd43fe2f290fea4e304849384e69871239a28bac65f22e945fe12d917ea313047c8c447e18c861f823ecc1090fb11f5e12a87d68f5b1a1c3d647a3883e1e8a7c0c2611f01485e129921689af011426b5265881249928eec65723b93ede0ee8fb69f3b00fc7ce53b98c1202bc178522f87d248bc7e053b784da0fa41cd53b58cae43a27a3c55f1e8e3fca9d9c17102ea33aa9ccc319273141a68799246a06f045483445138136158428984650bae05140a48433206d075e0eb806ea4a73dcc1cd4207840e1ebc929827704e600c418c83428b6b16d42db91a0a763197c2cf503f84c240fa151c25b05460c1a3a8c7d30ea20d429d7c5eb0d394eb62be820a83e309142b581db03e1137e2a484de85cb09f417285d6a317030c08a918a8237046c36c477580761dd436c93ab800e10a29d4c5d108e946f68de8726a74f0cb406f53a582d64b422d2c25f0af2017c37c93a5050a48941058327005e169406f53a5a092016c04953a38b8a174415b531380be016c98953a18e921c7a9cfc1e705054e76131806ea737021c2eb5399862e00c29cbc6eb03994e5608e806ea727181c20586bc9f2743647c99391828e050c7f2535f8c4a19ea177d2ff018e4d7a173c2ef0ba20b9a9c7c5ad1c854e362f2869ca7173e9c2e5869ca7131ffc35553878fda1ec42ba50d1863643429c2c5650ac210e29c1c7c10f4a15629c0c4870a7a143a9bfc5db13394df67b181990a1d4dee29f8feca6f304cc38786f6a573030495c51c9821247229bbc11f06b603f29bad0170f2a13d2544c56b15114dce05882c10e6546ce985844c81a303448d9537180e64dc27adc5e71eb54dc6059808ea6df140c099536d853a175a9b5c1db042d4da67cd8718826f04dc047536782d207329b2c49323a14d8e1968382857f475c06b42b5856a172c15f5361824a4c7a8f0d1e108814d7e7b380e6a5f3049497c535d8af212ba279c4f3237e1e429adc593046d4d6620c843c8b4b124c2d253578412335c1065291a522072a9aad33901ad4d4e03a808ea6a304440ba932ea69f19642a392f2a69b140c4a7534b84ca01ba9a4c3810e171d7c38552b98212470495c51ad816646b29a3c25707254d160c9915ca68706640ec534180e602cc050533fa40603fa99ec1cb202a0e0299dc0d926731be438d81caa66f090c1c05335824e3e32999c36306d218d2998c71b03a94cbe06092d2a65b106425e843c86bb0d741aa8634a657097c7c146eb8dd61c62991d0490ee64c8a994c65b0d7d4c9e2408514a64b12f496a53238852) (ReplayFast.packedGroup 6 0x16b47f554c58b5a5312aa2c6550fbd12d625a84b91bf9223e447889100dd4e5e0399396aa87043c8d455418b9644ba0c8c30f032154fe08f92e48aeb1fdc7aa87f90e9a1fec39d87b10bc209b418683c30c7e07b48a88fc1051e0cc4a8883330aea115c12790a0aa7b415427b553b8bfa1842a9cc36f03520dcaa9bc48129851f8630284748f6f3fcc3db87e08d5b191429a86ac8c27184c34945b988f219142dc55358c861ab2a99c6250a1a1aea814c5e32051074632581d0a1eb11ec87a5531812e1192369c6d30741467e2ba879f0fd6427a80ad01503a93f5e3f687f38f624542308c7f30c22184c8cf46119fae18443f9552f87d2491aa96c3dd067954ae2ed8692aa53097c1055527864209fc1df55259bc205c467a552388661192a90c435095d547e03f8030a8171a34a05551d805e10e2a8dc03f0681531632b85ff298a166a784d02b296135ce6b984a11e1133be6778ddd02e2398211fc049047d54662f78fca8f9b0f1c3e6902b213d545e0ef8282aa2b3b842b58e9485ff0b4c17f551387da0fcc5045511852602ec147550f822e075480a837ca29b14b48a6550d9f921aaa2dac3c70b69542e1f686aa8c330fbc1cf45bd8d561aa42de86189ef31a0c1878f791f8154262fa86aa8f0f11e42758786a05309b41e390288f0f1a1c18780e50c9a1e1a0c8c0e50321541e8ed81d89f7f15347df550582224d52874c44721d1540e32385b4a8db51b48c3458f809601242c75501888a139aa7fc2130b1d53f62fa85350c8a1a92a7dc6530cf953e621893c2a9ef11b42eb4ddfa736377aa7ad167239153ce0418152a9e3341c0b88dfca9df193c3618fbea9db15347e154eb8a5253a632287c0a9cf102499451858b42454272cc279293d13960f18372844b03ec33085490c1202bc2028f6f038613941158225208e461427080870c660bb43e8837089cb10142a48e5909ca4ee4222827d280d539623f84f909c1411632786c0847f08fc82251d98e0e1cb48ec54e380e6027aa70c10301fa194c90154df8082013481f54dd899218d2852c13f27991ed63da90a4a9b7085453f541f84f604fca0f5433a2b250cc86c54d9879e442a87ec27b21f9535e24092eca9ab10dc25854d39f56037aa68c0c10db5533e7e9925b0b3553364c681ed13e1532e1e289f08b770fbc2dd54098bce5022a64c1a324254c0605b93008ea71a343a9458f8c86163a35fc6590d7d38162e98e04a2a317848a851e3809a478a988c1e126211fa61eb814b0fd1477e1bc91dea6e709149b946d780721b5a84bc1110db5074618781d1212d531e1f2891ca883195ca204df58d6e37d2a62d21723a5530e2a0850ea983078c11d54bf8bfe195c90b859aa97b0f7434d543f8bca50faa5dcf550f5952e60578f74a96f17cc30554b58eca0e82a57c077295d52ce4f689a505ea25b284bc30f212d46c606091b0a96309bc1cd549b8cba526a7f3ca430a4a2902285cf551fce142aa57c17d235152b605781baa95717d430553a185161d122e0d3a10395142e2e0850aa9531a1c13685dd0b85529e21284aea93b1824a4e54a3a94627baa52c4590db116ee30e8f570b75528e1ec898aa93b02bc175549b8896139a152c26d054916d618783e90b6a1a4ca4d949ca94309c417542a58bea48ba14ac295054a175a8d5c55f235642921d1c3090745527e34690fca93b16d4879549b8fca16f47b98fc0a93305c467747538ac61d4aa29c719039d4fce2a093f328a5525e2fa9068a86b04148029434a92b4f942cf5493888a108a897c041007a11923a9c487225d0d46136922e83a308543b2875306a1073e0e7805703a152469018104a43309e490c548f8ff2125482b548da092024aa45c26d078e461c815839aa91317d43b054879f3a0dca849d093217950b632f942ca90b0c34199548387de48728d0c3ed0bfa09bc8d052278d06157c2fc9226a9033dcc3d5547f8cb651da365c5d10575116e365845aa8fb08ac1b7547b828251baa3cc4330845163e2fc858ea1470f1c13685e32145252e297894aa8b7516c1a05187878e461a88dc30d22362672a3bc6050d7951d60b0816500fe054aa39c3eb229d501e18e94068edb1db429b54718cb218d2a37c5430a2114fe29f8f48a8db40ac3e6546b867218d2a34c1d92845519e01f8342a8cb150497954638896197430090e89e8f17e47a354619c9637240b88cdca8bf0efc31386c08f7f157c2fd82150f7d51760ab81c2a8b7081410082349edf10147b7522d815e0b9a7fec535152516e634185b88c3f0f5c7fe45bf86121a741e0839a8b7316e430f9057205e1fe491645b98b7e16e2a2cccf502f2399aa2bcf111e16127c6bb42ff84aa0bfa807c68b0c0e403aa2ac5411e713e1e34586071f0d514e2a08fbe8d7f152c35f54519e2633d40c58de0a89f1514a01540f9ec6408c246848f281e175aa26c1bb0d6e06f2924c605249145ce060810922e5512e20594498a9a4bcaa23d3e521d1130607084c0a88b071c0af544384e21ebaa20c5ff0b3150de32c86070a9650daa1fc041007e1612a1ec1c702b950ee2019034a873181ca1bc40b0d8150d62478f62891703e424580d29c0b188c18d83fb279e053c702814d1fc950ce09f8414a86304fc890542f880a185aa16c6010b3150ae31c8681285311e43a054258b42509290cc22d2431)) (q (ReplayFast.packedGroup 6 0x1d5c38187292306003c073817502e24dfe5e6846f15bd4a8e8668bc8a307090c1a682169fc304f47f24fcb94be07b44c045c1822e02f42e082fa9f7b2ea45b9832917713e6605a80bd15b52e7e455915110392aa6311955d0cf1218e8c1816902d62b421dec3bd07c64f8455489c3173e218c2e98631118e250c1f3959114652e7e2e685d31f252aa69f092a3077a0f8cab285cd0ba6270c5cf8aa91f27013402882f0973f17342e985630ef64a9c1744aa995524a8c7c98863077a55942e985610b8e158c2b38b9f06923ef45b38b7d1f32560a7ded2a31f7a28cc55485d30b8e0f847e58aa9150a158453c85df25463f844f84b9f95522a142b08a790bbe4a8c7c989f11f7a28ccac28b9f07c255cc7f0c2f315064dfc7f094329f7b0ef41f185d30c623ef29f0c863077a0f8c2e9863107ca0fc44a18a331196231c9f052a390c60ef41f195850ba618c4a8d92a307ca0fc44a18a3311964f86adc83bea547270c55483bd07c655942e685d30ac64a8c3bd82e90d8a56f2951d5850c620d02554caa925460f5c51952a3877a0f8c2e98631076e28ca554caa9077a218c1f2910107c656142e685d30c6215844e193e12a592aa65548863aaca28721ded565143a0ef495188630ac229e454285df05e60f0484f87ed0f422a0ca19c56314fe55bca1955bdab0a413e3118fd78ac2158c81e867896ff158c2b38255046d21865bf8b4a877b0ef47eb8863079e27c21dec6312b0a3f5c43083bd209e27c2430d51b10c1413eac295650c62413c1a05183962205f456a504f8ba6173485f862f0c62158c2b385650ef60bac1748411015206cc0d691829faf4a8c54295bd10c60f042b0904f07a629e44c68fd7213d413e19392a310c60f841de95650b9a174c2b195730ef6413aab9c5d30b8e3f2a1dec3bd13854a8e43183dd1553158c53f864b13e2171c34b856722021584107862f0ab60c2c53c898d2b0618fc5548a832ade2dcc8a8866f0f562dbc25586dd092a2932431d57310c64a8aac1c9f12b0629e2951d5850c620cfc95155b7a9b6027a951c9f12b0a55942b192a316fa1dec96052a3ab0a2e7c1a68b1b064e56145cf862325464a0c5dc8589176a565c33e559ba5a2536e82994cd8e32072a431d5850ac25334a6d90952582218aa6dd4cd1f26440446389f1131a0f0cac78a329f273e4c54254cdab0a566aa19c5f30c1949ee58a8b270b122c825bfd27b168d0ef6ab285630ace0b0411d83bd081e56dc5bf43bdaaca0b042e986312b9e50cc1de95630ac6159c11d856114f2536c5b083cf21b25332ae7c5630ace5594160823b1196231ca6d95b9082a2dfaa19c2c12aca158cadb9565058218c4a1985632aca0b042b3823b2ada2de2967d2cf160d56fe5ac8b05158e1854592556daada2a0aac2d5bf22025614a0295beab9b171c9dd55c1ab822d52ae5c0bb05123e7aae0cb470b122d6a5f2d5c117c9572631795c789564e12ae2c45708b22f2a92fc5630ace497aae1cbc90ad62db2ae0cb8b0b122f62adfd57f2b7a1b145f255bdaade2a0aaddc261060d4a069408af096eb2f945e8856b16e94a3e9478b5aab0b561454155b9829a053c7f255b7a9b6270aac5d58b172956d68338b32ab1f174c318958ea9b7536c50e55b3823e4c7c9bb55b183423072ad7ca3307ca2872ad6c62f095552068a89481243955862b085672ac1532e54294cb146556ae55a8b4905122d12ad4c20b06760aeaad3cb0f15a605c4596423584b208d2ad2d1510f3e1fac7ac4f9393e2231c2e686310b8e532c1e48a331f262632ad1c2551fd1568603681d8ab3f049433d559d849209345b1559b8c620cfaaccc4af09fd565e2b1856509a21132acac631254e558c19f559396c215ac5c05591a7220efa846c3c92119563e9c883bc8d4f188c31885630ace0dc43eb86a6a51f4a3c5a246d781761b5a2c6c6490b1954c62e39530aae3159c2b29570ab1b171c34b5587861a0f14198558593e249bcab7856114f226340f68b730ce22dd2ab2d56515061584ac286c522020e24964867114f255bc4c6958713e1562e57c849f172156262e3815b0d39561e0f68b72ab0b5594541956f2afe2f92ac1c1ed131955fe2b095758ac6436aab2c6230c62559493595750cf655741b783732afa55fc538558196ea2e6c1448acaaaff171c34b8a8516ba154c28c8be314ce4c24811557d833a0762abdcb75175a0cb4585557984b23fa2abbc6230c5e18c4314819d032e432aabad5650ac21b142b185a1150629e453f85d90be61e04880898d0ac229e42e3869d22a20f744f851b78cde18bc2b291b6aae7158c53f5571a4ce408aab7c5610ac655aeab58a78aadb270c17a898caad3148c53355658c6255bcab6956516e655a44c681ed068227c2ab7c56114f155b654185632ad7168c53f55658ac2159cab2820f2ad3440431195678d8a19e2ab2c631067e188caaf8678aac715842b382a12ac3096c105555f87ba1b129dec00927794b2e06492caaabb15842b182590b65556e300844b2761556605c95578222072a9e7c281029e4f3aaaace3f185e0a2472a555393720bd44c0517988fe45e2aa8c5e90b5a15faaa7c5cb08c9553627c86769ecb501c7b2554b8b8a11d232bc5ff0cae5062aa4c44d29714cae01f932aaa8f013c02984e69f47189c7d1519d890246727f5d3ed0bd2) (q (ReplayFast.packedGroup 6 0xb142358ade97a30bfc5d084f716d656545c8824d0e3a1e563ad872182260e0a27bc71d0eb6044c1249362882b05ec0bb937e85ff2f4417f8b910e422d4c05e8111254200dc3388bcf049e105458f955d202e1e543398bcb093a155c27b4415882a1be48e4849d2bb1309612793208e431c842e3815508c90bfe39084150df215842b382ff158600f403f917f02b22dac5d9832f02aa2d4c08880d7017e03047f2804f163d0bfe20a904922fa0bfc56f8073232e023217fd17d1b4e55fc5e78721082a1be40268c2501062dac125917b16a604448e580d7050a02fc0608fe5163e01a484481a72aba03f417f82c1068e43545c0517d8e4202e40598b5315be45ee091819503b1369e390832724de2dac1978bb31b4e02e40ab8b529b4f10548249197011a00248be8da6a05b0b5c97e4da7864e49bc5b5957f179e092c9508bcb2b8a045424e86da8e434a8c8168b53082a412459b8721158645ec5c8812301861be42e680d701ba015c08a810909264aa45e58b1f260e0a14acb84751b4e02bc0ec52a3882a412459b8721158645ec9518b90a2f702ec8bd92a8a54740b45a9832702462cdc3908ac3082a41241308393254602cc56f830505a64adc0ec52a3a552465e14295baa05b2cdc3908ac3082a4124955828522f656ec5c84721966e030c95084150df21c845a9811101ae0c9c9378b6b205a465c1259564a05b016c8168675179e55742298b1f25462f2438486f108d64bfc56f502d807a2f2cae2902d08a22f3c08f8bc904ca3e0a950c0492ae6497c5c04721a5422e4439093e10186105437c80d7064e0cbc9378b6a8e43048c01e84150e42042458f8f8d272a2e0412e8b6b02b62ecc14392b2a54300f406184150df2098495080d702124e5458f52a18ace15848bf8b6b065e4f828cbcb370186105437c8b530222035c193926f16d60cbc5d991971f022e428cbcb5302222cdc01b80bd0db21bbc8cb8adf274a0b141638b81177e0d6492f5197806e2d4c08880bd0db21c7459b846f179a05bc0e68555179645f63398bd0a2f715842b382850512465c5b55011865e035a612c04d04c2105482485610ace00fc937820b22fe0c9c1428ac323964aa40848b3725962c7a20ac5cd0ba61c1420a925f04ae0d7c1ac917b068e3fa458f8bbf257645f41764415a0220b045c08415163e0424ae8803700921c1495186d5184a2b0c05d95d4a02340445618c25807a2e0420a8b1f0212574401b80490e0a4a8c36a80c10c4618bc31886290ac64b245e59289219a2f2461291cd069e2efcac28b91017a02dc5a98adf009a01f40aa92a0a5932e0420a8b1f0212574401b80490e0a4a8c36a862f024e4b242599598a593049c06081090fb203ac0b3834f177e5614aed8b90a5472c7c2b18565205a19d45e7845317921134233846b09662f3456f818b0fb140b631186310c52158c8168bcaa0232e0420a8b1f0212574402480370c4618c431485632022049c0918bcb16a602e436a902d88a24a249515011882a2c7c08480c120222e449648adf0e0a546c07495b92059546e0b395cf179a05d4ab752c981761bb4a71818b2b9e2f32808c415163e1bb48088adf01665644a715011882a2c7c060810925921c14a8d8bbf2b0a404407481b92b722f32a8dcb81082a2c7c382834f257645f60c6902d88de2f32808c26105ae0e4c8be840d25fa40b220ac6ed2b7a2efcae984151722098408f804f2b6601bc0b3819d036600f45a98adf1586546ca714415823e56f45df85d30b9a0bcc20a82eb0366576c5c08241009200dcaef8b530222404436a55df823e56f45df85d30b9a0bcc20a82eb03660762aedc0bd2adf07645a94415ab7a2efc20a80bb017a02dc5618b5315be01f40ce80b0a02315842b1955d21b62f3a20acb812b7a2efc08f92c9006e1734ab78bcf2aba560c088811516a62f2c0ce8673020610542679010aba756f45df811f25922e0416095d317220b1456f81b301fa009601280b0aba70b04ae955bd97a22e04ade8b910482047c02480370ce22f3caae95db0daa02f405b8b5315be57760cd81d8abb70454aecc6731795575e182846f05e156f613083e3023e4b2418285d3263e4ee407e52c997021cac1a395bd06b655bc5e782452bae085c0ed92c916d5575e5df82c1058657565c895d384c20c12ae8c2452ac956f61a38705163e042406092bb01d656e45e695bd2b9f059c23781d915be05c45a955bd8212030407584b30c4618c43148563024e43345e58c25179156e625985630aca12f42268bc8ab0b059cac88adf05ae4bf459b81692b0956460b381712b0b30745a9517b84c2158c2b3823722f63fa41af82d3068e2efc58f8adf03124aeaac1c049048a1b52ab9c049008e2e041af8b1eaadf19c45e85565aafe2f3a94fc00b011943560248b6b253e076c86a552d814a47643774fb386f215842b195952a5a0d3458f95651f65546e05a80b915be2b0c0d9929d85ae4aba7d9d51b16a60de4aca952d06922efc57f8b6b065a18c41a08113253a090c02489a505ae2b7c05a8fb2aacb557481e8bceaabb571422995971791546e1bc95952a5a2bfc5b5832d0226090ca8d80bf057d54b657f811304862dac0ed832d042e1ca43ab837caa370d1c1a68349163e2efc08e819d01f950ce1538302a7c3056c5d95337a7c20d3499b53e1869a) (ReplayFast.packedGroup 6 0x4dca048d38508be25c45a2862f2b5602442554aa9969e2d141568b4703b602fc03e8af10c5e18c458880d3069e05648f38b4d0dee40424b8cb5b009a0104317938512e209740378127095525c62358b5508a6117c55a8035270a124c2b08567169625c41429561041e3e745a48327168e02ec578811301be1be4ac14971969609442358b5508a6012c22f8ab515e256540898b4901763e7a06dc11b01b62d72048caf1270a124c55a804112e21bf437387250126024405d800b16924824a6f8b4a92e32bc402691c916224b2c0af46d78ace1594026807d12e1036e00280410c4618bc2e986310b8e158c2b3856515b64e14092906101b6117c27c86791e8a07649be872100de49cc376838f02c642dc1f08031077e1b5cabb497180621c9e31786310336065406946d7809a18bc31881d90dda066c06940db8cea1b8422f9385092604942e986310ac2171c2b184f91e8a16cc554823d04be0d0415c8727299257745948b8b175a174c2e382b90c620d0406d8bd92b0255ec25e897081b70d340868b05158e2e5c5b8832d0182036c36b4adb800a430456d91e315d12b6e311867a8e4f2b3c5568add15b62b5c08993a7065a02ec8b387268e43158c026805115c22b9c56c85890e412d4e1f483bc92df04248d846ed8886076208dc0050c5e158408d86ed16aa165c22f8467156a2d648d6818b1622565c25546ed800a117c9c286ed158a46b40b3849312de2c8459bc11d03b125be9b886e50df6472458046eda70a117c04e80410dda203e02986230c5e18c431484ab2b2e432a376c05312de110e09d8fe082370014221811b0c5e4e1437691ad02ce205a3b7c12502ce0762376c45f008a2b24229876f157a02dc12786ed101e2bfe08e8adf83260762407d3850926117c5588aaf0de70424a6846ed816e4e14249845f00822acc3798ab125fe1bbc37d86ec8de72acc03b824f016e114c022809d009e4e5408e90c5017e2abc36d8113157e3e3412e8ab9156e0b140ed80a323e21cc4379476f88be2b249c28493013a01043b78ab300ee2b7c407805701421bbc37d86ed1562013c3e88abf02262aba407c45f00822bfc16095a3157216241648ac115862acc56f8077013a188c31786310c52158c5588b1f158e069440790ca963f140c25e91a88edf10ec2e6876f033211d257fd3850926117c04e804115662b7c03b80a70dde1bec3768ab1009e431405f80d9155d2b7e0c1817d15822ac4561c11d2af91dbe4b793848237046c05980b708be1b8455e411b8ac2159421c811b0dca1bbc9b8845f0dc22af43b780a502ce25be317881783b20494255476f85820b14abc8ab88237046c0b391ad0edd1bb68e48aae82371bec2b285610872124c31785d30b8e159c370811b001201cc03b845f1566055c2558aaf057619d406e95292581046e08d80a30dda4124047876f88be1bec2b285610872124c2b185b321b6097c55f8ab7274e2aba08dc2c12af2117c370811b006a2ae41628abc8dc315842b1903c82371b841609579008a2de4abf8b7b049a046c9098b848dc31bec16286e08237114408d46e18aca158421c84930ac616cc86d903d04be2e3c5b193a715f1110e2b0856308be4e1455a803500e602cc04791ad0dca1b840b3905301460b042219579168e0b1481e8b4888871bec3b78493008a2d6c2298af123922c442218b4b0226094436c444388860d7e1af925e88872d6c229843b2b822d1c22182c9096646245a747958bbe18dc7fa476b823a4d123a5c04f01920afa3a4c95926811d1e3819452800b001457f472191ee241428c89148dd3096433c4415809a44a217fc70329990bee2a9810b03990b4e2b1856508990afe2b38565007a547a156c25505a63fa2002c005166e030c17f8ba1055a0c9c17d8113057d0ab60028b3701860bfc5d08113055a035c37f875f05f60bfc3908ba0855b001459b82ff17420bec08980370c4618bc31886290ac2159c196832b16d62ecc01f9595250642541078faf055a2e445e7828517022b0c05d804925521b9436c93212aba2f2423590ca800b171c232800502aa2d4a002c2ff1742044c00280bd017202d45c88ac315be565401e8159009a11bc96592c1179a2c7cadc81752361001617f8ba105f6044c2b085670e92072c20a8bbf000a0c9c196832b16d62ecc01f9095041e3ebc156828517022b0c374808d00e201cc7f28adf01924bf458f82c1266d1ba637286e90e96369a17dc5610ac608f412885b3179d001617f8ba102261d240e58415177e059c0ea80370ac6159c3ca86e50ed61d1c0028b6b05f61f5c5c08fb30582437c56f817902e22f3458f930908ce2f2c5e48451047e0f2e142830285f70bfc318834116d62e84089862f17220bec3938ac302b212bc5d98287079614744b74727806e0a2404691cb102e002c39386d485f7174c2e382b902b20ada002c2ff0ac2159caca8b91000a083c7d7828517020bec16082c521be2b7a002c2ff2b2a2e8408980370c6215842b3833f17a20df48fc875d000a0024060901702b22c7caae8ac3179e0234142952897a30ea401f85cd0ba6158c1a3877b17020d3458f804f25960bac206479585fe1e545d0474985fe2e8438e871f0e9213dc5b58da7064e2f426d3c2ff174256545c8824d022600dc2b085672506083c7d78bcf050a2e0499082fb1792))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2c5e786e50df6037c8e4832716520834337908b24f20d7c5934acb847a093c128824b16c62e3a55ec80f0c2a2af41278aca963b2e643eb8005101e4e142498091163a2f2c563927f15892c76048800517322c7438287d7270a124c2b18bbf164203048e481710dfa4a3437384b326e23d145624b21901e2c845ea959716492c8693f8b2126122ce2376c091157e154c002880f17322c743eb8111006e4e14249804b08761b542298acb17962f3c37286fb23922ca43378b3f17c24c243764b2997c62ca49848b40979f02444078abf1596154c30a85610ace4dc48a28285169e19bca949580969f2b9c2378be095972b2c3378ac8963b00149c284930fae024437c91b91742472422f8abf101e02445598ab10aa64c245634abf81221f5c08880370c2a00149c2849308be1c9c55f8b4f163a1c6c38e8ba1157a30945624b1d8122001422f86150e4e2c725d9c45323d92afe048800508be185439387d702222f3c5d993310122001430a87270fae04449c284930df22e8406f8abf064e0cb49418ab697670244002845f0c2a1c9c3eb8111270a124c5d94bcf81220014407845f0c2a1c9c3eb8111270a124c33a8bb395924cc45d0d0490df24ef40474b1d8fae04440ea4841817a07523ebc005101e4e142b18bcf1602024430a8005101e2be405e85610ace117c55787d7160e19d457d81171082075438d904901260a14144952915e92106002880f0122117c557867515f6045c4208acf0aa611bc5824841812218544078af9017a4dc4824871b03aa072c2a9817102d62e8458247d790821f5c57d484188a618540028af9049e117c55780350122012c05e81172642418c372855326e22c142378ace8faf114c30a8005101e2be4127845f155e024402580bd038e010409387d7159e0134037825d15ea0a247cf815f02164b2c57647d7800a203c09380411f1a2bdc2c48aaf0c2a2be42e685d30ac602749b882c505d61b94420872d00de47c412e81db15e91856002880f00821b843eb8b07169e2c0430a8251048a2bec99a8af6940705c48d6461581221f5c5018afb022e2e6455780b9006a1b8458386150096114c8314a0381222e64002880f0fae2abc05c80350dc22c1c02094df207e2b3c027804300a64dc45768b010dca042c73547d78c2a00144078b990dc2024431885630fae02e405a8ac9155a11ac15694df158a2ae4aca8341157e162455b832d14051f5e0488111000a203c37093850926010458e86e50df6037c8e48327254e1f5c93c8b27009e40fa3ebc005101e4e142498b1d0dca1bec8e48b4f0122044406c80bf0c2a412438d81cd1732071c02085cd0ace159493a815f0062020c27c84fd08ea4b943eb8ad0969f001440793850ac62f3a58ec005101e2e649c2856317662d3c58e8ac5179f13e47a24b1d97662d3c58e80910222001440786e1270a124c0208bcb26e2023c038800300121b6c5df9351179e013cacb8fe501922ce25e7c6ed08d62b425dfc80f177e2f36570927f15c92efe235846f17a92ece0028b990dc24e14249809100822b245e59371167e2b9c026846f25962f849a88b26969f012c0488111006e00144078b99270a124c0208453163a1bcc36a86db0df2002406f808f064e2ac4953804f156e40fc9d38abe963b00144078b99008209441258245163a2afc99a8ab8963b1b840489371228a0a14ab0908b055a2b5a30ac005101e2e643709385092602440e380410aa61854026846b055a537caca908b163a11bc9658be117aa114cadf4b1d800a203c5cc86e10c2a0ab4a6f9595211611ac0488553176604442378be1167a2b1c5ea80b9169d185658e8615177d2f2e05c91b91793459c9a94bbf973251140484b1d8122154c5d98005101e2e649c284930b9a2b9456393710dca11d437d959723922c9230acbb3000a203c5cc86e1270a124c048804124fe4c2458e8aad15ce2b8456884530c2a09441228add266a2b6258ecbb3000a2e6437093850926024405a87d7235a4a2c5648ac51562114c95c86f3068e09145bf8ab88faf024405a8111006e2e6437085630ace05c40bb8ab10dda2c9c58e93710fae4124ac18b149767203c5cc8091155e154c582846f159e46b40b8816b17432bb49848aee9733117c0024b9188a6405a5c5c0df0df24cc25c2c5610ace2e648bf908a96c7174c2b085c70ace2d8cad4926e97033d9c95d4b7997ba092c5b7411b82360d7c9454b6b81861b6a5a7c075006a4c84372808e95d315842b185b295b70994826480fab920012393c0bd01722af2390c2c10149046e02580491705036e8358a6e8123001404880db2b92049408d81d88ddb2c9c2298b208237013402085d30ace15940ca86d70e4e42dc01840db81b6024408d800515d22b6c02085610e42014c2cb86ed08be203a574c62f024a571a390cacf03b2059c5748067009e0144390938515a22b64ae6849325720d1c1a6839315b92ba60ec80410c46173431786310c521bb4574815b2196067c23a4ae988be058a56dc0410c5e159c2b2902326fa499c03281d881b7036c0028561236d024600280db02362b542b08565012210e431789fd8cde12aa4b8c6230cf902464b88b4501220ab45a381db0ac611acae08b5b16aa114c9c2845f009a010431786310956537c936834108de280c5ac850f02be110c4fe80830a46) (ReplayFast.packedGroup 6 0x14212862f095e158c54795311fca014c9678053000a030425091f310a22ed41978b6c83e300145998af9018e05f425091c2826b18bc0028425095e049410e8057159e2b4c06084a109fe12cc8f992d5179901ee318805500f607c41cc83cb02b618bc2b3856122fe3df40028425095a1b8409a8bdd16062dbc5db856b065e4a1a09ac56700aa15848bf862f000a1094256928905a61b8409a8af5252a2c1c24d8a88826b00142128561093e04d45eb8bb516da570c9524135818204d21e5c00100ae00145ab8af1165a127c060886301b21bdc94482d30e0647345aa43998ace15848bf862f000a109425680010c6205540ac8b5715e22d145a68343093e0ab619789f30dc24a3a0f8c56700aa15848bf803d0002015c02c862f0c62013410e80d302aa110c86f82d7155101ee000807b16922d5c57880b701822b542358b55026b12e40f8407b80aa18bc31881552b123d8c069821d026a0ab457184b900f50ab625980b7172a0b4c25c8b92826b016c156807b016e4a2409a407b80f62b82156c62f00b6188c21d84e3026a02dc56780c103e22b8a10ec03d0ace159420a41f180b6001424f84f2826b18bc0028425095a2e5457c958b018240dc5458519150d024600284250ad6564c93b834d162501ee94482d280ab001421280138b8e1192000c05b017202d40488001155a1b841568ac9157211ac562858900262ac4002846b158a10642378aaf158e05d425e91e10fb1004e05c800101221b8456480b5155a0ab455c846b158a162402a804d2596004a02ac0050ac2158c01f890b0ad62ada009c0b900022acc04880b5155a0ab455c86e1159211ac5628589009a001431185cd0ba618c42b08563287a558c55b856b0026242c1e58fe515820efc0b68a2d12be06d407a86c116a62882009c0010172024405a8aad055a2ae455b81db000a1b845648aaf018611ac562841900aa00ec03880130f0a10fa000c005016a000403d8ae1083202443708ae70ace15848bf8ad70ad600f402d85cd08ea04d402781f1260e0484249806f085a09543b88ad90e2e10fa0f8c03d0002159c048856122fe02d456b807b026a2b8400286e115ce15ac02d84250c5e18c457181f115b20d7c56e91df159d07c600284190ad607c421f4135816a2b8405a8ad1000a106404886e115ce15ac02d813515c612e421e81f18efa1dcc216849f159d04d605a8ad1000a15ac04880590ac2158c0978ad9087e16243c1890d0e6240fc8dd8adc825f01445bf903f0d4d01ee00280910dc202d40008ae70ace15848bf8ad70ad60b4c2338ae500a60014212862f0ac23d7c03d874b2b2e2b4c57184a90a06126c546407b95ca00f40e386230c5e158456884e102ea40fc3538add16fe2b641a6892d037a04ec15f400188d602440008159000a0134317846f0e9600f403e8fe5017e0ab437085670ac245fc05a80570c46158c273807b025e2bb45828af515ee2c042b58589097a2a72097c05700b6001425080d90dee1bf438b8777085e001421295c3087e564a03dcb2716e62d3c5838bb917ae05d425e832f236101e600284252b861624ac940018e4e013401e807d1fca02fc04882ad0dc2159c2b0917f00aa015c02d8059000a00ec31185cd0ab611bc235876d025e2f5c5938b89167e2dcc5558419079605bc0ed8b070d822f0c1de86a10d4607c406b86f70dfa1c5c38786c70e4a10f403d8079000207cc25d852f0b8615b409a83990dbd07c658385670ac245fc5b9832f24f23e045dc412f8ace02442b0917f0dc201f4026803d1fca02fc393846f08d61db40f8816f025d07c615680050c4617342e986310ac62cc45978b0f167210fc0ed83cb0b121e0c36083bf166a28b439883bd07da47c2097c567012215848bf86e100fa013401e8fe5017e1c9c237846b0eda18c4311862f0a2a0ab402c8005084a17342e9856303e20f2c36083bf025e0ef405882c10d92564c2b595c3087e2da42c48783145a1cc41f4821c8d9315844a8852512ad0f2e0d982d7016107c600285610ac62c4c93d856b0a062a9a097c0af0ace02442b0917f0dc201f4026803d1fca02fc393846f08d61db431886230c5e145415681c700ae17342e986c1037e0efc1de80f5025e2c045c18b6d03e21c9437e80d725c60cbc5d18f81176907c600283cb03e104be026803d00fa3f9405f8091055a159c2b0917f00aa015c02d8005084a10640978af72b261b2437b8717154210f2364c2ad0ace15848bf8b61009a00f403e8fe5017e035c971832f16f63e045be412f800a10642b18589087e28b43be812f16d20fb41f489ac825f001401d85610ac6076c2b586c9025e2a9a3b6c6310c5e145404882ad00aa001401d85d30ac2158c5c38b71167a2c945ea8be103b61db420c856b0b1210fc4af8aa70efa06cc36483bf025e28ea3b6c16702da02c416b8bc08e4f01f4026803d1fca18bc31880e101a518562a98503097a1db40744091817a1c9c7cc80910c2a05d43eb46158122013401e807d1fca02fc30a87d788de2e5a30ac553039e1c64381928d096612f41698b9281232be458b874b08de2ccc5cb816f01221854376d1b90df21c6c0e7461595f21284002409188de154c5cb4005800a024430a86ed08be1c9a376c091000a203c5cc8abf0fae044430a9385092615842b38553163a1bb411e8abd1796)) (q (ReplayFast.packedGroup 6 0x3fdc3fe87fa8de7005401e803f00d617bc13a8305057116ae45c85db0ada0f04441849f87da204200bc041002e148481892d7093d005e02088b90bb612bc96b84810b5652ac2d080168b5722e43e28f4329d2238c28c88e0802f0104257848125ae22e400a806b007a11942f783010b8a00fc7ad87d7092601a400b8829104e16a42d185ab10661664233846b18723a446a48ccd017601148d686f302ce03fc6dd482991721a4434f88270b4615ac419859908ce20a2419c9030a3223d2414c0410d8a3c9a413c8ff0a3223ca40ac815214d2046137953a901b0f1c30846dd802a20ca285c30b12a10f367b98f430a5a0fbc2de401b8aea409200ac80d003620441e682712122142c00a88691172220c460952f1f921b7401e803f2a560f047504811803642442858015103a21a436e880d118220442dac6470b692036a02801a8dbb18f431c88ab287e23022adc03f00821b7200dc03f008221242ad801b11561b762f385848037006c364c9ad1181006e40e81ed0ad21574285801500d201ac1e4909f0fda1fac3f287b10e9a3d0c5cf8f4f0b421b24434801b1c862882364c6410d06191c18586dd09320cca2adc015007a006401f827111721b2445585ef23360ae41e082f30ab617642fa909f0fda1ff63d0860e8d9300fc02091048ab7156c460450b8a1626b436488c1008220a4843804125ae20343fe85db104e424442783c121a241ac13892ad0bd222aa427c6930c76215c28c88549053203402092d72122177c413909f078243441e0803d007e41ac1388ea0904f01ac034801b002a1fb43f287a11e86409441488b90bea53a4a84882707c609c430b4829909e0052406c04125ae01ac034801b002a20344149025109f23a4a748912905342443fb88238d9e2a32406c5e3212201ac034801b002a4e3c72185a1101a1fec3fb86cf1eb2217c42c85f50c6e4f2c84f480d901a569442f94e910a5203648794e911cd1b264d6850b212201ac034801b002a213c46e86c910463d643f687e50f623d0c81288d9271e390c8c288d28d93142c4d688dd0d924244427863b00d601a400d801504e2236c2fa85db0d2648f43f687e50c861e847a188d915121aaa364d091109e0f041e290d1110d142e364850b101a22aa408d09b1105203601f8f5a8ffb00fc020890f0b0a17a44144771808e1bca285c77100821b242858877095e120443989ad0a3221f2285c8a3002a191c02092d70d06203443887f90fee1ff43c586d110f626b402088fb00824b5c476801508fa191c02084b109d2404c2ac8811038e508c094813f11160fa4187850a90f715740208637213e14641e084af08ee18cc24087d328ce0c2c42a4871802a010496b8871101b14a4296849f29ae2032438c0150c8e1a942fa88b88ee31b2400a87710c8e010496b87e51e8622e42fa86a5210e127a3b8c04125ae1f947a1801510e221ec2fa87610ee221ca546cf5910912a2e2fa85db24792a261f18616950f191c7bc4a3b9eb21a4c1e388449443409445849f384f6459418d90070462197c9dc8f3c935b00f4020895f8bd611924a8c55d20b1128e1458e90802b128c463864f2896201c0b38069007a005c00a804112a223040ec815f02ca12bc1eb848102a525464a888a292b354dc0a949518082059c034803d002e00540ec815f12a2421c0a94951807a01a40b381d902be052c28c889a830b06140be8dae925b330c0c08c8c921738d41978e5690c30f840b2480f8c6612ba3ebc0410f07189425747718082421a3b6ce0322da36a2251c8c70d921dc4251864f0a8244fc44144a38eda1dc4a2a8541072a01a47f684ff09451dc63b88017002a1db47f7815300d251a23b8c8a30d861474460476d8c9e512a251c069002e04044418869112a201c25188a28e6317bc15c43d187a23da2393c65920ed128e07280410a5613ac5918d171bd2128c3c346c980d201ac44743cd879a3da2351c07301662564a71449f912a14bc44d4415815e101417382312a91006e00d841500de127c07d84050a4218240578f6f0d46070a363c157275e1b12351c03f02ae5504a2193d88d4345441e1909280371054037849f080a148400d8231277202bc350401b80365522350c2e70b8709c4183449f882a01bc24f8806895b1984189940a893f1054037849f095a14d42968f5f11c5156e1ef855a8adb0c4ca33455b84e217b495644ad8a423ce4463449f882a01bc2908f391136231c2998806882b014c02685211ee90f2e20c8063262a1e1424991d108790e660a6832327990ab64e181f187de26ba09ac16902164a42097c31f01a501ee32591aa80ab000400284250c5e18c42b0856700aa01ec588815502b62bb425780d31636128410e8ad1016e04bc58b8b2722fe2c4c7be856b254904be03d80b70dc22c5a03dc0550002015c02d8005084a18bc03d815502b22bc425780c10942036437b8717025e2d2405b8ad508d611bc5aa932d16b104be0008b4d15e2015400284250c6215842b3917f168a0d0c156407b80f601540008005084a18bc31885610ace034c10e813515aa2cb405b8863169245fc370928f00aa00f4097800115e20014212862f0ac212bc25088d7257240fc43041358c5e18c4069807b00aa00f402b8005084a15842b3812502b656242578f63026a02dc27f84b303e245fc370812f1efa) (ReplayFast.packedGroup 6 0x40943fd87a110061684a5585dd21fe206a401cf5f1132145c83c888c8fbf14943d9cf5f11311e2645b8b010f3e1f243a7c5a30bb252da252c8a1094a22a43a78b01116d1d3e401803b000a1eac3d98f430e9e1e2445f86370a32147444c888d2062407424087550a4205140a48881204a2c3c46288470c9e1e343ef47898bd61a5c45b86c329d62312252c8a1162e22fc2f284a5118a1b0c34b44a5894a22348399079086e19bc25844a58a5213ac23c8789007600dc2528641271a0f744234b1791422c5c44c8b1d100610dc85c84fd15392c7628e888c962f14644504b13983231c425c8c6c872709741c94789a4621e22580c5d916012c3e01c8037078a5212580c0390076168c2b94af783be118a385c17f021a0d2c46e870b1f152bd62f286970ce24382576c0c702fe04c2573c34d22e5110e959832f0e4a1bf443d4015802a110a572c01525952b8600a939095bb0054ac74ad9802a55c236bc0150dad075e00a81d695af00547b24225802a0892569c015288d2b4600a9494959f0054a034acb802a503a564c015282d2b1e00a93e4958b00547b04ac1802a4f1a55fc01524952af600a9394840f00541034ab9802a4e6255bc015207d144e00a85129567005480d4ab1802a499a557c01527392ab600a92c4955700549394aa9802a3cfa553c0151fbd2a8600a90f8953b00549074a8d802a3db2544c015226128ee00a916094430054863478d802a1e324f9c015219126b600a8f5092270054865438d802a0e32487c01520dd240e00a90468fa300543e848ff802a3fea47ec0151fc91fd600a87f491f700547c648f5802a3e0a018c015006101be00a806e91e70a2411f43cb889e0f2a476cc5f05123a92474c62f294e0012473c68b28e11f4e2ae863f06161f4a471c62f0c4a18aca4848e1aa1a54aa46fd05b031205dc6d948dd821a039a0c8c3e703211e1e295878691b7194ca6e47bd8bee1ef2342c68521e923661f8902091a702e45d04135818e04d217dc0b905f5233e3198fa2847f00e411f48078096201a415c5491055231e34790fc83e30fdc0f846a184da1a820e8c3e503a121ee084887a9183030c95e48b9889e4d62458c3f913e51c9e29e872691571224a4948a38a821f8244dc0b329c5122e18f848a912b065486f488f8d0e445a3dec5dd0f79222e3219226911309e49ed4887a70a47a2441c03b26291cce122873290fb0054131904690f7030406b48778316042406084bd10924a5a2dbc6cf1eaa0c344ce85b7073521ce00a8e05279e04fc8aa95271ff521c62f58f9090d30f042dd486587ae4e32271c47f09c5217e42f85190a2e237a42fc8cf0a3a23f242cc47f09f212aa271c053009e13e432984e290af41cc33790e090ab133c88a484f8626213a429c0152695213e3309240900f114c40348498de21dfc050800d0879211612382c326d510b620c844f085920fe0bc81cc9073195433e483388fe194c842482f802a189433b935f04ca41b2416c36d22920dc2415c44b297120a682282e31ee9209e0418f4090470e0438580ec903b194caa648198bba09ac17a828e902b0f0c136830d03da18fc2f087ed0fd61f943d8873b0e9a3dcc7a7828f2a22561c19983a108ae09340898b6a902717bc13b8099057120460d48cf0900f00e48b44801821e03a23fec27d015a02223ebc3a901920dda2f6c5ed056a0aec0ef820c8f8b00549ce903f0cf11e6e30193ed24b64f9a379c015009e41d236ec4d10cfe00b422646c986964aea306c0290b6b10e423242bd8b8a174415e403f807e1af22d5ccb7059239022c1cc7f1a9e0b246ad406985ea1e6a00ac01500d2231a2c0c64f1ff115b62ed947280d70f948a740698d9201a403588a30a32226c2a090310a3a223a1eac1770312368a1e8ced718960a3474a403f9f7e103201ec6bd0b8a1a5a00cc63f2281005e2b58e88802b005401f806b0dba005c18288b900320fcc1f68869110642441ea881d05ea15b200cc6dd002e22e400a806b060a17f434f803d007e006440e82f50ada0f44848888310d2103c1a890271d1915b6a1f88ab002a01ac182803f109207b474a93af0d2a44ba00cc6dd002e228c45c801500d60c142fe803d007e17b400c93fb07aa0ae442483c1110609a42ad87db245e1914321902f10d2225445887ff2a1245342908525100e226c07d84872935156e18691a081ab155c6af4017802e2302020c32d1ac9006600a806b07b60c149fd40178dba16d400b8019079e15b200cc8b90bea006417a85db0c1e208c3e34019802e1bcc40e40178b6a005c2ad88b90bb6006436e85ab0082205440c40418bde44ba019c3c5093d00662da8347002e156c45c85db0bea005401982850b02200441c882f078e09b48c387ed0fd61ec439d87a10e9a4244415830d0b060bdc17c8019107e07b48a885a9066203541994019803201042f393d28b07005401f80410c1a42f42d08583107d16062da80170ab622e42ed85f5007e010485182f50b56211451d87f10fda22243d085e7279216022dac0170ab622e43eb87fd0b6a428c17a87c510c916d63fe87d7002e156c00a882f0b6a20b23fec01500821ff49e188128ffb21a400b855b117217d401e803f07e61f1483482f307820ad440e47d78de61f5c40e455b8c7218dc2ad88d28faf22e436e82f510d21f1645c85db0bea))) (q (q (ReplayFast.packedGroup 6 0xdae6be8d29018e1c2a10bc24d00160c9c2498217068e0c4c1a08253085223a40288b091a36213c1b581d7132d085e12694d9042e124c3948816939f4be42554817960e2c2468d811d033a2f6210bc24d0016316c10b472982260c9c61a421780a22c2468d8d7d023a323464382c7001e056c0ab8c051a522c041448d4b04a61dec19c924503ae040a007c11d00a20d14129806e8017273c10b89cf001e3adc2498d6d23921bdc829832705e609040058ef516d63c14a6c84110d6e3c0440b81571c424c9c3944817867e18cc40b4b6b832e0684710930119d9002e1a7800b22e63bc40bf81571c41003e24989cf001e472437f875f021a0bcc120832707051ca60c08503126d003e3948d55139e0bcc120832716d6003c6be4729939e085e07083130caa0dca007c34d021a0c9c1be87570e521c0ca6c8be3001e364c35b8c251b1d003e00780c7042e34a416081970819309608680eb11ba14ac5094be3869a0434208840f02ce0b04073800f23052dae1a6810d06fa1d5c39482c316d6460c6ba800f02ae1c2c694400ba3921bdc394834f058645cc10b817f001638840aa8c55051602ec5db4b6b821a0d347c587570e520b0c8c1800b001e1c2c6948155274230124e7d4d9139e35b468d8be3139e346c5848b0706262dac8ca4be3823a35545848b0705e6323464382c516a235f40ce810301fa30942084b5187c60d2417389a6939f273ca6c82f3064e124c62e8ddb1d6e2f8c16183e3191a33b417380b7135e0f9ca6381931c42030c9688b5101b9323608e95dc98e322fc4e14c5d85e6090462dc327092630ee0898c35a3ae037a612c659063249024e7c2f3048253641938493139e10a45f1cba917563bd46ed811d033a2dac5ecc411020603f432c920296d706744278369132d273e1798241064e124c1f184291bb63adc16189cf16d6196c189836e96d704745d58ba9134e0b9c0cd94e0939f04741f189cf07ba484442c8e690201273e3628f048853044c8fb80de800f04448dc8b6b0dfa001c3bb8428929f273c4a74bd18fb245c48e4424197a22f6412782411d6d2f665e88ead048a3b325e8c24304a209347594bcf9d720904767470181be1c0421648e389aa238a5e6cd991c0605c46554bcb9796060c0b6817f19192f2e3b6816b02d2325a449c2c511250616496818502d205bc64f492d979606144964bcb994a36540c58e0697870b1c1a78892977f3074acf81d8976f53d4046403d8d86193c01e8123176d1aee35d81a50d792ede34b85c50d762ed435e403d8d86193c01e86c30c9e19ec09286970b8a1aec5dac1a503b12e8e124824d1d290f461e888ed987623b25d0c4310061184e1e3826d0bc6184c1cd47d38fa61fda3d6ca310f5a286a5cfc5630cbe487a5ccc12310a52036136880c972709b41e3922e954b01340374a9b8cda4c4431a886f164507de12d82a1060d07d643d86fd0dce1c940fb81f500b24a7a54ac1e70c690a7614e899f83be08224cdcc27051238ea4ccc083010e0bb216ac10925cd0a560ee82d50af20a547ce4997a40648ea4cac4b9018213ca45bc12509fd1f5e86891650636101c32d836f06ee1f5c08f88b692f71a0488d482f905e12aa0c2c16b030925966538e0102e2365a324c55d061a1a1c32493ef167d25264b28948846f079411b402da19a00b422649678226045c686495d8d3e252c4cb899a9297252c29285291329252e4cf8523133125264b3897a8a6325244a5895d153614c45524a1f809e01441b64a0b8c022e0a502c52d14030fbc90e89fb9eae54224fcc05104b201ba4fbc1e1041d265e297899693eb1714026805308e9273e4e785250a5227d24e7c9fb0a5e27da4a7ca051402148c4fc494b92963ff44a7494b8a66252a251cc5d09460a1c1468c468947128c61c49b384a2045c80a83828ae318f42b849738ca653924aac28918b525362ba94ea92932524296852b0a4e2a524a4c94912aa148c4a649498a5214944a4496b8b9617147c9496792ce0fcc4b9496592ca25aa4d5c03b007200d461a43e5935628e450f83e5139d26ae4d589b307e6282a4d5c3ed07d226aa5c3c5a329012e0e32885ad299d2df60108282805b00b4017832490eb36740b88cae907b01b427f41d1907a21d40e888f692ef0b842eb496b92ee0f944b5496587da0fa44b24b738c760f14a814b71867e0d1431383172a5219e25b6c52d2a112da67348f9d211d2d8e1f78f4c96c30c5c1054b59a2ee379a5a9c3890cf12d3e1eb91fa968315148e244a98c6a12a42128004967f168c8a84b35864605341dc46e98466095c3744b338c820c342dc4b3184be09941a0487387f621ca597c5291e8653a2594c30d12a1206e118881a964f0a1c194896c964b0cec1044b23883e10e2590c26104ba0ad258ec0c125792c5e01a80bb202d2c3e0878451097213d20e9c34b03a6414446e4b0183061a8a2dbc3c50b6d23163619064917f544c4d383e9135d22de9a7944901fd22be063817d026522a62b0863491270904a96488d956e447a440c173069603b240dc6012762111c057840505e209f413c8acf006203d4a06480387da45ba3efc6510b5a19e23d9c5f92a6903ce32f86012832556c225915304b203cc0374789a936048403744a5915e22842528893115e1e2445f85190f651e2645b8789115241cc36188c50fbe) (ReplayFast.packedGroup 6 0x2e1be83d907ba04d400594d916021b145c5815f2a6e2da442c84fd049e0c9c2498b5117562f9c5fd8be306260ce45798e351b4a0a243b885a903e92f8e47486c50d16193c068849317c52fee47486c50d16193c06884930222037c37e86f90dce1c6c0e581670f3a059c179815300e2020c0468cb905ea1adc359899913822fe628c89b897cf23a4362868b0c9e034412783270926260c1448bc91c6a0ce45f1c86f15de2f6672d8b091b492f2608880df1f5621025d5c6c50926308c08880df0df21c6c0ea81cb0aa6059c629879d0d6e30340b98c4c96a32da43628d3117fe2eac2a98d6b261211bc35b8d111902359c0858b50975700d447486c50d16193c068824f0926260c45282891a820ce44378aef1ad2344422b932302161b525c5c68b11d2117c257863312b20d025b5c11117152da605e80bb18452c2622b87709603469c33e4135892604d4193800b049e30ea579c0c9020104d609a8af305f21b8c19383dd07b2055ca5189830a3240744c04af3826a2bcc0ab815b0016093c5808c071a5601d458486250cf12c2601a84ab024a07640b3808f235a1b94644846b0336362468e810d26412c0609a8af302ae056c1ee800b049e1b14327867d09fa216434581d902ce4994a24854d033a06843f0805316d204345848483160246ca584c8e9064e18d418c878d00e22c241c14b6998ee46b45fc4b098eae1d6482990490142023c5f34af3826a1b8e19f863309560494257862708be07640b18197275e5124ab34135826a0c9c69e837d07ba0f6436286e305f2528c4c19537132f14644c046e3826a002c69e837d07ba1b14327867d07b22bcc474824f064e124c3718633090a129c1a08d3708ae25640af8aef1a1a04344cb4aef90b21b14327867d09fa1e740d58729132250e4a9c91dd28b62da24cbc03b07061d643ae87732756405a4acd079012e181469a81df11fe019c10546e3826a002c69e837d07ba1b143278af311d2093c193922128d618d42578d2d0632117c3948bfb1a1a0a2408686e2909f0c6425788e908ba4e6c3c646e3870652343ac437d96d60cfa09ac00b049e0c9c2498117186a0df4005824f017a04d41ee86e28eb72c140b78aee8dc7045c0e3832702be1d6c37181cb02d205d40b98d2b1a4a265c693475b9366045c37181cb02ce1d6c4278d1d08be154c25884af27d23642427c6c50d6e1e742a98d188eb7059c3ad879d1a5605b46bf479d91d21b14327867d09fa2164345933e8eb7342c0b68d1286fb0c9c005824f022e124c61a8135064e002c12780bd13660f7408b837d008e01141c1875b0e3a072c0b3851f1756154c584437d826a23a4193800b017a53644d983dd022e213c0e5816706fa147c0ba817102e61e7458486c50d621adc34580d1190a020c4ac4b099b2211bc644479d9af611bc641451f9a3a2c242a986c50d6e34621bec15907ba093c193851f01920d1c1be875d17561e7422c84531b1247fc6c64bab8d8a193c33e885925f52c26689855302ee34642378c76909f045c12786e28f3b2c5c603470b82e6320a214c6b5273504d619f86330269085e16182c718f904d60e389ce8017002c09a8e5f017a124c6b68111064e037c37c871b03aa072c5ec816717562ea4a6c82171c4205b40b78ef51e0210a41b493190cf910a620886b71e09085e5d58ba90a3e213c2ab92fb1df904d610b810d049a2f241ee800b29b20c9c2498b09021a093405e870b068e543c09a84291a5205645f18c048e1702f4086824d0e161e7421480c106960d349aa816702d205c47098e2719620b8c206479d817a04341268d2902d21b8c0e5470b821a09343ce8159021a30143858be3817a154c6c98d8f0d8a11bc35b8c871afa2d460398171058e56da584cd3b0f3b475c8e4470b821a093442086e3a2661c7210bc24d064e124c61d82168a3f4b648889004842f002ca6c8327160e2c2468d8d3b017a045c3858c251aaa1b8c694879d1afa085c28f8369109e480c07f8121284d147e249851e8f3b045c62e92b48a3f085c28f85570aa6362c42a8d8e8a3f28a442089390e3604b43ce851e8dc702f4126832718b603246aa80bd16122c1c12682f3064e2f8c6be834905862d44a8781a70aae1b8c6c54be397c606a4208865924811c2e319831906261c2c2554c25979230941a04c5d8eb605b49814c5b868e543c2ab85531b164c246c74c2587b241e47ce4217817a059c0d98217190d2f8e0d4900497b3376c0ba81711e0211bc6764bc9867e002c5b5c633139f05943a2c45f095d1ca633e870b89fa13e40804217858a566a007c08705d5002e19384930016085c6b6800f02b6055c62a8e2106d702ec0618bc901b9003e6b6805109260cfc1a28ef10c4e18cc1898fb704a61dec00789cf0b32376c62a828b01762edc03884471571085e1938493042e0dac1a38313067e055c086824d08520df46948757018e1c0c46e818102fa363c2378c8686d7124c10b94d900161c2c0ad8157064e0dac394874496030144319834103ba485c3fe88fe8e8b093460287451a51265e35b86c4902f031c8d14745818e01d405d874505ea0a246a5921705c6321c0be91a511351d1603a80bb0e8a0b042068167034a3f1c6c7436b86d61ca68e486ff0ebe043412683828e17002c19f83451f6e189c3bd859904a618cc255812511e9)) (q (ReplayFast.packedGroup 6 0x4d7c25541d1801619c4005866f03a108062bb8201047e00c23b1c04d010a077c47f42e58c0e1a2c02881dd1f3a00c42d6857704fa0b943bd840705d91d2663c8d1f02e2342a11fc27d0bad07460e883d907ba002c2d082f3095612c43198341166215e47ce820b0b66077c11f860305d611ac89346f3863218cc04b878c85f72cc41a085a10af2082c2d98af70c0608fe8678f8918690746005833f0c6627f209ac68b13221ac4901409384ba0d0a046c1af29e5002e00582f3064e1d8c19d808d0246056c0ab80930ce623ec09a8b4316ee420c5668b8d00ea460209ac66d011a024c0058763183a535c09188fb07ba23a40ad8335079e0f641e0837905e64c2c437846507120e3c2e581d7293a22148678b510a320742049c763011a055c0ad800b02460cec1ec83dd064e124c25591a70962121423f8c4d11f64c3460e813503de1b1411f87230dfa1b9c3a4824f05f6024c9a98e0e847f093c54d8d1d1b1a35346038047021e572a0f7d4490a9a56c43f04135824623ec1938135047e1bdc38186f303de02dc05d8bf48de730740b395b108de4bcc36286f28e9302ec17c8b1312fd1c8e06f887b022a37e217dcc1918b631b20f7c1ef047f037c43d81151bed07be37b86fd20a61b9c0f78093048e315a049c289012507be6678dbd1c1a4c0474341359a36362c6028d4b1aaa361c08780bb0512114411f408d8e92002c3b182fb0ce604d469e833b05e60c9c2498be31d0a093c6638e3f185e555405b8073011a1b9437d872303de03723a4c00b0ec60bec0938673026a34f419d849308be23cc47d84af1c621894241847f23660e3c5528cc7016e309209ac00b0ec60bec093867306760c9c24980bd180623b43a480370222037c37e8bff154a11bc2358b7d047a04d479693511be52ffe2498749064e044406f86fd11da300c05e800b0ec60bec339833b17fe31bc0938c23871e23d25ffc11101be1be438d80bd17fd2df6193811101be1bf43738c751d560a248a2474991da300c005876305f6049c339833b16fa02f468e8d4d1912301c0b8807305121d22476cc03017a002c3b182fb024e19cc19a833b064e124c0ac845f11d223ec257918f0c4a120c23f91b3071e01bc552804318a6044406f86fd0df21c6c476824f1845314e05e849318a6093c6404c53817a346c6a58d811b0e042c12388829807002c47982fa97f705ac9a048ed817a23b25f1c12716fb0e3c55248f3809e049c1c3c38f00dd0e160228c9a85f7002c3b1836b070a3e9419a833b079e0f641ee8327092612ac47491a70962057c315845d16fa0e1c17d8be301be1bf44798e7f1b6638fc61780bb25b923ce61680bb18f90bee3158b7d08fe12142418327092602f408880df0df21c6c17d80831806054a17dc3270222037c37e80bd006e0bec5fd846708d2481c8d98ddf1f2e070a17dc3270222037c37c871b05f60c9c08880df0dee1c0c23684671bbe059c379cdff0fb23ccc25c8f2e870f11fc24291a7064e124c69e80bd0de60134041846f08d611c41c388ff02a652e46298a9b03c623cc5a84b7d8d8a18141c783910bae377c9cd806f28962df2379cc071a3a280c6444385823e1bcc255838502be11fc5794c93816e02ec5f54387890a120c026808308de11ac0a988ff0b3255240f49113070e23ea643c11f189903ae06080ea98df00dc12784d7026a405c7538c6d0b524c4a17dcdff18de31d417d8f349903124c339866d1a3a3624586886f0216220c6c14c0382ce072a479cbab0aae300c6a388f31aa5314e6c5855718a531f671e8db1185a091c14491bd0ee131be5f78d0898bb0444a0980de98b7114c3b84421884212ba62bcc6f18d6305c228877098a734ec68d8d8b180a361c6a580bd1756011c01a84510972091c7d84c259cea3092626c6f3070a040261ac98505ea26f2612c7711b65308e80b813508ae3c8a5ffc1cb1bfe05c46844bfb849e135c09a901708b23ca25f7c17902e237ea5f3c17902e234625f1c115021236b25e4d4db01412eae08581191a2d2e460b881771a252a6e22c84531b0927d60b881771bc923b671781ca8ec7002c17988e90ec61b1c40b8b9120f221640b182f3183a065c0cc912b024623ec9168141032a04fc8ad838f00de23d44fa93a908ea119480485cf153655b4476895d12923c725c8c81702c6048c7d284ab234e12c4319848508fe0d0c47d907908ba0974986931b00de0134010820b20160aec0a9819927512da68d38676902f0dac22f9079013612bc31983432332097401092f88d8f307440b845f02c61b1c0cb81990c0a411240bc67309611d8e005816506fa049c4e7863320f2026c1a1919904ba162e010806e86fb05941b5c45f096107d62b385c70c624eb41a0413580962e42005c135064e124c00581f51ade1b8c0ad815718ae0dac71141f5801604d42498b01024a50140fa815b02ae0764362901d02ce153432792f328722b0c0d0837d0b1602dc05d8bee8b17055c2c591ad195233ac64988170a060bd44dc458b82b61d8c6068bef18a601dc2c54b5193060bd44dd437d9a462ffc68891e5190107d6371800b826a0c9c249800b1cc235bc0fa8eff092635bc1938e610222037c37c871b017a0df45e481cb0aa6059c7818b5102be4c2423794991bb92d461ec845f02b22e2c257901d08fe153a0fac5571791) (q (ReplayFast.packedGroup 6 0xf3c47480d12062054a216c117021634420f9ce5519d23bac0bc842c81ab023406a81f3024e2a920f9c03f01aa41e418b83410416077c474845f08c212bc31592f681ab002c01f808d0e4a0c1c193849301aa049c0f9833b11ea39546b28eed19d23a547728111016a15e20f9c08d01aa049c01f81f3139d035601f808d0e4a0c1c06a8159000f00fc005849308be12bc319907906823e7472a8d651dda3b8470f8ce90482115c05a80068e4b1c941ee887f8ce62e2c3624807901601ba392c67301a91c2e25e92f48b1706144b241038d16040c07f81350cb616421b5c11129a6072a18bc04d0de503561a2833f062e41e4105408d807e3e9425591a70c66121433e8677284e0e3c1c8858b07ba0f3c19d86c506d6057c06a804d010602340a988ff035a50e482291dd047217440f440d5801600fc2558485234e19f4a13838f072211fc080858b079e0cec1b5815f1f4a124c3928807064e1c2c06a811101be1bdc82985571b9a3114671882f82e24d02403ce4f196e30846978da31ca63e3c22c80b30ee11c2e385842d02ce1cae98d81528e17358c6af8bfd1a1e34fc5d58459006a02e4023870a8e4b00fc8d3867d071e0c1a06ac0d51a5d1c8e49783e912851c2e12590428e0306248d646e797221c2c63b466b84b609841a0409381260cfa2c5c4ab03e718cc0f9806e885b044406f8fab085915e606f88070df915de65b8da303163942253c3d502e23722216c1cd05f702e405a8bec847f2ff48d68c7e84032f2c4b241f3804241e48cc403f807e0f640f9867509fa19a4892834504be16cc03783d9153623b418241f387b2026c0b284ab0962469c319843716620cfc86d82fb0ce2243c47691c6807f002c0f9867104ca0e241c8866b0cea12c410091e3060e2164255848502023e94193849319d23ba46b28dd30e46030437b86fd0e061c3c3738991047e387c03b817d115e473409885031dca0e54775805303ae00fc2a7423f82aa4dc462542378c9a223a100c1f309260c9c0058671072219d42588859071212ac242810104023ba472a8557047e013456d420183e6099418341f390b2002c1938493105e2a9c33784fd0cd207cc100831906260ce4080823704b2098c5df8eb51d9e35946e9816715cd08de1838ecf1aca2e8c61d4201905e07cc0ab8aa70cd213f433788e900162cc41838b9d1d9e359470f886f02263b8497488f51dc907ce55384fd0cde21640058327092607cc11e82591662098c18c83131d9e39546b28eb50202045c06f8dd30dfe0d3443f41f3954e13f40f98201095e18cc1a0858b2a51080655381f30b66161c27e866f105e2164474800b064e124c253820106320c4c18b8339020208dc11983031d6a3b3c72a8d651d2a374c12191bb022e037c37c872a846f002c4748aa7094e080431681f30b6619a43018b42840319bc9068307173907ce55386690cde216400585ad0b620804181856911d20c9c2498b9d1d9e359408980df0dfa1c943bb81f3095e3b84319842d219a3b920f9cb9d0ad20c9c253857910de4efc74a823703e63ad2100c5b10b5a15a4553866909fa19bca6c885911d2002c1938493086e12bc31586330906121424090cd068215dc38090ad2726181c98c8ddf02be0a8c1008e1f1caa374c0b48b0c8e032c4c298854f1e0636447968f2702261c02589c16700de2c360278051060e2bde7678d651d6a2b9c6e94aa7895618cc1a084b10af254a40ef8b310b663e74241862b234e19ec41783dd10b223a436285ff0b3e1174903482f868a0cfc3198317095e15e4a94423f99d239546b28dd3016a05c462e41d19dca359470f8dd3264a3baa005c2f3001608fc132866b0cea074417dc3d9095618cc2418485227a16cc04d90090bde1744a0c8aa683a30bec11f800b0cea074457b89fd105d2bde11f800b0cea0bec335826503a2264625884370b6623b441742fb85f621e61ec910c85f708fc005839104ca0bec11f800b0cea2644258862f0c6618ac1328af7067621e4a6a85b290f3117443c4af782ca0d0c2bc90db2332180c57b4991847e002c33a84aa90f318cc9fe887885f727f4037423f85f618cc11f848103a252f400584fd166201bc45388c30a32227a43cc62f0c4a18ac30188ed11fe02049cd815e85f70744a5e800b0b4226441e083d9095e109417d90cf0bb615bc90a8c3485f708fc005866903a20bec5df823f001619a44c882fb095e055c092815b161a21e418c8b128adf427c31b856e90f327e41a08b3110f215e499585cf224d2c3613e80a901110bee4c883d9047e53640e8800b064e124c17d8669161a21e41898b71007f181401f4b71aada103c45f8ef711e635fa17dc1d105f6181c005823f09260c9c58688790cd22d0e18c8b431626057c00e884e85f7124c19381d105f608fca6c800b161a21e418984110cd20bcc18b831306322d0c589815f0106266417382591f7121e63348b3110f222a42d942fb801608fc0e88327092623a417d815f027a04ec3348b0d241a2c4e90a8b130f190bee25788e913220f64005823f03a252f419384930cd22c3417d8b43a42a1bcc589c06711da16ca586cb0d11e62eba4c8c00b047e0bcc19f83450c4e097c27e8991224a16cc0378a9ba832174480449fd906e0bd44104991801607441a2935d16e123ce1268c3a91db180ca0c423f83a2) (ReplayFast.packedGroup 6 0x1de20fcceef1d2e0cbc143896c802f1a2c2498dc51d8e3b345c791c908ae1bf42578777013610bc4ac801683a3001c0e88493049a30ec19582a3017a1a2c25788e9013618144ac8d3513fa36dc7518b091d3907463458493095e23a483c809b0c0a256469a81f903a21e320fcc3e103f22a841d3923900ce129c403478d854630ec1958e8a83f305641f08aa12472013466481f919ce337c19688de85f3117c15086c30ce619bc2498fa10f1a39246988e5f17b212bc17c84810136260c4cb898a8f1b117c15086c30ce619bc3458007095e23a43c68d2f013618144ac8d351a5a27f45938d328f1b209c34584af11d2213c7d0868b0926026c3028d350f1a27f6319800702b20f848b189fd1541213e04d8958904f1a2c2498da31ca62d2472691c908ae026c25786fd12b21ddc719856b085d205eaa990cf0a322d423c6c84f18750a8e1248aba8543001c151866509fa1b0c150868b0f1a057c25788e901a218cc2418adb02c91e363458425000a0594553815e854713f436182a108be1e3448584af02c218cc03f881700ce209a150c2a304b62a940b282a102bd2bbe99186d495cf27ac2d189e88ef300e42b584570ef12b6e232890b0b9617bc0f4830707c2019c0a3803095770cb461d482791fe07a4139827906051e36413878c954f21bc1d683e1052e0aa434591ce953716244eb494980920114647492782ea05cc0b88bf10d6e2fca485c05104aa01ba46fc56b124d1ef63de8db5065e375243cc90b109f0cac1968e36904f23a43458159054e0c0c1f08607059e458c231880e8f531ea469883291a590a8612d82a104120c0c1f0925b04f2181c1d482f0902f026c18347bd86560cb46db478d854e0c0c18383e10c0e095413d840105e11d263a48e190312365a3b1cce91c3e05f46e94749830605f46e44725a682464460d47019caa33a40b88dd28dd7129c371cc91132205cc35b8cdc801f103400781528d8f237c67c8e7302e2379a351c5cb04f209c49d6403f807e1d22316c6052892377a1bac17f0d910c6604181ad02a50c5e16486a28403044c08881091b4907be37b86fd20a64d040f741f984021adc2c541ef9922339c66c8cc919be115c1ba41d1847a0904049c05100dd023660a86b7181d00fe01f816b02d231da01fcd0d02fa31ea005cbcb179a05dc0b98c8a800f00fc00383d90016024c04686e302c62c843638b69024623d455281d9157a23ec18c8199032e4ea49dc8304812721e4003c1f9007e001c04981ef095611fc258846b090a18cc31588e90016124c22e846f25ee1d8c7bf83412b76321c0e841ef862e07ba0fcc007012601340058493024a01bc0ec8195034606840cd940508d602ac0fc81d106ff1b141b5c64f289102360ad808c81bf0d341bf40d583022c7a049c0d5000e024c1838abd00160c641b5803f00160c9c24981ef19d235949b8916701bd0dae01f800b189607bea0291a716021b140918c1d11ea07ba18cc327024a0764037816700a204548d68c7f19d23244668867306d504565fe8c4b181630f43398ae7187d037e8e480df022a373206ec6730f39024e06a800700ce01b406e8163012618cc18c81d9027a1e3206ec00702ae0f3c1ee83c101aa18b40058493203a28dc06e466b99d246b462540dd80da07640b383270cd646b46538c7f018601d406e86f70e061c3c099850319ca067c0d2854d19223374362838f0d923b3a335c167064e306c5f68bfd1576030c03b80dd0dee414c38780a702660b0428285030f7a311c0cf81a50a9a26844a48c408c5b019c181866b0af218cc18c81570ffa1e322bcc25b04c20d121b5cae719b10c5e1c78b0083e7512c18140d5800e056c01f808d902e1b8a003c08d01aa001c0af81f3010607e40af846f02ca08f401f800b064e124c238846b062e3b946258e551aca2ecc776431787ba1b14332868b208a06b42bc41f980ce19ac31983190f1907ce06a800702be05940fc831701920f74036808d007e002c19381f30ce6216439241f9800e0354046800b03f20dac6748c4b1caa280c6e9436b81aa001c0af8317860619ac31680670c120c5a0fcc16507ba057c033803f11d2002c19386c50ce62164332868b2a6e181418b866b068218d412981f9280223fc41386b705f61bcc1b586ea8de732dc6108da30e02392a17dc2fb196e02cc61043178c66213a003c0d500da019c003807d062e1bcc22f84af090a11fc47f8c4d10ff07e41a046f381aa001c18b807d0de60564033874503f20e3c1a0474591fe12bc0698ba0800f035437981590e8a21fc1c7800690ff035437983dd011a00fc43f49cf9c12331c0be8db28e8b035433586330e89223e0c287488de7019c379809281ab023406a84fd154920be32a8b5281ab223c06a808d060e0c9c005815f03e6273c72a800b064e124c08880df0dee414c6748c4b105e374a4e7c00b1ac907ce24993091caa3594775855303e5223e06a815f02ca0f7404684fd11d21b14345866501a20f3ca9b888f13671adc487499182e205d467249658dee414c623934119c9243e47a87e086d7124c1b584a719b2339c1288c3a86d7124c1b5488fa63651240a946eb8d8a358c5fe8d2f18fe355c68780b900e610b40b8888f0d6e35842a986eb107d223e68783271342356c1a589b314361464508472595e60c4c57745798106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14644f241b78bb61ef48a787ef1452289451386d10a461562016c68b005904d63329439000613e433781250d16001c4858303280250ec9799265034200b601687e0820728b42d18a2a81bb0374001866f007a1e7206ec003033e067433292f2800719cc0018007026a1adc98486af099e040c33780dd0b4e06dc96f885501960dba0dbc54d026903763378007000604d498486af099e040c36180dd099e04840db8101090a12ba0dbc04f10e64c24090804f036e01bc027800704ce0884257815f02c223fc04a83e0836f0484027806f04aa203c0db41038242013c3458425000a057c0b08103240619bc361872910e620b604d83e086cb0d9440fc1e50475201eaab8fab23711fc62ed92350f7904d633292f30fe213e40018121026a18bc25747f18d8613e433780030242109400280dd026a0dfa3dec63b2a551ea608b933c8057009c0154035806e00ec01a8c0085f34d5c10d82f883ff04fc09d83e103fe00c21c2c04b07091e3623782fa84030804686810d1a611dd63ba816d02d237223bace1902e6365a28fc8410a3d1db60148e5c8e1730848d68cb68dfb247417a891886c307941b083248dcf1b9c0b4816f1bf51b9e6cf81751c55005e00b85768dcb33143728db085ab0b5437346e5831239c216ac9f5194233fc16a8cfa811b247c492895b0fe2246a005c00b011900ae01581528dc7196c41645ff80ee2f22069c0d311f916a62b29410808b056402245a7a4b6335c7d7442f808e2522214ccad02e2366a1c0c17919150a860f28030811b1db45e58ca50312365202fd2eb0605011643c87a88047365c0b78dce802f1b8c4c881791b9d000e00384930cde13e4339866509fa1b0c150801708521bf438588410046000c022838100be115c2278c551bb63bec046846b19d90e0683c849307021e34216c11108590e0601d8c0d18aa011c085877921ce220c618841710de3142022d079000e124c77c8c4f1bae042c022808d103d01163b88d68800741e400388410926045c21783811106000c22b80450b4e37c42d4846b194116a69b890490e36072c4fa86b717dd169e08b8007011a169c23285cb0bde11ac2378f2b25e605d42a98b5112720b8ca4e45a7a0f21a2c67f84650bde169c66789f71f5e500486645a785122c9c4c1898b19e614641f087551301011608b8c1718d601140e5846b124d0116249871b0df2472460240038eea1c7437281cb008a023c0018806808b220c2d3804508d6304a2d3c88302ea249c235846f18d10e0683c800707021ef44278ded0b4e16a440f8a6914e602742a985ff08ca37ac2e585ef0d6e0bb461a484f822e023440f8cfb08d611bc7908f25097a154c528481f8b4e16a453994011f5e11942f78985186a0a241138aa519951ef683c8c6708a616a46318a690aa6119c6324381800e41e4217811709260e043de8ded103e0a246dc8faf1b82560c4698d14903f3e7c9e1881e8f7b045c0238f9f162e40647da85dd05121d74072838314b2294c31d93871eb10e061c08c10885f26ac42784a48703011c80c8175124e11bc632402389261c2c0118e5f17b234c2011d07909261c2c3de842f1cea115c6d88c2d08ca17bc011875920924dc42358cc48047017c83c838307020d341a58e4700463ebc35b8e3d20620a247e589830a32262a217c493085e30244b3878c90df3ebc8d9478d8eea1e34413442f8076011c086888321ce1dd436a8417001a1b943b9808f085e30b4614856b23663ebc60f47bd9b5639dc3de85a70b5211942f78985133629cc427cfaf28011ef60868047184e00d47cf82851336496c3de8fb49083093c123824d03f23a62046c07302e23ea4adb871b05ea49f2022cc0d17d2045c022901902ee05e4046482780761b64372808f100f003487347bd869a3912385c0bd016e02ec5f58c27181211bc2358c2b0e1630a23bbcc0b235a324237ec429002e0a8436186730cde001c0b2815f100e1bf47248d571b8a3b343bb824b0f791bf6249851f0dfa045c4138d631a1e2ff46ae8047006a115c5774827892600dc3bb8c0b1ba2372c46984570eea1b543c6c6e523d51dde24987710eee11ac3c6480785f61194238846f0bde41141d483e08f7b07e4744478d818247243b8877708ce26444b2855325a51dde3bb8edf089e3b8a3bbc45708a63b7237ecd2f1c9a368c5848e528a3f07e40e84429800e19bc33984fd0542005c0af86650d161094002886f02ca0eb406886c307c21094002868b20f210c42f7851f03c24c747d7909506da10a4018451f8bde204c15c8273064a00c4033804d1366287a253c9f7041e0be62b3863483f308f492e824083a309241288e92802f0a8436184fd0cca19cc337868b0926117c17c8017085a07446ab8d6d1a222bec6b480bd049e011c257809b0ef225646a041d1800e0744126868b000e124c25788e9090a120404d860512b234d44fe81f9094e35d45938d4a894f058405e84570eea1c740e5884102ce147ca3a804702e60ed43bc8d4283f335145938d7083a31a2c2498d631a1e357457c8251008e12bc83c809b0c0a256469a8d3f0ad61de44f480b5065231fc6ac804d15420f8200bc20103a2005c302809b0d16001c24984af11d2256469a89fd03f2129c12782471d31129e05e8883094e376c77d935108ce3c02253c0bd08ae1dc46da87bd1096) (ReplayFast.packedGroup 6 0x413c90083068dc72a3c40b858b8b163bb2194c9251aae0ca469f46af8a9a005c32794770416026c003860520c21a2c5df816107c223a41d38d348417153410546a390c6569a316c78d0b2b02f4649457f8afe05822c5ceb50b123b922bfc82d02bd10be2f78273057110a62e28464882f02dc4494361869e0d3477b43459bce370c1a48ddc85db260c1e489e685c319e41ae90b283cf0d8419281e705d50b7612e90ee856732fc214816b02d232620facd6509423b82022c9cf008a32cc0b88da08323545477640ad84be43ba022c16b02d2328a016c5af00dd005e0568129008a00b430282b30d1607d444180030d8620f445b866f0ce641141f1801721be0b84443912d032205941a28d3504224b044ee896d05ba51b44f74191805a02b40fa80030d8619bc02288830d161814822801721be0b84443912d056619cc23580831e72510404e83e3123e04a41f08ab9053a0b7417684171462286c5378a5904da14ac0c84417a8da147451442ed930e262c395898485bb288c525897d0f9a291214ec93312822464a36892e802f1814022802d015a07d4001904507c6199415984ff1e6e041c36186730cde22dc48f888325f61a2c23a82d3089a46cc0688f970b2a34d42f38f9d053a0b04116803100e205941f0832706820c2405f80171972093416ac3830eae1d64829904905aa02f4051808f124e2fa216ad3f91926023a14ec40d211e21820fac02d015a0114302868b000622dc3329045227e0ea41da90df08ea0b4c69a8164815b000c27f81210c0a0114822802d2426247c34581f5053a02b417080d31a6a057a14ed2af02bd07d6022860500061b0c82283e309fe048408382b3107a0c1c332802d242619cc337868b0fc20b4c0fa820b08be118469a808112ce058416e86a307c210bc8d98241231e0d0420b8309017e162c4478185125a1b9c21480bd08ae128487342398a3a145c4a9420ba426057a0fac2d30d16057c69a83a702c102fe49989411232522c49740798c660dca022c46f08ce000c159883d060e247c361802d0afe4bec35786b70a821814345829d008a0bb493185d30c5901163379441060e484c33986e304721b942b385c70ac24e14a9888fd041611940fa80bf02b201e4960804515ce0b52372c68b0c5a1184379429d80061b0c3378467288211bc159883d060e00b49098673123e15fc97d86b70a8218143458ae11f9e1ddc4ad88df24ae0a7410486eb008b011408a8ae70dc91dde35b846f0566000c41e83070c0a3f3c361802d0afe4bec909854102b21bce37986eb822a205c37546f3902e1bca2bfc6b70a8200b400186c3242611bc983800b0229118e61f91ad19b1102e28e851714c907be725817f1c01045649989410a3624da016c00308c61534932860505661a2c1b58115027e1ac40d6815908be11843f0883d0cde19cc169857d1a6a0d147cb859b00590456159836b08160c0c23181ad0d62050409e813f0276000c36188b724ca21e42a6816702ca0f84193891f107a19bc33987e1158a15fc2cb833915724b8440b82fb022a1ddc0f791ad10f631fa231c8410a9a1814159868b000622dc361891f0ce60dfc27f809708c21994201840b0242118c0de80d302c218cc97b83e12a2e0d022bfc68b068252fc8664463837a013405580d30c6a4e7c2eb429d8bce15fc896829d08c521ce5f788731941003e20682eb001e174c0684967881a0a0c18e84e492cb0f3c206908f0626521a4adc34511be117c8964345867e2d841a242b381360aca069c6310c5e034a4accab9067d249606e832f06563a2248fc06509fd0ace001891f0566059441e8925208a04940ec819702c525261688304924b181c18286ca923f0acc46fc16502c6159609293428567026c15985cd0c46237c36085630aca1134001883d07b226b4182891b85ae3dd246fc8df02424c240af819f03b1237e0018673107a1adc15985cd0ba64a141ec95d713590e16023838490e705d468242b38566056443948d3883e4752439cf8710e61a2c00182b30cca19bc2f7860525e64bf43f787e123de165c2324883a78a1db243cc12115e521ce35986650d160acc06885ef273615342a08fdd02a50ace3028841053e1a2c15985d69083000c45b815e8047008c0ba81691c390aa61548fba8a3f147c4208e8904963b32437c5c50ba21734a3582b88f03168c3c0857280f318c419e8923127624f403c8fbc909f0b0c1638cb4901f24f42d1893a8e57168c7c442ab804e083214cc2990556175a15dc5c70ba60aea365c5c50d9510b647f872a840310b410047ef853644223decab906811e7613382e903be083a3a2c3ef20fd000e33980028e57548401846d1a63e1caa06ece8b1d8a0cb46ac40038006049406e81d88b4f0ff48b540dd8a9a0372158c4a7263a22a20dbc2b126d904d64dc85191375037600180dd0d16001c33784f90cca00f4a1c81350c0a4bcc91c92650342065c01685630cae50040eb8223036e0f840b18d35012e0a0a0dbc007000613e4332923924ca4bcc0d0802d0cde500432b81d7044650e490b803d2aa2026c14286570ac6000c979819707c648e4a9b8a3724ca1814a1c81c70d1613a400382b50782204c2f787450bae0c2413481b714ee286ca518a3114b229941cd864d08fa25443b241b78b4e1ef40db87e524a626ba2d3c9e7090b)) (q (ReplayFast.packedGroup 6 0x77e03f81df0342057a0efc03d00fe41942a4853f02ce057c092819d20c21e8c33584e500de01e49e084650dce22ac44785cb1ede3f44415949d066e1dec3de40798ca619e42d88488807b15241d6866f00fe199401e804d0342066c055846b06fe034c27386890d2a077c4af403d875a049433285490cde01fc03c868b28921ad47fc803d121e1f840ce8067098e1114489820527821b9c55c83e0840b165c8ea8203040a0f8203cc3ad0cca1524337807f07821b14aaf886f0d121a544af938500f2493c0e280fb099203dc28f863480f31b147ed895f0d1219943378549038e14fc274819d00f2019c41684c7088a165c23491d31226221c0f5826907c6156443085dd051e1cd439e8f730f9e16fc30785f5146515661f187a5080a55b4447855916a11e9635e88930bea15642928a27245e28422acc5590f4a5422416c4e71eea18cc469840f24b60dca28fc6c52abe1a547ed931d064a075c0f28266891310e42cb848909cd139642f88d11212146c47843ad80fe057a0ffc04d08d64bdc27383a70c66288413984e4838306ec26781c080ff056427c807f20c201fc1d681af034e0134235813f09f6194c03784e70c66122433c8b3103fe2c8c19b43ad89f205040ab815900fe41842a4816706cb20b43d1855320be29ba0e8c2010ca611d427381d1085216c459143399db6374c1a58ece827b374c4b78d6480ff13e403f81ad027a1964a2441df91a628840ef92f6827b1b1434a86890cca13ec337807f02b221bc0268015027e020c0d381af08ca4bdc057813d0506077c469407f82ae01fa0fcc1f90a3d04f6aa384e700de107409e407f89f201fa078c68f226d01fe07881a907521524337866506ca019c03f8445098e11a419c868b027b019c09d813d002a00c431a81e503c2099a03fc7e12a9601fa1b2c0f103520ea42a480798cca13ec48788f500de3dd4273805100f2103a129c15908c901fe03384e71eea18cc207837304a608844698a2100fe119219cc6c50d120ea409d813d002a557c56b863503ce103a078c54927ae070c83880fb01e2134c264866f22a6032403784751eea173c2e68635075a0d941338339263922be1f288bf1127293428b8a66911f2d44ab685252aa509064c782f508c60902441c2e721e2434c7dc8fb7085200bc8ea487380ee22ba231c4630a2e14744e544639392146c4e642f796a2554cab6851714463dac4da42419352271c1a889b0847f09343d441d185ee118c0e8870b070a08fc01b824119ca3384673855308a63e12120d1ad188e302c6248c4308a621da0e8c24124b60742437d1010d890cde9e0833690c7387c6b28ee525d23b82430c9831302210628b897c905b331c8d68c2e8f7738b46c88f031e5a044c97487a308be3c9a3d1cd07235a31ca3c6d01d0a9d1e0e98b841d0f051d764ae894b13451d6617b87a908c50b7e16f8f9486df496c877836e86c707040de8363081d1d5e0ad846487670ecc20846e788ca172c04444e5881e13941414203840647ba372c03721410a86029930b088e0a8235eca71130628a41528a128c5b1eec30745958bb217744c24585925e24644919481127505a60f58818802f005c7048db303023a0a00bc01702d205bc6fe457b82f205d4651408f8172023a2bbc13b027a179c562952303ff04fc1f0813b027a07fc2178030870721cc74043299b663a0c0c58cc685f725dc7b842e585ca15da17bc59505f50b964c893f71b9d0aae08881171add005e6d081751c59003e00780171f85008e0118dd88417549473340dd865203720b8c99f0bad041e9e083e08147267c2bd85d6801f193c10580170d16003ca7686050a821af4083812709fe23a405141078416003c00b94ed0a82193c30286bd08c2117c345810702e21614051856311d220f42d94171802e193c33c41078c9e181435e94ed0d1619e404d80a30ace1584a9440a388c234d41da8dde806b02d405c8bf6801f005c155820b0a8253b43ac8fef20c222dc237883d09fe049c372862d0eda1f74160864f0c0a1af41f1810708ce4c24094868b11be1e341f083270cf2003c9358f9701a2221c0a982e500e200d41c2898f2aaa0a743808cef02e20bdc1c187570eba414c80b80a30dcd1e36900938527811d6632780170556181435e854129da13fc105868b0eb21034938906109fe049c41e88df0cf203446ef878d0bde39e45cf83e08eb3193c35e83a911bd0aae10582ab0aca0592155c759002e0aac10583a9000e0cde83083e085c30eb419a42ab85c219d400b82ab04c61b9418242ab8a82005c10582e10a9a193c34594770c0a119c19b82b50576097c1558fef07fa3f3490b9126855703446ef8153000e17a41554337802e082c2a686050c9e51dc34583a911d220b2170c0170c9e19e427e820b0a9a0b84130830526364c7c2a08fef02a50b8647480170416193c33c94770d16210415a8b2105c21e8c9e042e18cf20cdc17048418a82082c00b864f0a9a51dc1d4868b0d7220b62f78dde82e333f40b88dee8f1b14349ea47778ba2171415c886f2639053e0a7832100610cd619a83e08eb3005c395c64f28ed1abe08890628417005c3579307116e53b49f9846f0416118434b872a81330264069829e8e57117c08a803f05661284379ca430dd7292c28c8a408dcf113c680429f8bde0a7c2eb46e58d16) (ReplayFast.packedGroup 6 0x1bc0ac838f002e15fc03f88c7011a255a0dfc46d099a34d414f83ab0669021e7af808681330c5c76d408789f2077c03e803d09f6076400d84f9010e1a3c272815f0da20e3c04c413d89f6236c1ab94e0810f13ec00d88fb010e00f40ec807d0ca613e4272838d00de057c96c825d01a204f423580830162139c4678153144209ec0f4413d807a13ec0ec807d09f2057c00d84e5071a4b6403788fb0cea454c339865303820f4c07883a9098e2234371408780fa006c01e84fb03b219d432984f9098a1334272806f02be0974078876d05c247549e0407f8472251428c894680fb01fc00d40798aa624e2038c55326990106499802b8a2e24da00dc02b003601c47af845f1156026c04b846102b200f427d81d90ca613e433c89f91fe201e41e7807d244a16cc0338041255e231c0028b0b175a2e6cabd84a111e5010634788ab0966021c02084d10386173423a404181a6005c46386fd0081021e7af84cb099e034c46381be80fb2a7401093d280f30f84272806f15722cc2038c02b003641947af84f903be00f427d81d902be194c33c89f900e2051c07883af0752132426293df01621b1c1b240718cf227e40ef81d90da21db412f8079087210a49e0820500fa034419383410626054c96c83b30106266403840419d2a04f40208ece80e31b1c40b8af68057418400dc03d09f6076432984f90cde00ac22f815908c2025c04d912d11563d7c8a9801b0d8a4d3c2a383e300e218bcaa380d311fa134424587e1255e0b8c977857f064e021c0e88005151e57043ad85530942290a0e8cbe1174e2c145cb92cd081623ca043c92f017e0c3c49540718d8a18142a3934f0d1613ec0ec865305f6175c4878475074e019c263857f157218d200dc4fb0cde00ac8a9845f225a026c04b846102b200f40ec865307821a241ee83d70d86006c31783bd00e2021caa388fd0916104435e87450a5a2f02043c4cf08de1a8a038c3bd101623f4245892f20fa074200dd1531ebe22ac27d81d9003601c404381c3030a0e0c10e810315ce0c340ff41c389f6070a043c471154a4bdc7b882fb05be1e72038c92f1272201449189431232202449b893d127615d490d401ba2a622ac27d81d90ca613e429084c50996133c23784a7070a463c00d803f00160acc25083e30822293456b9509110a214446b85751049006e8c78385125e248c4a18919127a006c49d402b89f2077c01586c5007a13ec0ec815f00e20ea49a7407180561b149c0803d09f607640af86530d16034427c82410eda054c0388083010e4d3c2a386050da21f846ef8887047a13442f785e700fa080465c82e512ca0c9c16082d4848300f427d81d902be194c01586c50d1604a427c8f5f269e18141f18ddf0bde0a72015c03d0cde0f0434a83dd07be0f5c36184fb03b2057c3448f5f005507c615681f107d628ca10ec10307de55aa0ffd2cd15ce040c1ce902f0ffe2db453f8a79170e26320e8c80f0b0900ae32980d1025213ec0ec84f900561db40a98ddf08ca020c8ea8209047a1824234846d0826074496c8347043a07fc05582ad03e20fac4498a38815702ac76c421d8dfa1d6438541d183a20b940ffc88f05ed074637e81d08387013ca7084c915ad041e4fd839c81574ecc72540998d1217242ea8aab07c101f64af8106807b13e404c803d00fa56c40ad804d024e19cc336867500de0e3c12e81a303360654026846b0156139c51088d32a4e0cda04cc4f926f600f433a866d013201f4093846b154a02bc8a988fb20c20e3c0e1809b0dc5070e8308549009a057c09f81a70aee122419b40998ce600f203ec4f900fa00f433a866d0ce6056c093816703be41849bd85490cd61394037838d04ba070c04c81c111a6134407b824083870f4c7e8881683830e3c33990610cea19b404c83e1040612220dec4a10ef101f601e86730cda01f483281590a9207040de84c909a20e940ff407d807a049c03f86750cda19cc0b3815f028204fc09d8549043a1afc0e1907101f61324556824100fa19aa120c38f04ba0f8421783a5213101f61e0888300fa0f64859421d82be06a401e8549027e050403f86750cda13942bb8489013310a43398127066e308c23a407f8ce6418203ec98f04820bd42fa8463138d00f601e815b0ca601f47df809900fe14fc03e803d08be087423580af013606fe40b81be843b00f42a4807d00fe14fc0de84d12972117c0b387bb0136223c0dfce550556218a04cd06100fb00f410e81bf02b601fc27d865306c61a2c91c860528920eb4026846b00fa2a940d9809909ce0f84319887f14410eb6302944d09a211d21b1c1bf0d8908760df854b0d8906fe01e815b007a117c45585490d2a1a2403f81bf009e134c26484d101ee1b0c0ff81c100fa08740188a9525ed07fe0d9836308ea173431a41bf807a152403f81bd037e02bc03e804d01a61a5434486530d8607fa1d2c5cf08e90d8e1d28f7506c508162e4846483bf4e14009403d89f200f203cc5b10cf100f601e807f0a92077c927815f024a01bc3298205033602ac235807909ce11943198a210b9619e44fc825f03d1081603f803d03be152432990650a7e059c0e280fb0992134407b93a908ea3dd43008429084a17c42e785c520c219ac40b8a8f07b20f4c3bb82b9115207ac7d78205075a22bc85543ad88c62712102c5d90f01))) (q (q (ReplayFast.packedGroup 6 0x113c22a8bd28ef3006c0074749933e3f5410847438e921d0a3bbc0b71785164e1a78eb8846b164c11a4773aa3a08ea3a4c2c30e9105360a68a3a854f0434153476da942103a3adc03114425402153c34b1045098e1538f8104c60c1a3acc02d27d513ee27d806e8e930b1c66947439d5e336a0b8d22504be179c0b8473d824e13fa39bc1ed0bc20a4a385c0f5025d1bf61f682a929611bceaa98a628dd70bd44da46e78c9a142a148c65f285a4c2c223829082a305449268abe8dc723fc8aa44c1a28e268427484c083ef157c0fb46d384de0fb430d46d1a3b62aba35fc6510b5e088c98542298ca216bc1144227844e16bc9f546bd823e4812358c65f11da206a351c3e91421167e2d0882e845b180c116859e8d2b08c4734467d8c7218ec4f0465b8bce196a335c60127d5196e21b93d286ef4f8c1bb46379e22378425b8f128953188c25444c381c2130a309c63b12f5183632892228bff193418790568bdb2d44536406387da018c3ed45e9886e2a721eacf5707a907960f286e88b9f0b1c1648eb088eb17341698474845308a498545c9863648fa226ca2914e20fb44dd43e587ca3c1a210c44d1e8a1082177c0b305dd169e121824d1d6916268aa831b15420efa2c2caa91ec512a6318862f095115ee18395bb04c7098c33e457794b228941e289e28adf442c3b6895882731bdc3878138811309f404445598caa487a2a5c01d0042026c1418d34837f05e40df453f81864de4a0a451f8cce047c99f436582d60d92289c0b309cf21cc92192fe899b0d2c46e44cb924625041e2892e898f2f9c64244c58aae2f6a253c45d29ed122e2ef8637233d12266b9849b093a35c2231c63b061a1b4a222d38d1c7217b21eec3dd1d3e25547694441a4b6267c9dc442b8216072a1eac3ed1f890e1e1ea83868817102c50c8a3d12c5102e50c83e9081510a618e86551151102e1fa893087bb0f74622828d1d1d0f761458287186d0f562a885531cd90f2e31786310c52188c25482d8877b2f7c2ab8b5c87671574343830d27de3d3a1d6c5292ad10eae59787aa874b1a1c59443879cde155c78c43859eaa1b3c309435787220e1a19bc357066d0e0e1398030870312043c6851486db476c86b4365816a17fa1b1c9e5079226021abc5510aa6398a19bce650aae3c3a19aca6f14520f144f34217842e35441628c8286530014212809b00250c5e18b8766864b1fec18bc7b105ef529c7a742e19be637fc2c48dc285b3102c37542d78bc609b436942cd800a115c2278bd6855b54c406942a9a05e4e22148c22f0061087e90e8980843b0fbc51841f78d06190c871902483931bcc2058a6f0a3629720e2cf5f09f2006c524801b14da006c28b8a6283771474536408d945e0fb44df40639eae200a02fc7ed102a1fca00dc063118a006c02f86230c5e018c2a39547156e001421295630c62171c232875702b250cc1a092ef0afd018e00d805f2ac606ec3708005084a171c25986c52202071418384650eae54c4033823d02b223f406984cf2b2e03dc0e4806315e202345aa41c9855a2d6a0ddc6e1000a10945ba86e10ac2158c17082a900a62f9448640cf92524b0c49040bfa6e246d444d405f803602fc0e2890b1fe20bdc2f5821d269e1a2417983c107ae0f741ef9061060656ec183805f03ee194c27c866f0c120bc41b68067043e3f4c134827d1442165431a85a9064a10e406784650eae06ec005808b0392183c3e387370522246210ec689066a0b3416c85d6838b440479b40bf8036071490980bf269e1b1417b821d009a0aa632984fb0f8908767af934f0d8a1b1c19441c5803602fc9a786c505ee15240e280af23b60cda0e2d45d038902fe17b801b017e0d5c0368f37024a476c94d82a724022cac5af8acd14062baa05fc01b1ebe08747f883e305ee07dc362866f0d62000c2a382a9060650dc89f82d71eea484c26391d311ce0c2405f831707050d5e00d84f91ebe194c27287c4866f194c02687c485ef006c26784d105ee1a242f583df0606017c7ba433587be0c0a194c4f902290c5e54785a3259a102c52242f780360bdc9a786c50242013c26987c485ef1344267801b12360c0c17b82a98d16419435a82a885ef246c18183d3082603eca5c9001081d07262fa85f312c1018e0028457000200ec2b08563259a203c0e48063167205bc5ea42ad8002001401d8b0717ae044415642e18c4613ec47d8678810f1d2404342df917e56bc6384185830a24b443a817507010b567ce83d91f5d0aae3ec88490e11018e02586d500c61dcc3c282aa855b012c1e542ab883210ac220429d865215eca784255816a20fa120c5f511c108e604b860c837f04440df414f992a32ea0a6c14d029d087612a8948830b04a40c242058bbe15ba101c10b1101073e0b681ce81d7042407542018cb6169a0ffc25d1649077e2d8820283a3013457241c38bee1d0a0e0c5e90a2506fe05c9396830f1974569417f8d1a2b2a09ec65d15a1041e76d8e1f030e3baa046c4a125e9021e66e8c9102fe329a03fc3470f5101f6a3083d5192205cc65b403d87de041a00dc07d003619d433984fb09f200f40ec808711f63d7c8a9808d00fe13945478159012e2f9426880d2811b1a3c272806f02b20e3c2bf407f80fa006c33980871ebe19d422f912d08c200f427d81d909f204f40df84e50136) (ReplayFast.packedGroup 6 0x147a262c0010ab1129e00084a6895b000472c429980020a62254c001243d126e000925081e30004078448380024cfa17dc00105f5028e00080a2836f00040db447580021fba14ac0010529118e00088c6886700042564427800255121f8c00115ad0f2e0009178877b0004a0543b3800253821bfc0011bbd0d7e0008fdc86bb00049cd435b8002403a1a1c0011f0d0d060009200867f0004a4f408180020202068c00101a10cf6000835c8653000490143078002481a17cc00124410bae000915485d300044c942d3800234d2166c0010b210afe00085d68577000431a42b78f8e183a156c55f226a2362151c43311550a864dc83f3142100a6014802f0fe9094e1fa92468497131c69c4247848e33040bc81751939091e6818e7c848b26d41f88a0c847f00049998410846f0f1423142278bfa1b4a0fcc5fd0df907ce2c2851083a718fc1d940db8216036a0e0c68d03810746241910e800b043400241bd8a56446208dc603044d037e31f864881b705cc0e940d38c0a20a2048c24d0b8101561f38236808702f411f40158c4e0a82009c5e31019001612180de8003001421285c708ca171c02a869d002600040aa88e920461392009c0010c46174c2e380550d3a004c092806f0086005412d87af242607cc36240158026010c3378055002a00042e3869d0c620cfc4748add000a174c2b085c702360adc9608aa3048e4a1c57e404380aa2b7400a80010026049403785c70d3a188c2e986310f8a19e412f80da802b0004009812500de01542e3869d0ba619cc1ab87d10121004e02a85c70d3a00040028425037a004c4b88ae900da1194a98815501a60764561837e802706f402a85c70d3a00043118c1d00260984362944b0609004e0008c1d0246214c02a85c70d3a0ba400a8add0c5212a400284250b9a174c31885610b8e0adc00995310dae3df4069804315460d7c561824717621d0c17589c4837b00043118677173219ea048c25d15ba024208dc005084a188c31786290ac2159c10782f905760254ad0815511fa034c47480f71079036e19e8091856e094a02ac001000a10942e3875680871f6c0024001823600040e880db03f219bc0de8051048a014c16680050076010c02780550b261b5437c8090848f00145b3856b17710246963805300a2013c31885610ac656541a092c11086216c42e809124f62ea45dc8b1d160d09161238251048a2dea123cba904862e220dec0db03f219bc0e880010236001421285d30c62171caca83410d3a004c56e87af02c21d2c02a85930d4e2dfc84587751546001457e8b67037a2ee20fcc0010c463f5c0e8c24b0003046c31881d1067e15842b380010652083a000c2470236171c34e81d1000a109406d866f03f2174c15b8000848f046c0e885c70d3a188c2e9867925060adc1238001800a158447492c1109a212c4f789e913c22b748358ad9084e2d3457e82d90001074606d85cd0ba615842b181270cea23ec0e8838f06ae22f445688b5154a42fc2d19293106d074608d80db24de174c2e382b70d3a23a439e8f5f05b20742129caa3177507462b089e714de29a484689828237036c0e288e9123e13fc0908005084a004c0ac82ac8003001401d80010d5d036e08d80db12e2001421286310b8e56b40e8833f25064b0434e8ae90dc2019c23282bf02861eac24489e083a3094c08dc1610236036c4b88ae904be07444b88ae904be1b84002855716062e945b78b9509420cb4479411b81b625c4574832904b21b8481186230cf6173431785d302361e0436185ed05d65274237846b0f7a13742984263a75e2a8a0e8caf10f0a2d2c1518b448237036c311867b12e218c4598878107c21b148b185ec81b700143ce811b04c619c406d8b5715e21e145ad845505a61d2c1af81d1156a2d1c56a9299048a02cc41342d3800a2d5c22a928916220b4c4ca8b5481b7046c129816504c619c406d82e986521f3a06dc0db04970984194830681b7046c13182530e964a24318834305a61dec338824b01b60ba42e3869d0f550ba62e98631029604fc56e83b705d2013435b847481b7171c34e832901b6229c56e42e98a62153c26242638ac2188caba867684a7171c002842504a5046e0b0811b077a19c4ad68005084a15842b382e9220207fc1318785251e2912131d5ad000a10942b080010aae2de45818b3b17ba2dbc25080c32b8a15ac13142e98236408c1e5426391aa425a08dc79d0f7605840af811b0b8e3f6cac686c32202001421286230b9a174c13187810bda42fca9880d306be0ba4175835b1521046e81180012b5a001401d84250ac62a3c272953101a623f408f835f10a62e1408d82d308d612cc07b929926ea04543d18b3a8237001401d811b0ef6463424d90428f031e0400247bd8f7a2cf23ddc7bb00091f6e24d84a116051f3e00284250b8e159c12e93ac8f7b00145ed906716091dee3bd800484970154002842517722bf45b38b1b0912092c3b847bb96ae2bc48338b2c8f5718c41a185d30b8e0adc55147a5910a21341e288c28f032e54ada8af8848f1e04ace824716c91e8e0b58ae28f3b4ac495f4785800a10949404781ab3a2e3a3bac049008e2c522c9c5931696043458845938216045c58c4345868a0d2c2c945a791fe12aa1bbc5a7179d07be3ba81ef1b450dc61bb837086c33afc1b08de68ef7)) (q (ReplayFast.packedGroup 6 0x4cc025803b089e3e1204cc129005239541b38eeb0aa6140c2888a5c80af3b9401c81671ba6043402b8e550132387c063809d0c2a3baa04ec1671caa026470f84f71ba602d48c98dd3096612e4774883d0dc63e6c37b40999caa374c01c8379047a059c04c8eeb035e06c46748339016a1ea204cce5508c200e408681670aa612f404c8ce9035a3b6c3a38202813301b435e83191ac9015e01c8dd3021a3b941bc816700ae33a404c8e1f032e066419c8eeb097a03b438486f126821c0204cc05719d2374c772803902ce031c03b8099034a3b6c266870520921c449b886310e46312a04ccce900ee00e46e9810d077d015e01c8dd3021a3b941bc8167034606840ca8eeb0672387c25e80c701da1c1438880491896117c77092e91ac9012670f807500ad00e6767825d04ca027422f81911dc2076c776806d11f63ad401c8ee5083243ac21f40399d9e099404e825d02ce026472a81db1d2a00e403688fb1d6a012411e846708d63bac6748553016a1b547c241db9dda115c099c45f1dc1027676780991caa097474a803900da23ec75a804904ca3bb4625809d0eea04cc77581b10372387c67481db08a61b820edc0b9047a1b348298bfa82673b3c04c8e55189602e412e8e95007201b447d8eb500920994776823d02ce04cc774815f013a026472a8c4b017201b40d483f91ba5027604c8e551896097474a803900da23ec75a81db04ca3bb411e81671db60274674832f0daa0862197c45309ad086605c8eb500924062099c11908b215547c2409d81723ad40248eed00e60b2498286ef0e5a482c10c8347069e161c2c58dd30dba3ba408c94a4813301b447d8eb504ba059c04e819502aa065c0ab8ce918960f4404c409d872e00a46e9806d11f63ad40b38e1f065e056c6b28c4b021201d420a8eeb013a140c674813303421c4c76d870701cd10560148dd3034606946748edb016617ea197ce1f0052374c12e8e9500da23ec75a81671dae3594197917310f60d3c37b8edb0e1e06940d08eeb19d2140c43943bf81aa3baa1cbc0291ba603046b24131a37e1df2083c32b1dad015e70f8eeb020e4dba014c11d2afa32346748d65023a3b6c0148b3702ce064c0cf8e1f1dd6030c03b809d1dae0e5c09887130e2a1bec37888c11d9e01dc8c880a700ae0b24a0a8eb5064e4d1a04ece1f00ee030c0b3815b189602cc28181330e2a1bc43924029823a2b7c04e8edb009e387c0c180290ef60c6c1dc9527077e172c1408b37033e03d401893a9083a1d5a014c11d03b23b6c027819f01f63bac994802914a229c4297946f14b900a60148a5b0a46144453340298a4a14a41f68a4f136e00a420a477b925e28a40cf80fb1dd64ca4512852914650a861508a668eeb1b5472a474b816a4da412a4749aa7a1c72391c15b1dad1c060aa8c4a8dfb12f426b46e3892647246b246d7a682312a357c0b51aca4d4434cc45f03e9169628180752a851186774805d1aca169467480b508c116960d781a71dd615be6e984b7021d1186774813f0ade359424e81591dae155c02e8c5d064e118434c83348adf3ba42ab811900ba312c05c81cd0e32414c2b7934119d115be38e9055034e374c58784d788d63b921fccd6500ba555c18cc7190e361c0c37c87d926ca47220bcc0b5023f2a94674405d838e01743808dd302ea1aba041c4731dc901760b383f900ba3bac0bc816f02f633a470f8edb010603249bb8d651dd23bac2aa804f023e0c6424e89e714863e942b7431982b2312c05c849d16d5047e6b28ecf01923ba4775855506563b5c1d48319093a3e94521405d87f23ba42ab83f91dd2047c26c8ee51aca00dc1b3845100961b5402e906286cf02d427b405d87f2047c2598d651dd2127402e411f88de0fe477486e302ce169407f811f1aca041426b8ce9016a05dc76d836706ee155c36b46e388a21b862338ee48daf00dc36a90628b4b03242d243f987f24c242d2ce1f02d613de2378ce887f31b5c76d86e10242059c775817902de33a470f80c9207645748ff836707f2312c05c84f687f34abc7af83f929e513de6b283771dd63b3c62580371dca012c36a855303aa418c38d84f708a6113c74a8eed0b4a3b82370c6d71db6059c8c48811099e387c0b78eea8daf05b40bd8e1f26123baa36ac1111ac91b4e2a98eea8d7b154c12a46af88de3baa353d03d28351a8e19591728c970c8c0a190d884eb0f4c13a87af2016096c34783410609192613582f503850b2e32582ca8b1327644ea89db0f2a275a1fac72307ea1622278c49d09e118d602d81cc8c630e5c57640e7818e0d3c07345fb83120d3c5c09304859717ec10a82ca8c5f18149f995332985120e85a84828c53030425080d88c47013c85d460f865204122f1c6530779175e21b90ec852350b402982908ba71fa42e58fda8883110492d825b24590f3629683ef078a0f342db87e50fee3d4a077c313228e03bc27f45cd8ca611fc15d45c7910a230c1e388208b8340740a294f9070709dc1c145ab909e16aa2c9c45d057d16467b18114821f043c06087d9093a47022c4c3e714650ab623e82ac8b0b1a8c513456b87da26e2156c64d0559159e0728a1a853b437c14e45638abe09bc3da400180021d220b8c00102e10a7e000829e8ac3000435e455980021b8a2a5c0010a95147e000858889bb000499944c78002) (q (ReplayFast.packedGroup 6 0x1904a1440db866a035c06d8aa30d1a2a044f788c31ebe0d04a3d809d0aee27042658a4b07d617dc295864108f203e42a080ec81f3132ca6586c5082619145e290e481db4f0c81893c50c0a070421c40db9462035e05383c50f4a2a8c04e8335018f147451140a7814e27844f7851d0669029e04989e5109a2a8c04ed0310d1a4f0c2e084a6813303ec4b94093866a14644f740838136020a044c09b13d2020e21b93c0810302043fe407f9c9633740b58e1880f328a42dd8a7080e3441c8bb8659065101b627c800e80c33c24349405d8c0e10048224059880e1a5202bc6610c2e08c479d8603243209f4224813d159e03e48af4049812e022201cc1890eed00b606491068053433c004c0091caa00a46e98039005a387c0c08eeb08de1d8a016c0091caa35940168049093a484c7744049801239540148dd300720124775818b19d23594060818d1db656c4767889505c63ad41a6810d01b21bdc38186fd01d501260048e551aca01242338ee50052374c01692131dd2114425c849d09e5012600483971ca900e60048e550052374c01c8ee900b212e4772804900ad01666b280091caa00e47748029021e374a024cd6500723ba40048e55005215ba01cc0091caa049401681d8801300e42a98eeb08de33a40048c4b00ba46b2004c02d0012017423780791dd500266b28ce9016a1b5402e80491dd61af42a9871920a60284004869925a5012602c8e1f1aca012477493091ba633a405a86d500ba117c77093390c510166830806119d201b402c849302520124774802d00ba04542c885011eba123c9ee84e71ba5016602c806d816a33a4030c12900ba00b42378eeb0a2201c202cc05d01d9012602e802d0aae24e201dc6f5232100e602e802d127100d638687030f2e1c6431a84f4805b00e472a802d006a118470f4035806a33a401c8e550092312c05c802d1dd200ec6e9810b02ce031c2358ee505fe4732024c05900921c343cb802d1dd200e472a803b1ba6042c22f8ee108aa155c27a40498076374c0b3804880b300ec6e9802d1dd200d467484b70972020c775402d80b200e472a803b1ba6042c01a8ce9005a059c55281271aca3b3c0308edb0d921c1438186f90e325564625845f0c523b82030c03519d200e472a81b90da5016601d8dd3006a33a40168167154a049c6b28ecf00b21b2476d846b0fb206e477284bd1dd5016601d8dd31aca030476780391caa1c1438186f90e324af476b80590172312c22f81591c3e07d48dc40598076374c060803519d200e472a80db23ea3b6c0d68e1e8077359401a8ce9036a3bac0d98edb034e387c01c8e5500b200ec0308ee90aaa073a030c0391caa00b409081788077016401c803b1ca9016601a8ce9034e387c38d86f900b2462c7744059806a33a40168121154900d601c8e5500c2387c01a81a91ba606c477586af007239540308e1f006a06c477581a91ba6042c35e871920a6059c36b4035807239540308e1f006a01b46e981ab1dd6359402c871b00fe3b5c37c871920a604440908edb027e154c049800901ae0c9c34d8334812700e472a80b5005a059c98280931d6901fe0ac8c4b0aa606fa036c0391caa059c08580b503961c6438180e1006a00b46b280c12a0a4aec193834721620ce201ac0611c3e00e401a40619aca00e472a811106c9016601c8e55016a00ee0b395568073059c0148dd300723bac0d28edb00763ad41a780590dde1c1c95d8d6480b3059c01c8eeb0346066470f81a51db600ec75a8ce9059201dc053403b80a200ea02bc4671dd500ee01681d6807300b401c8ee9024a047c0148dd3005a00ec25e8ee500a6075a01dc02d03ae00a46e9816700a63b9401d870900931f646b2403b8de21dfc9a088b9013900e60148dd3096e00e40b38e1f018e200404c8704807300a46e984b702ce0654674803900b2018401d81231aca3b3c1bb87d910ee09445d187091dca3bb40ee86f10e4208d201cc0291ba612dc01c8ecf024600ee0cb8edb032a33a40148dd3096e13a4290802d00de024c3118eb505ce0b2441d4039832e3b6c0148dd302ce0a9a016c02d0052015a016c0491c3e00b401ac4611ca900b60248e1f007600e41bc8167028204ec01a8c4b02b2359476b832b005a374c0d481ab09a219fc8958eeb2296253a02bcdd30092387c01c837902ce065c0ab83391aca1a8c76b4035811600d402b8dd2806b012470f813b007600e411e81670052069c33f8e55006a01fa02bc0491c3e00e411e816701c201b40cb839700ad01b60368e5501720fe2083c1c5107900b61bc806d00ce3594016883d09660714083896e805b13e43c18421005a19e204cc6f92316359202bcdd3021a0de476d833926921332024c04908d600ea024c0491caa00e408b8ce906ca3952024c03902ce00a41cb8dd300ae33a40d181a11db6133438286f90e220124625815b1dae23046b24049872e04a40244057807200a46e9810d06f201dc02b8c4b01323bac0d2833905dd02660148dd30a06144a02bc0291ba604341bc816702b63b5c6b2832b22e614fc19c8503034a3baa01dcee5007208f40b380570052395408b80991c3e069c0d58ce91dd602d42a991ad007502760998c4a813300a472a8039022e08f40b38099013a154c2ab8eeb1dd24c1c24980ed900e359204ec0291caa059c09b803b9896) (ReplayFast.packedGroup 6 0x9641788449015206c21b3c5e708c50d96302835e86b70fbc0094357949a0d4e28b8a70823f1b1408f433b884a3d3a19cced10d6e3b52197c30300120cae375897c86330f5c9d743058a4a14cc49c42a9a9060fbc154406f876201ba180ce79057d05ae0b5816d08de33e217fc47f09ba25ca177c47d0a5e07da173cf5f14b50a8e1ea823484e70e54159407b80f60a8c0da41fd84e607f2171c60121d10b86068815c85930fbc5b642b383e241ec4a142a78cc212a213bc5d10d6a3e9a137cdf51bc5096607d940c846f0c0c00441278896049a11ac5fd2a1508961e18062813b09bc11b401d803a027202bc01d00ad088e00e83828433007455b4215803a2e62103c01d0b4d080e00e8758829b00740a641f5803a13ea0f9c01d0eb5054600e815083bf00742ac41dd803a1b420edc01d0bd1075e00e851e839f00740f941cb803a0d5a0e1c01d0859070600e887c837f00743e241b9803a075a0dac01d07e106ce00e822483630074567417f803a05fa0d7c01d159106b600e8ac0834700741034191803a07020c4c01d156505e600e8ab082e300745574153803a2aaa09ec01d154104de00e8a88817f007451d407b803a2882037c01d13e5019e00e838c80cb00744814053803a23fa018c01d0061013e00e806e809b0cec0b2404590b2153a01fc175197900862fa862c803f1d4c09b401d803a011409e93ae803b007c0229101003a4ebc1e0886d10420a9445e401d8042007c34f8065009a013c00e81d910160614028803f1121014642c878c807f00fc0af84a108be0aca00ec051116a0114a0280450c3e007c00e83e31fe61fdc7aa91011042213490e8884803b011430f8021249e11b400e40459186007c010869f114e1b140228519101651bc44f405180a6014430093b0808b0194026804f02ce076402240218252007c45380210a4201ec03388c30a3205c444f880b029622141f78f4d078244342e3406780ce0084290801f02521a7ca029101109a208405f8885029604fc271854e817f014c18683c304da3dac1d08837205e1ffc8129033116a3cec4364067804201ec45388910a3a145c461889f280a052c426888500ce0f041e1816501362082033c8a70a2e227c0a58885003e0504405851d11865014426830d00421484094803d1179008600f88a702a6230c01088910a2e227ca0293af28063fb40a5884d0782202c44b888507de2cca010c8a702a6230c00f81290042013403394052202213441082092062227c29293af0cb60f041eb8159115a22140f68f6b0b7630e405f8ccc82a7146428e889f2062224200ec689003a008403385eb057e068c141854b060a0f7c222407b80ca4d0a00fc8cb02f206240328053003e0074026804f00f6228c35b854d02a607640c841798312019c0bc860506be0c0403d854d0d6e014c02688a300ca013c0ec86c3035a01f440541ad8bda433c0d5c5190de505e6200817883470144026806705ce170c17841918016202a0c4c8cb0cae1a2c029804d00ce06443029065114641844848915122e23bc007885f01f206244884191a0ca06444728657120a1a443458053009a019c30288a309ca241c07c800f120206262d985a3031106460c881a320ca147446641a3a0ca193c0c886570d16019c475860501f2003c86141918d22064428c81a300da3f0c2a088f883470194029804f035637cc6fc8557096a068c6d941ab8a321a440c881ab097a12e479886570d16014c02880670c0a150447b8ec111f203e42d941ab80ca014c0278f290aa2155c7968e7b034715340ec4191809a014c451885e8313014c028804f1e5e3b0425c82e082f325ac1ad4171914e146428e889f29ae224209ec3d7110904de7f8854e8267516478941278cba1804a0c91531fe209643c491531fe2096432e8601283201bc26490ae823f0c0cab6800880c31534a778061024d0436a9b8a6280c301845408a6d2a6e1464531410b889620ca07cc007010603e2053c5ef04e60afa03dc04d00a61f82030c06100f629dc085926514360c3c537854d0c0a41141f1864f28721a1c345944f0bce0afc53280a7001e296423e8523021a433c08f410d9382286c4618083040e3fac52589ef14fa1904086411f86063b9c2758a4b000e03e683c81711eb5029e4e0826f1436230c34380a714fa530410a80f90606262c86785dd0f861efc758873f0a0e52ea07cc1df04ee09cc27d8a8c814f112c80f407b80c21534302904507c6193ca1c810b01f24994a2780a70bb215a42ae89c104de286c18788c30d0e299403d8a590c9a11f482b86df0f724d9c53e86490386262c179811f0eca0f04a58411f8136402415a827324b243a41ab811e814f18f431f8a4b000e27ba03dca650bb227042fb8a1b061e230c34380a70ece1eb4a588129026629f42d1856306a61424070807b12e618f452541338782518c7f8822303ae0582053c5d90bee1ee43d0936714fa48cc8a9406b8bde0afa030c10b24ca0184186830f02662742030c10b026601ac09b80610c761212030c54d0c9e50e4302904507c604dc03585db01f22fe48a780a700c104de5a0812680d7176c2a6864f2872499450989bb00d6279c099c007024f513c0e4410d8ea2509403d410b821603e451885190a3a0434a9b8a26823f09dc4ac410da89e28d2085ca2901f31534302858081db))))) (q (q (q (ReplayFast.packedGroup 6 0x1a24438404b81460842023c4fd009d010e0a3803080770d141b0403581964982008c6210c561382006c00d1bc235dc08480c100723c4401d80111cce090c1ea8f130c6e4c3c0ba8034802300e4788800d1bc2010c01d800d1bc2011c0258cf5016605f40088c5e809700ec02d80391e2200346f08d77018212740479036808f00e4788800d1bc2043c6bb403b80723c446bb849d0122003401c8f111bc200ec78684b919ea35dc04f82ab0416030408480470db601dc7858131117100ee02580391e22119c01d409f8122012c01c8f111aee00346f084ed08a213bc7868bd108ce5142048c0391e22012c047c46f007501de11e82490246013a025c0391e2235dc025849d00723c440068de11aee03040848bbd206e03645e8845508b2114437b81671e163c54786845d0e0611a4075834703c63aec1a7834d1e0e3bcc17d82150415012e01c8f11001a3784021c6370972075201cc04302c2484c0218e25001a37846bb810900723c1c0d081a519ea3c4c03b850301aa52bc78684b3013d00e6092804f001a37846bb81090096086403388fb03960e4c0048ebb1d4a00e40738cf4809708f40068de11aee0424779837506964d22021c04b02aa317c34d8043096600346f08d77018204243b780e917a21c14249904926e233d40ca846f1fda0452025c043096635dc0068de11cce02445e8808f0096317a047c00d1bc235dc0608109011e03a2048ce67001a37841058175022d010e34d80430aca35dc73383d508de00341058de10182042404884932675024673383d508de0034105873d1de600346f08d7701825414215909d01221c6438192bb068e0d3490b8eba811f1c0c38c955880873c4c0068de1011e3c3425e8042811f023c04fc125116e013c3c1842108d208a435f820302361ba2047cd77001a3784733816502ea154c04f932f016a023a04fcd770097128422f8f0a80873c4c6bb800d1bc2010c73381750aa62f4449c8a990282146c54940439e2635dc0068de1116e124c5e8816720623f0c298403b8aa23c4a01bc1810b4900460aa8e24801b003401d803700220df4521400d807600dc00680111cce012c02188791aee1bb4712408f88d633d2021c0670caa0d1c02580111cce3bcc0218ed7024206fa01bc493001a00dc788812109fd012e00680111cce064c789816702de4bec7124037893a35da006c0371e22004473381190966064c789855500963c2c22a84f520aa1c740068f0d08d6095467a404b801a3c3420e80111cce00dc788811903263c4c2aa846b19ea012c38c82548097064c78980111cce00dc7888555026624e407d8cf5016a003478684db0966414c3cc9191014a14e471282c10d3e06a40a683e4801b004473380371e2204640c98f130aaa12cc22884f50f1e1e4438b9049117210f4785800d1cce117c0478c5e806f004473381931e2602842a9803709a23c340088e6703263c4c5de804b02ce02dc712874b19ea027c05e80b91dae317c23880af05320c0a04fc4d11e1a00dc04f804a816f134478680370096004473381a719ea02d404f404b8096004473381931e262ef449c945902f605bc7838e2505d240b440892d91e2a0024779834708a602f48254037806e35da04fc12109a23c34259809f014300440888e66813f059c0088e6703263c4c0e687190e3e414c3cc85370a0638940d481a71e0e33d442480a508a60b1c0b8403b8022399c0c985531e25004659b8aff1c4a004478881931e26059c0cd8cf500ee38946bb80c32316140c9bc4011819a004407b921280232af407a802d1c4a033426984d10966047407e819b033a3c1c6bb8cf500ee059c786803b00120b1c05b809f00221bbc22986fb1e2a085412f8ef325c63a9201dcf0d04c207042bc890b04b616747798f151d7642741a48a9a802300dc67a8077047a012c050803b0dde004436c81131de6099413082571e2a1d0c3998eba81eb033407d9212819b04740c9876b019a03fc08094e71e26019441e919d22b619541c5894f0cf2097c84e40cd819a1dac71281931e26484c0ce80f5166a3c1c28a85030b0a44ac53341719dae05c478a41938326067c59b41939cce064c12885571e21094698481608327064c0eac4671e19064e7338bbd032604849848e2503aa059c0b692df10aa4b6c78380cb06d20aea0eac193261238946bb80c31cce0f549698493260d064e78884511cce0464025819307aa35dc0ea953f1c4a09440e683b10e3509460b3816d23123c1a0eacd77006e399c788811903aa515c83182499de6092412841d59cce04643a481d484a309447524193899e3c4426c8f0d1cce0f542ab8d771e22114473381190966064a088c1111aed090e05a8cf50aa6045e2378f1281233bcc08b8bbd064e42740488f070d921c0c38c842b1f5202f405a8c5f1dae33d416d82cf05a50246160811701223aec1a6824323b21c7421580bd016a3b5c8168cf481230b0492d82d1050a024400442519de62ef4121824d04a23aec76b82951e290f5605a846f19e9039e0b381a1032a3c1c712834f01ce1cbc42243d18bce10dc92a83bf809e13f4258425b84b601920f1c46908ba4d6c0f182be87631be48c541938f2613c2016c19300590e5e49c89370a3225021c6ca510a6a29c21c1c65f063e0aea1bbc43710ad04f61fe813d24550bc630182311e76) (ReplayFast.packedGroup 6 0x40a090c521022614ec09041138bea44043b2902f0ffe3dec16488a5130629a40c2811282430fbc8808327027a1874056c3c104c5007e00d801900561484880807b0ff61fe43fb87b10f163d54090801f0c8a11e40569483018b0e944c240ada20228a44bc8a2b037a3ddc8a88a0908761684a16810280f701ec51494eb144901ee2fa83ef05921ab4528401f8a9e006400d802b220202b4090878d0902007c9d74015802a166200fc12922020f042578425008a28a41d5801e808b0c341f7839c803f25e47a78a2a80370064193802b0a424404432807b0036007c505818f0f661fdc7aa80ad028a0112056ca23290625f200fc01f015a07149c640ad803e124c2f2832722021a240a4883d0afa3f4c236804a803f006c03d88650bca0064015852122020c9c0bf81eb24b6007c2a781490cd6063c34e87b307821fec3fb873b1eaa04845998979103203144d7401f864e44040bf801b0d0601ec43285e5003200ac2908653003e063c2af86430f661fe40568309061a178c5148517144d02b63209101064e1a2482b847705760784056869d03fe506a00fd25b0c1a0b7400f418f8bea44040c9417f8032006c2fa807b10ca00ac29091011fa616842d6814902fe063c0c9ca2d0552261a0c7c6530c821a0c344855f0c861ecc3fc905708ee3eb411f8497092a35e20bfc6530b5a16843448309061a0c2c4548a2d1412135483087b70ce241020a4c5ad0b42190400c801b0bea1a0c03d88650bca00ac29091010d2e1a74338866307821aac3fd87f90fee1ee43c58f55024219145998479145228b42c6874122463ffc109830927fe2822090ca25290625fa00dc07b10ca00641939101131a28cc2ee8687061a0f0c136921d0ece1d9439d817f028a293400d81491fa616b40904149949a19043a6898d064e07ac14783312ada0de43cd8a7f01da296c2f180ad29f5006e193886502fe051452685e50d3a1a5c03d9101131a28cc90e8765061a1a1c00c8689003620f43378a5b1fa603b44cf8f9114fd05162f2869722021a240288481029205140e18fa50852199433782b11fa505fe538854f14ce145c52683770bad01ee432832700f629c40bf8a670a2e0114526417f8a761794193886500f600ac0f883f5143a4e3c53f9101131a28cc13683c3061a1a1c3448a5b095a1824040817f025205141d081c30eca03b4526407b805607c42f2910100f60316a0484ad0c1205e40bf407b80561d140f885e50d12153c304808100f609e415f40198032219400c9101064e00ac4c48a830a4228bc8ab9483205e1ffc3d98a7b170617c43554019a20200ac4c488bb150629d42ae863f0bc207b418c8a2f22ae0c341e1826d290652043b38765030a1ec439d874d150e3d3c85e951100320ccc062849908ae093c1bd86da830b07b42f0863f04da0f0c18687670eca1ec439d874d1e9e42f4a8880190666115c12686e482f70fa49db8f570f4d05d6293852d14cd05c61c6852b0a5a296a0b7c6b114e505b63cf82f6829b15743fc87d5064904f610f8a26826704fc5a74131886212ba090ca7f01da0b9a08ecf5f1449046634485eb057d02a618186f3001101260548048822f001c5264115a8f6298a065c0cb059a0afc13e803082271e7c8a841118c0e44e415e402d805a058a087ca6301b3001c4f240a181b20282042d00d01621814042945e820305dc0b68ca6815702ac080818f02f632da080cce502ee394201bce151d9230fc76580371b8903fe1958a4881eb132415340eb8ce25072074c56714b1039e0c2802a81b3173c66a82c319c9035e1c8910a81ab0eb4527852514b5024604882591e7609e413e831f158d028e2e98a5c805724fc06a80a3126e00ac404880501ae036449a800f128617d43b093af06ee24ec003910107ae248c48c8575125d036606a84f90055035606a80d781460e5a06ad101123200ac0038923014624dc404880520c24ebc18c81d10d860f0449c892f12860c3418281f9054a2474495865501aa1fdc2ba8f551276487421b8f5b20f216c457a83e306dd035601585eb0d1253ac8128935127a11fc0da86030101028e02095370055014602893268083028c02085d3125d0106051802b127224fc4a18f5f126a53ac3fb8f5509023d8c0948041061a440406a40a3927e00ac36280070eaa00741f080a28083001c491402b805601042e98939128214744994041808224e206ad103123100ae49f892f127224cc06b89430bea00ac49a86450a521474a7589410ff217ac3c58f7708761a741e0864508f21a1c88093bb1232248c1a882250c820c34495891d0e823cec49e402b927224cc015893312720354497893301ae0364491830d128617ac7f6869d1eba14841e0812905462474880891904da05641d084650ece40bc21287b10ffe3d3c812893b0f3624f206cc943125e24e406c8937086624ac1fa952f0bc61fdc7aa851d128217ac9d785bf07b609b448c40d98a2e24e206bc933246e24e406ac51d128103363b285070741032e18e947c8183048c1c9402d805a059205ecd3917ce31dc0ba824a817304f417540b78896049c26f40b583b613f485c4029860600a2052c3e115460032051c69b01b60032050cebd1db20b1467b409f8d0e17fa01bc4b7006d024620282f081030d74040408f8d22035a03bc02f05c501c6345807080b7)) (q (ReplayFast.packedGroup 6 0xf0c2fa806314d6022c528809906a2284a045d101130629b423e80df07a229a2031d101130629b445088a5064e042c52886450a5e08944dd8603170606a4534403580d2007c00d80192202149401a898900c6261c0ce87f9021644044bf90f70c8a11f40624063803e440403480350a4a006c32190250ff221644bf847d074a0f444c24035803e1494034801b00320f0c01a806314f602bc2928a5708fa022c52b8525033629d2045c30d0c7e07da031c03500360f0c136801f0a4a01a418686870032440419380af14ae191423e8063137e180c5c18a7512a2074c39c84250e6e022c4af40af813205ec50c403580360f0c00f8019054a02bc01a80af00360f0c00f82a50a4a01a400c84a51166285c04c81490aea065453940af803e006c1868525078617d4136855f204a1fec3fb94a91eaa14141d04069803e140400d830d220201a44be8a491fce0f0c15281f9141a26d435881b3148e28fc0c9819b148901a600f801b061a0e5400c91010c8211ec28b898314da09b41e185dd0bea0d44509806914d603cc3588a51089a16e2034c6870abe190c44581f720ae033201ac30d0a4a0f0c0fc9101064e282c0b78035034e20ac4d3403581e61ac40d8401fa2022634538801b072a0064193868915060d5c0348a790196287409082f32ada1824057801f14b625cc2e680f7006a079c916401fa20226345418a7903da17741e1830d0d0e0c9c23e864d01be1b9c0e98a7f003e529a090c3c304da1a1c35090bd0b42168c39c8a7f02da454c23b86e714b5032e4c68a7903da2a0c28083270132296c06a847d01be29fc35882292ada0c0c1088e9080d30f441ab401b80360c64519401b803601a45348865145101a600d819f10ca006c00c8069033e028e1e8812080d30c64a018a268037006c03480a30ba6187c0e18a10814751ec5134069814628a200dc5690032440400d85250a5e260c5148a5107ae187c09f81332842284ca3189bb0bda29b453592cd04d60fcc165401b80360c64514401ba2020c9c18c80ad0632006c28b8a23145e064c516863f0d0601a40d0830b0c8e0532034c05b0ff653ac04c8a2480b707b43d8873b22a220642d08e43135d006e880801a8033440402d801900370c644bc40198032006c065805b0382187c51780190036032c02d81c10c3e05fc290819f032628b435889af275e0f0403487351e8653ac0dc41c1833e05fc0e081c31412174c50841c38632191c3418a2726f64bb45128477145e1f4ca7541c18a42067c0bf81a10a2e06d20dcc549144906d6323830b0c7e1a0c18c8a23145e05360a6900283430c64504419f863228aa02dc0190036032c02d819f034214849d783c102f60c340fc817f0a9205bc0d381b10d62129453d88b30aea05220d8c9b7106226fc41a81a98aea52220d3c867143221ac4a68a0e82df26f40b78a14834314849d783c104da0c342c3855f0bf2409425287fb0fee1ee47aa858f074215d453a85052951067e290801b275e0f0402d826d061a032c00c819f0b0e409425287fb0fee1ee47aa858f074215d4094946f14bd067e290801b275e0f0402d817b061a07e400c947b14c2284435889b880b7006488081692202032c4c2863f061a006400d805b05de15244bf405b803644044c480cb061a4ebc1e0852103f225a400c817f130e06743fb8f550d6225d47e0826900b50676a759033046a25fc4ba809112d1064e3218b3f21521f020bfc52122022294450898314d20c6451485750a9229b4a748a5081970064a3d80cb06320f445148a270243145c51140cb803600642909101064e04840bf81931416067452880cb14d506761939101024205fc505852100360c3400c81950abe190c0cd8a570f821fe434283d1147d066e0c980cb88fa190c11283c3061a179488083270d124184a0483d102f607dc3208a0d136a195420286090882032c3388fd2832b145c1e88a46832744044c183d1108105fe2a48018824300642a4830d00361a0c2909101064e4ebc1e081f90242298c52e8a4f137253ac1e8879b0ff229040768a6082d351ec4c04149a9d6409452a401b80360f44526812106a6299a09ec98d0b5a1e6c5418fd302d2270a090d47b0031006e00c801b06ae015ea3d8a6680370c645419101131a29e40f685e10c7e15741938a33061a0f0c00d847708fe296c06f8a7f003e1e7c04f8f4f143a109411483be803f1894319826d0e721d941478293074255b4045812911121ff4029401b803244044c68a83146651ec53383c304da0c340f685e1064e1a240b687390eca0a3c90e83a105e655b41f181290a9248b452d847d01be29fc328811b0d620aec0dc803529590066880801b003e263453c805714660c3413683c30242153c00c878d090205b409494b4803304842a7801f14b6006c02b8a3314f218fc2ae9101131a29c400c802b149a11e43c380df143a29fc32a91010d1217ac7c88239027a0aec246848f0062119c8ba413d863a06c414184471e75048600f801b00ae28cc01581030a76299a081d101131a0f0c136830d14f20d5c8a1847f062d015e2e9854f14ce21641ab401f863200642fa9101003616540158521003e04844bc8a2b0c7e07b408187fb1ef654248128a0907c607c40c780571c861f242d0922882070064015801b003e0484515910112f21ec48a885a122a6) (q (ReplayFast.packedGroup 6 0x290c520851900f1012e1fe864f25e60ff49a78201025619cc100812b0d160c6c24d867100961acc1fe864f027a549c1b8846701d504f618d814702860a441b8802f04fe124409dc4a7096104ce2f681ab019d04c6237807c82570ff4a3f4017853a005a091c14b039d0486349909f0c76277a08fd52727ea0eec1dc85d105020c8c18d81868233062406d41138eba253c1e480d500c503ce06a80f281d3013405480d38a3217b2026c0cf046d00fe0c5803e809719cc02580810cce03a42a081af0d1a0e441c4806107661c9c1c781ad23fa5194302840d04f2034c169804c81a709e434693fd03d2433406940e9a8f6307200cc01901d1043e00c811e81b7006406d40938032024a085c0190b11040e00c81c881ef006410e40f380320cd2076c01905b1038e00c881681bf00642bf40cf8032433a066c019153d032e00c8a76818b00644c540bd8032286a05bc019138102be00c8a7c814b006451840a380322a1204fc0191501025600c8a06811b00644ff407b803227ba03cc0191495012ea3d801900f21f9c333804b28ca0202025c01900f6012c1f0868d067a0d541ac848d091e088c346809503d20abc23a86b5067e104a03dc0190cce012c1f0808d00f618cc24782230146027c04a40a38032199c046804b07c201ec3468487098e19cc7d2802b0246028c0bc850d014a02bc1a090de815f199c3398247017a1274a329081070e290a052c4110d6a029a051c01902461a3403d8487098e012c1f0802b014610441a1840c81471a34005815f25e20a7a03dc07b0a1d027e1c9934703d10256246848f02f200c404a8c1d02bd022e1918030809701ec02594031839012e00c807b278a022c025818901b619cc338833714864754244408d8d1a12342d4408baa6e0202025c0190d8a150400c86731f4a022c0a0818901b61a3433381ad03c20ef4263804b183a059430281b68097097460e833702ca290c49c8489029e4bc4025408b8a2202042a28c1d02c1020600c86c480f7006403cc5410d8901ae0d28c1c80d30e241ec914a80c70064537405b80322992028c09b008b0064052403d80322962014c029007a31041438c32807b0a341458e8c80533a6c768828918b1006e00c86c50051006600d803d280a00644f1885913c1006ea028051280a145c00d801913c900f601e940500a100f600c801b007a50144f2851713c100f600c801b021e00f402d92370089016e00394bd0d862a0a01ec6450a460064880803d275e50141e883c107ae25b44f489dd0d521784136817b0b761fdc4e8802b1eaa0e7c28282271e8e269435889ea807b006401e805b134a0fb41fb83f313ba00ac30f89d080b70f8c003938b011900f6304869f00321a242f5940508c602044ee803d057e0fa413c89d100a604c4018813b0e15015e302806a80a300644f3403d819e00f4022c01913e1006e00d8f5f003201142a191010ba650144f389f113c625b44ee92c304da015c4f08051025227b42fa94eb0fc61fdc4e88f550746109a02bc019280a27c402285430ba627749618f5f0082148428089e313ce13ac880896d04da27c4322884b108e27b42fa94eb0bba1fe43fb93af0f163d541e084bf1ffe18641cd861b01c604ac188841b08b5015623c863d013d0116288814b28f63d7c0208171008a0acc209801922020c0c76c9405296501160d685eb095900f61f789dc806b161453340218caa1a3421984831341006691b8018803f0184015401b8d8618ba00cc0190042006c9e285eb275e144481881590b69006e01a801f003600ac18c803d14ba298c5028a26807b4ebc1e08319006a008400f801b005614cc2dd8079145e28ac28b8193144606d40c78a0900b61fec42c807a806b007c00d802b220200f401a8980807b006c015801f2202260c296802100320c9c2e989791312044c2888129015a0112010c01f003600ac00c9101064e00844c189890a5a00d44c085d3028a4e344bc897d07820c341f78641007a16e40948f4912fd00d68808319275e21a44bc4021803e006c0158319275e0f0401080790b76028a010c319003e006c01580350632179400f801b005600640d68fed02e2015c02a8a250bba191401082f5095a26ba02bc01b005600647f681710a2204a40d693af0782007c1868f6b055200f44df85f104f2046202aca630ba628ba01aca5d144e05d45008a62803f007c533835707a229e431f855d003e299c880898d1192006c0158319275e28cc1e0830d04da040c8a18a5b0ece01543d8818522a1007e00c903105ce174c519830d2202263413683c3003229c4526851102520e843b2878b0ece1cec3d88a830bba1a1c464801b00560c9c07681bd14fe04f453c81ed030a15c200dc01f00ae007c88081690032018c8e280190036007c01a83c300c601a48808327113a22645278a630c8a0a94a75855b142215d44dc865514be10147ad84370cb607ec57a836e80d34dec04c8a63054a2842031c01f00c64dec00d83c30032298c1528a1101f606cc05b89b90ed22982031c01f00c651ec52740638c8a006c00c801f006a14a4112832700d2022c03185f50229022e23b8479235e2902034d1010aba157ca0189b914be1e6c53040638032006c00f80350a521914186868728062904352864121c500d6a3d8a5c803f006c00c9101003e01a401a898314da) (ReplayFast.packedGroup 6 0x27c005800106060f4c0808023000a1acc87d836d22b201042a3800f1f9a1a9a005c2c100020c0c005809e8047000416091db02020c0ca1d864b01fa027ca8383d31e961adc073929d02b900160a19257028e00c4327807680030014160800128760512000c0410002009c011809f20721adc28840278582038a011c04100020b040a580e2800b0104000809f0582001435b80230fce038a012c51d12f9008e04f800500171ad41af400580160004030800502024d3c88e40058c9e519402082c10009002e00f80010582008c012800b004e172411d93b508ce4772013c2c104ae012c119400b80160b0401440258046002c00082c1004a009c014c3210296456409940278046002c0a181470062008c005814b0002014401f80a10082151c00781d1020500962d5817302ee0b0c64740238582193c979804100020bd408080232242549c7a580cf12da25d4340863b06161504239854713024ed44bf82ad130d008e160816721bd00161e980e28003007c0b38023166e0b0404f80250d6e007c0b380232b421ad403381010d1e0e543b780010752056c0028029031606040138ca71a423074058803702820cb470540299a1e365c6e68c0b0186462c28180750271009e0b3818b0302329c60e80b1006e009c11981811c3638442a8834d13a500160b38dcf1c3a35847738029183a02c48c58037004e050437f82331d221d7c758832d0009000604f801f00ce009401182c10d6e059c0a2876f2b421ad43478043017230740c4800101ba01c4293807d00524abc0b1407d83121a3c1da81550b2612c4251886080e30d8c046404387c6371c19c818b0302336c97e8e168053373c70e817d19c9008e04f80250d6e007c0b382c10052008c17283a9255e0592014c01f02ce040404f864f0d1e0104014814d0c1d00a604f80250d6a1a3c01483a9074e0b4c0af402981d60582012c101003e059c0148025015601f403f88e3200a40ec86e814b0206051c064864f01e20404160864f24ae010c018872925ae10d493440258052040400f81670582009486f81ee804b4d3c01281048053007c0b382c10052225423780848053007c0b3809f0082048c014800300e2021c0a3814302ae495c2588431006101c608080708053040400f81670052021c9a79176805304040ab81550286051c92b80310176019c00f82c10c9e010405f841d06ca1f84a3c93b50a8e083c3b9800f013a218401483dd093a091205fc4650b8a1b042338422817718cc20f954f076d019e080801f02ce027c3278315079e09dc0339121017e1b0480280bb0261019e04f8101003e059c160868f0d6e019c1d980bb05ca437c01140bb80ce076204fcfc301760b042a0809f009a146405440bb8e561ae416080bb06be17b205dc2c1046e027e39586b906bd00563138014813b085c2c1409381b6024a01fc18d007d023e31381e480cf0f3c06b40578d16015a021d257276a047c22481430085010653680f301ea298c3aa80e9149204340338347022a102c53180bb01d210440408041011e2a5c52180e51bce40141c0408f810202ec0338a57068e0394295813d1bce3c74739900502d638a2033c0e9011e298c9bd8a191492198404e853d1e72040429e868d00ce4bca04ec02b0866027c1e589ed150628bc1e68a6c811f298c52b80f529ae03d450c808f00822a0c29a84810d1a027418d8426813b027c5179157025613144f6408f8902027c17c89ed084e0c2418d8a2f011e027c31d901d07a204a453a82d70bbe262404e80c081eb03a452440f38a32027a069c1010102034a074c1bb013d03061a189be81773d7c531409787de04aa035c3d90136058a033c2ff081901961898655098a0e2423b84c306e501466df82c5192d013e32a89a1228e03d4241403980a222dc2498067024a013c33686732426097411e88fb0432085401c836b29ae48b433580d30842002481a951901360b7c2ea8f1f18c235fc78b85610176114c04b40518396049402786732426097410c82150072071440e8f5f001201ac0288064812f1dc46f3406ba06a507c05480ff0a2e17b2032c009056a01147f1941f01d100e601c81250cea23ec335403980d656c40928673007207140ad809703b201940ab826104ae041c8ce842100124ea4aa58153293a03a204bc125176901ae0e5806a80df001c081406b8ce601ac092806721ae0022035c2f32b6204940358ac303b2059c336806f012e036c060834708120d640798d911a0e37f47618109082d0306060934702d1025e17983c120160fec201815101824d1c0898d911bfa3b0c7548287088501be0358ac3024a07643368197078256c40fa88fb00ce09740b491fb00de04dc19181f3012e42da0b4c3c1015a4e8c35d876c82b30f1c16b414f8d06191487194ea829b000c8884149800e01120a2d5072015024e04989e48283009c23a820880ab157402a413d896603945ac412b8b6e1fdc1e285bd20563d4a069c04d01520c0c0698008822304443654101809645940a387d70456077c075404b809604aa03fc07f02020504700404b827a012c24983fd039e040a0a0c07f0202060c65b413d8096124c075c14b020502e6176806280974924359804b07fa0c6c327868b027a051c09f814b261203ac1e580b903be131c79e83af045e08841808838827b0ff40eb81cf01d7)))) (q (q (ReplayFast.packedGroup 6 0x157c32190252856184c2908a4f08ee03ec9f84011802200740078a67001600343408bc51e36004c5208639002e2844323952f061e523a00bc00d003a002c0078a670022004c52086390bea176c8a3802f13ca127c87986110b6e26e432182690f8e185c5304013803a004c42c8a4e802300740078a67001600341f18013149e194c00b8a41000e036433d847f103a04ac01182650f960cf42908010802f124c0814013803a17d40068013130219147ec87f90fee16dc4f280d90346451c5208a5f00aa2842007c01d001e2274345800b001a176c00b849301b22674030860501f200ac52f947300be26e41a18980802f040c007c00b001a513c015800f2a6e005c01389b507d600c44be93c300d6068c86f8597114500c62fb85db05ea0e1415b4027801a0d0c4be8541207214440d683e3025212b43e685e71489005e0079537001a513c015800b0bb6036c33e89e12a5651cc3f289b51ee60d0c4be921d0c9e005a007d38100160034013800f0a3a2942013c00d0926176c28e9187133a260c4f393c3068601ac0d185970086228a007c479001a18e4a27802b00161a043f687eb0f4214740078a13061e40a402a8741130629a453583432989003ea27802b001a003c4f39455007d003e9c0800f001a176ca1385a10c1617cc2fb8a6b00b226ea005c00b006e0032005c01d144e047400685db003a289c05a8007001604843f28f4329ae00aca7e953714650076019801d1452009c42c80330062290a013c039007a09d4006803314a202e401389e6807b0034019800720b900e60008a71006714640064003800625b2018c51b0019007600e8061072a140404080310292040a018c01d00c20e54280800d0bb614640818a71000e000c04185f5005e2dcc01987f1142626ec35892cc803b1404037800d072a00bc28c89e7001a00ac28c830d0c7604b41ca85bb007e056453883431305006e00685db133a1f947a187ed0f421ee401989b90bea1014a178a610abe190c81286130a42026452784bb29fe4ee200cc51d1499005e1f19464801b00c401e800d0146018ca7587f90c8a1a0c00b805b08fa040c00383d100f6032c1d2850b014a02f413a801a802f00c401e800d0146018ca7587f90f161fec3d0852901021914346801d00f2011c01c8fff015e0384a3d802b0032006c1a093830e9e071c065801708da064200ec00d0102001c3aa801d008900e6018800d010200e4065855d0ca21a3401e80a300c601e423c863d029e0c2415d800d014600c401e864500c653ac3fc878b0a5201e47ff808100722c8c9e1801b28f6006401540398ca202d42d687df0e7a19da00dc00d0102006a018c0311ebe016a018c0630a022164076400d806200340814031809600e4018404b80020294062826d000e02b403d830d00da003402d806107a200ac06591430ece1ec419d84b0801b54dc031944f00564e0401e852b001e193c34580470c5e012c81c800d0d6a06b4053857b019e3b9a025c001014a4e040078063008e18bca2a8063289e00ac9c0803d0a56012ca1a801904dd00e63bc805705360a5c01c404b87ce02f2023c03d09d601e2021c06121bd00fe514856d137500ee51989c3229e27c201cc09b102610bc103402f878a024a006c6b70101000e00184252785000e00683c10112000c2d0820500f5000e017800305fa011c01c4003805e00fc8ed803b0072000c0df403b83ba00ba01cc039007e020433b4039801a00bc14b8056805f00ec01f800d078202242ec8083013617bc01c82710236180c15c820d043607ac16a802f045a166c2d093c3084a122c2b9879f0f92010c34594ab0129010e2e68306807300ec01f800d0782022401c93c303d61094021403984ea026c9e08731085e204c21885d50446014c1c180d1057612ac06f800326c200e404785af04cd00ee01f800d078209d4041809b00964f04398842f102610c42ea82710446014c19480d105762164255812f01be207c007800305be103c01c803b0215012e02593c28007000c040404b884a00340f583c10112010e245807a807f469c32782750102194432a8621010619a41a082df081e2b9c78f400d84ea00c4040800c806300c4036864f0d1609d404d85ef0222058c7d2837f032e0664822403180da0744327868b01360b841118056801b024c006401f8012011200dc04d0fba031405185f5003601ec022916527a222c40a5802b015e016c32185330d4a1fec3d88b3f06ce032a00dc04d003e00ac9e8801a803f01343ee80a30bea00c405788b10292007a018c04d0fba028c0b38031007e44ec07b403f978e013a018c04d018a1f7405183e31fe61fec3d085dd0b3e52aa00fc7dd1e7608c400f868d0205007e21d80a3014a0fbc0818433007a1ab429a86450ff21e2c032401b801200ac0a48079009a1f7405185f503661ac401e80cd08f2006c35287f90f16130200dc52900c5002600f801b00620c0c040800916a21474003832e8063006c018801f00560ffc0408149006f031c514401b806200ac00d83ff0149006e00f801a80630e5400f808100560524a3d8102805314744c14025804a260a013c6450a5e18ec545402394ce289c5b98a1080170f0408c40058642022a000c0010a821f9a000c00125de0104007805d020609ec347813a8003000409a80b68003002c32792f30582) (ReplayFast.packedGroup 4 0x33e49098073016635fc78d849d176d006e00d8019050a00ac00f80690005007e006800b0022005c00f800f02e2025a001c00313c1007e9bd8fed1eba10cc01585210252036c5b1401b802e0044005800d0c7251ec015801b07de3fb4219852101b6090200dc00d0c72006400b8011001e002c01583ef02e2090403480da803300340098149004a004400680170026011400c8433029217d4005835b0056007c0774019801a005c00981490bea002c00c897d1726283200cc0190fee1b3c006800b230e00a200cc00d002e17d4008800b2a5e25d41ad947b0055005e009800f001a29c400c8017001e29c400685db05be00ec28e8116802f005c0078a710026003400cc01b0292006200dc0110d1a0d0200bc00f00260044005800d0bb651ec1398413004200ea009c00f010100460078081001e0074005800d0022004c00b87f70b6e0364520851d14b9005e00e8a672a123f647f985210c8a29840938a4e8027003c00e8a670bea002c00685db07c60fbc01a856b0056004c00b902529d229840488a4e802f1fec3fb87b90d9e26744f289a11cd220bc07d821304621684527858d14c1004e0d980d514b90046007801d14ce17d4005800d0bb600441f780350ad600ac8a389e5008a0c344ce82710fda1fac3f2801b0f423d0c520942f14c2)) (q (ReplayFast.packedGroup 3 0x1fb415087b1009242941cc80052812297c59f915114c2168430180148013059c0049430801f000c005800727a2034a003c00300020204003800300020034007875503121f9c091867d078214841f18241149a1474538400f800e00ac0058003000200740068a67130227940548f590fda1f943d88f4304a628444588a61167e0d9c52f40078006001c0d78102801709d4001c00d0016004400b8019050a51ec015800f0926001c81880030a42025a007c011003251ec007801b0822002c00b802b07de0034009868d0bb6007c06d867d093e525c1a089a6803f026c630802b0bde0a141ec81fd005a06b46f3846f0d8e) (q (ReplayFast.packedGroup 1 0x1d540c487e7024619f41e0852107c60ffc120810e800b000c0058007001204fc000801d001a176c53389810bea003c508864706c6279431d8f5921e6) (ReplayFast.packedGroup 0 0x10400680030002002c0038009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32063 : (runProg 6 (evenMask 217) (s32063,get4 s32063 0) p32063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h78 h96 h102 h103 h104 h110 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u104 (R u103 (R u102 Z2057 102) 103) 104)
  have u112 := (R u104 (R u103 (R u102 Z2058 102) 103) 104)
  have u120 := (R u104 (R u103 (R u102 Z2059 102) 103) 104)
  have u72 := (R u104 (R u103 (R u102 Z2060 102) 103) 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u101 := (R u117 (R u103 (R u102 Z1900 102) 103) 117)
  have good : Claims4 f s32063 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3907,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z899,Z5396,Z899,Z899⟩,⟨Z1594,(R Z6740 u74 74),Z1594,Z1594⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7295,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4369 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2115 121),(R Z6890 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7486,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z543,(R Z4652 u112 112),Z543,Z543⟩,⟨(R (R Z1231 u72 72) u120 120),(R Z6142 u74 74),(R (R Z1231 u72 72) u120 120),(R (R Z1231 u72 72) u120 120)⟩,⟨Z2295,(R Z7021 u64 64),Z2295,Z2295⟩,⟨Z3420,Z7730,Z3420,Z3420⟩⟩,⟨⟨Z718,(R (R Z5119 u32 32) u96 96),Z718,Z718⟩,⟨(R (R Z1419 u32 32) u60 60),Z6418,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2609,(R Z7150 u74 74),Z2609,Z2609⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4140 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z5494,Z945,Z945⟩,⟨(R u65 Z1700 65),Z6781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2935 121),Z7351,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z303 u39 39),(R (R (R Z4441 u32 32) u96 96) u112 112),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1113,(R Z5817 u112 112),Z1113,Z1113⟩,⟨(R u46 Z2154 46),Z6915,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3230,Z7528,Z3230,Z3230⟩⟩,⟨⟨(R u68 Z581 68),Z4938,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1279 121),Z6206,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z7056 u74 74),Z2401,Z2401⟩,⟨Z3489,Z7801,Z3489,Z3489⟩⟩,⟨⟨Z739,(R Z5176 u112 112),Z739,Z739⟩,⟨Z1472,Z6502,Z1472,Z1472⟩,⟨Z2666,(R Z7187 u64 64),Z2666,Z2666⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4236,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5609 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,Z6820,Z1789,Z1789⟩,⟨(R u57 Z2956 57),Z7411,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4462 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,Z5994,Z1129,Z1129⟩,⟨Z2212,Z6941,Z2212,Z2212⟩,⟨Z3263,(R Z7626 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4989 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z6290 u64 64),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u103 Z2441 103),(R Z7084 u74 74),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3539⟩,⟨⟨Z755,(R (R Z5245 u32 32) u96 96),Z755,Z755⟩,⟨Z1500,Z6590,Z1500,Z1500⟩,⟨(R u53 Z2735 53),Z7219,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4310,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R (R Z5627 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6855 u64 64),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u121 Z3041 121),(R Z7443 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z493,Z4590,Z493,Z493⟩,⟨Z1169,Z6074,Z1169,Z1169⟩,⟨Z2238,Z6975,Z2238,Z2238⟩,⟨Z3372,(R Z7666 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z5050,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1378,Z6350,Z1378,Z1378⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7115 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3589⟩,⟨⟨(R u65 Z845 65),(R (R Z5342 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1548 u96 96),Z6702,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u53 Z2760 53),(R Z7256 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4071 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z911,(R (R Z5418 u32 32) u96 96),Z911,Z911⟩,⟨Z1598,Z6749,Z1598,Z1598⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7306 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z225 u101 101),Z4398,(R Z225 u101 101),(R Z225 u101 101)⟩,⟨Z1088,Z5755,Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R (R Z6900 u64 64) u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7501,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4668 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1235,(R Z6164 u74 74),Z1235,Z1235⟩,⟨Z2313,(R Z7036 u64 64),Z2313,Z2313⟩,⟨Z3427,Z7743,Z3427,Z3427⟩⟩,⟨⟨Z722,(R (R (R Z5123 u32 32) u96 96) u120 120),Z722,Z722⟩,⟨(R u124 Z1424 124),Z6442,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2623,(R (R Z7157 u64 64) u74 74),Z2623,Z2623⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4174 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z952,(R (R (R Z5514 u32 32) u96 96) u112 112),Z952,Z952⟩,⟨(R Z1734 u38 38),Z6786,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2939 121),(R Z7369 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z321,(R (R Z4445 u32 32) u96 96),Z321,Z321⟩,⟨Z1117,Z5899,Z1117,Z1117⟩,⟨(R (R Z2183 u110 110) u122 122),Z6921,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R Z3234 u64 64),(R Z7565 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,Z4951,Z599,Z599⟩,⟨Z1299,(R Z6230 u64 64),Z1299,Z1299⟩,⟨Z2407,(R Z7066 u74 74),Z2407,Z2407⟩,⟨Z3498,(R Z7826 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z743,Z5212,Z743,Z743⟩,⟨Z1476,Z6526,Z1476,Z1476⟩,⟨Z2678,Z7193,Z2678,Z2678⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4262 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5613 u32 32) u96 96) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z6827,Z1805,Z1805⟩,⟨(R u57 Z3013 57),Z7423,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4467 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1146,Z6022,Z1146,Z1146⟩,⟨Z2219,Z6947,Z2219,Z2219⟩,⟨Z3319,Z7638,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z634 78),Z5021,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1346,Z6302,Z1346,Z1346⟩,⟨(R u103 Z2445 103),(R Z7092 u74 74),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3548⟩,⟨⟨Z765,(R Z5285 u112 112),Z765,Z765⟩,⟨Z1518,Z6602,Z1518,Z1518⟩,⟨(R u117 Z2739 117),Z7229,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4318 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1023,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1023,Z1023⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6866,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u124 Z3086 124),Z7453,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z515,Z4602,Z515,Z515⟩,⟨Z1177,(R Z6098 u64 64),Z1177,Z1177⟩,⟨Z2242,(R Z6981 u64 64),Z2242,Z2242⟩,⟨Z3378,(R Z7681 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z706,(R (R Z5060 u32 32) u96 96),Z706,Z706⟩,⟨Z1386,Z6366,Z1386,Z1386⟩,⟨Z2560,(R Z7120 u74 74),Z2560,Z2560⟩,Z3596⟩,⟨⟨Z859,(R (R Z5346 u32 32) u96 96),Z859,Z859⟩,⟨Z1566,Z6714,Z1566,Z1566⟩,⟨(R u117 Z2786 117),Z7267,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4114,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,(R (R Z5435 u32 32) u96 96),Z916,Z916⟩,⟨(R Z1602 u96 96),Z6756,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u57 Z2914 57),Z7320,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R Z4432 u32 32) u96 96),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1100,(R Z5769 u112 112),Z1100,Z1100⟩,⟨Z2131,Z6905,Z2131,Z2131⟩,⟨Z3158,Z7509,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z557 4),Z4688,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u57 Z1253 57),Z6174,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z7042 u74 74),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨Z3443,(R Z7762 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z731,(R Z5150 u112 112),Z731,Z731⟩,⟨(R u124 Z1436 124),Z6462,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2646,(R (R Z7171 u64 64) u74 74),Z2646,Z2646⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4201 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,(R (R Z5519 u32 32) u96 96),Z961,Z961⟩,⟨(R u102 Z1743 102),Z6795,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2943 121),Z7398,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z328 u72 72),(R (R Z4450 u32 32) u96 96),(R Z328 u72 72),(R Z328 u72 72)⟩,⟨Z1121,Z5962,Z1121,Z1121⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z6930,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨Z3244,Z7575,Z3244,Z3244⟩⟩,⟨⟨(R Z620 u14 14),(R Z4975 u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1310,Z6242,Z1310,Z1310⟩,⟨Z2414,(R Z7071 u74 74),Z2414,Z2414⟩,⟨Z3505,(R Z7847 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z747,Z5225,Z747,Z747⟩,⟨Z1484,Z6534,Z1484,Z1484⟩,⟨(R u124 Z2707 124),Z7200,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4276,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z6832,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7431,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4564 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1160,Z6034,Z1160,Z1160⟩,⟨Z2224,Z6959,Z2224,Z2224⟩,⟨Z3337,Z7643,Z3337,Z3337⟩⟩,⟨⟨Z641,Z5030,Z641,Z641⟩,⟨Z1363,Z6316,Z1363,Z1363⟩,⟨(R u46 Z2455 46),(R Z7098 u74 74),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3574⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5314 u32 32) u96 96),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1533,(R Z6626 u64 64),Z1533,Z1533⟩,⟨(R u117 Z2745 117),Z7236,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3833⟩⟩,⟨⟨⟨Z175,Z4334,Z175,Z175⟩,⟨(R u117 Z1053 117),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z6877 u64 64),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u124 Z3096 124),Z7459,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z526,(R Z4624 u112 112),Z526,Z526⟩,⟨Z1181,(R Z6110 u74 74),Z1181,Z1181⟩,⟨Z2264,Z6998,Z2264,Z2264⟩,⟨Z3386,Z7695,Z3386,Z3386⟩⟩,⟨⟨Z710,Z5079,Z710,Z710⟩,⟨Z1390,Z6390,Z1390,Z1390⟩,⟨Z2582,(R Z7129 u74 74),Z2582,Z2582⟩,Z3632⟩,⟨⟨Z887,(R (R Z5351 u32 32) u96 96),Z887,Z887⟩,⟨Z1570,Z6722,Z1570,Z1570⟩,⟨Z2806,Z7276,Z2806,Z2806⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R (R Z5439 u32 32) u96 96) u120 120),Z940,Z940⟩,⟨(R u1 Z1663 1),(R Z6763 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2922 57),Z7334,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u102 Z264 102),(R (R Z4437 u32 32) u96 96),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1105,(R Z5800 u112 112),Z1105,Z1105⟩,⟨Z2145,Z6909,Z2145,Z2145⟩,⟨(R Z3206 u122 122),Z7520,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4908 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1271 121),Z6190,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2351 46),(R Z7050 u74 74),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3469,Z7788,Z3469,Z3469⟩⟩,⟨⟨Z735,Z5164,Z735,Z735⟩,⟨Z1459,Z6486,Z1459,Z1459⟩,⟨Z2660,Z7179,Z2660,Z2660⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4214,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z968,(R Z5571 u112 112),Z968,Z968⟩,⟨(R Z1762 u100 100),Z6803,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2952 57),Z7402,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1125,Z5978,Z1125,Z1125⟩,⟨Z2198,Z6935,Z2198,Z2198⟩,⟨Z3257,(R Z7587 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R Z624 u14 14),(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1319,Z6266,Z1319,Z1319⟩,⟨(R Z2426 u39 39),(R Z7079 u74 74),(R Z2426 u39 39),(R Z2426 u39 39)⟩,Z3530⟩,⟨⟨Z751,(R (R Z5239 u32 32) u96 96),Z751,Z751⟩,⟨Z1496,Z6562,Z1496,Z1496⟩,⟨(R u53 Z2726 53),Z7207,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4290,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R (R Z5623 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z6839,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z3037 121),Z7435,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4570,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1164,Z6050,Z1164,Z1164⟩,⟨Z2233,Z6971,Z2233,Z2233⟩,⟨Z3353,Z7657,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z686 78),(R Z5037 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1372,Z6338,Z1372,Z1372⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7108 u74 74),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3582⟩,⟨⟨(R (R (R Z809 u72 72) u96 96) u112 112),Z5325,(R (R (R Z809 u72 72) u96 96) u112 112),(R (R (R Z809 u72 72) u96 96) u112 112)⟩,⟨(R u78 Z1543 78),(R Z6650 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u53 Z2754 53),Z7245,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4344 u112 112),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1062 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2086 57),(R Z6885 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7472,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨Z535,(R Z4636 u120 120),Z535,Z535⟩,⟨Z1198,(R Z6122 u74 74),Z1198,Z1198⟩,⟨(R u124 Z2271 124),(R Z7008 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3413,Z7710,Z3413,Z3413⟩⟩,⟨⟨Z714,(R (R Z5102 u32 32) u96 96),Z714,Z714⟩,⟨Z1394,Z6402,Z1394,Z1394⟩,⟨Z2602,(R Z7140 u74 74),Z2602,Z2602⟩,Z3641⟩,⟨⟨Z892,Z5389,Z892,Z892⟩,⟨Z1590,(R Z6731 u74 74),Z1590,Z1590⟩,⟨(R u53 Z2817 53),(R Z7286 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3922 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z903,(R Z5398 u112 112),Z903,Z903⟩,⟨Z1595,(R Z6743 u74 74),Z1595,Z1595⟩,⟨(R u117 Z2845 117),Z7298,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4370 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1070,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1070,Z1070⟩,⟨(R u121 Z2117 121),(R Z6892 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7487 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z544,(R Z4654 u112 112),Z544,Z544⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),(R Z6150 u74 74),(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨(R u46 Z2299 46),Z7028,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3422,(R Z7731 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z719,(R (R (R Z5120 u32 32) u96 96) u112 112),Z719,Z719⟩,⟨(R (R Z1420 u32 32) u60 60),Z6422,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2610 u122 122),(R (R Z7151 u64 64) u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4150,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,(R (R Z5511 u32 32) u96 96),Z947,Z947⟩,⟨(R Z1706 u101 101),Z6782,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u121 Z2936 121),(R Z7352 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z304 u39 39),(R (R (R Z4442 u32 32) u96 96) u112 112),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1114,(R Z5818 u112 112),Z1114,Z1114⟩,⟨Z2156,(R Z6916 u64 64),Z2156,Z2156⟩,⟨Z3231,Z7529,Z3231,Z3231⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4939 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u121 Z1280 121),Z6213,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,(R Z7057 u74 74),Z2402,Z2402⟩,⟨Z3491,(R Z7802 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z740,(R Z5177 u112 112),Z740,Z740⟩,⟨Z1473,Z6506,Z1473,Z1473⟩,⟨Z2667,Z7190,Z2667,Z2667⟩,Z3757⟩⟩,⟨⟨⟨Z88,Z4256,Z88,Z88⟩,⟨(R u4 Z978 4),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1790 u39 39),Z6822,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 Z3010 57),Z7414,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4464 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1134,Z5998,Z1134,Z1134⟩,⟨Z2215,Z6943,Z2215,Z2215⟩,⟨(R u124 Z3291 124),(R Z7631 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4990 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z6292 u64 64),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u103 Z2442 103),(R Z7086 u74 74),(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3540⟩,⟨⟨Z756,(R (R Z5246 u32 32) u96 96),Z756,Z756⟩,⟨Z1505,Z6594,Z1505,Z1505⟩,⟨(R u53 Z2736 53),(R Z7226 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4312,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1969 102),Z6856,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z3083 124),Z7448,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z506,(R Z4594 u112 112),Z506,Z506⟩,⟨Z1172,Z6082,Z1172,Z1172⟩,⟨Z2239,Z6977,Z2239,Z2239⟩,⟨Z3373,Z7671,Z3373,Z3373⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z5053 u120 120),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1379,Z6354,Z1379,Z1379⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7116 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩,⟨⟨(R u65 Z849 65),(R (R Z5343 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,(R Z6706 u64 64),Z1553,Z1553⟩,⟨(R u53 Z2762 53),Z7260,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4072 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z913,(R Z5424 u112 112),Z913,Z913⟩,⟨Z1599,Z6752,Z1599,Z1599⟩,⟨(R (R Z2880 u40 40) u64 64),Z7308,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z228,Z4414,Z228,Z228⟩,⟨Z1090,Z5759,Z1090,Z1090⟩,⟨(R u121 Z2125 121),Z6901,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7502,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4674,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1239 57),(R (R Z6166 u64 64) u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2321,(R Z7037 u74 74),Z2321,Z2321⟩,⟨Z3428,(R Z7747 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z723,(R (R Z5125 u32 32) u96 96),Z723,Z723⟩,⟨(R u124 Z1429 124),(R Z6446 u64 64),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2634,(R Z7165 u74 74),Z2634,Z2634⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4190,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,(R (R Z5515 u32 32) u96 96),Z954,Z954⟩,⟨(R Z1735 u38 38),Z6790,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2940 121),Z7395,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u103 Z322 103),(R (R Z4446 u32 32) u96 96),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1118,Z5947,Z1118,Z1118⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z6923,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R Z3235 u64 64),(R Z7566 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z613,(R (R Z4953 u32 32) u96 96),Z613,Z613⟩,⟨Z1300,(R Z6232 u64 64),Z1300,Z1300⟩,⟨Z2408,(R (R Z7067 u64 64) u74 74),Z2408,Z2408⟩,⟨Z3500,Z7830,Z3500,Z3500⟩⟩,⟨⟨Z744,(R Z5215 u112 112),Z744,Z744⟩,⟨Z1478,Z6528,Z1478,Z1478⟩,⟨Z2679,Z7194,Z2679,Z2679⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4263 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5615 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1808 103),(R Z6828 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 Z3014 57),Z7425,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4468 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1151,(R Z6026 u64 64),Z1151,Z1151⟩,⟨Z2220,Z6951,Z2220,Z2220⟩,⟨Z3321,Z7640,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z635 78),(R Z5022 u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1347,Z6306,Z1347,Z1347⟩,⟨Z2446,(R Z7093 u74 74),Z2446,Z2446⟩,Z3550⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5290,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6610,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u117 Z2741 117),Z7230,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4319 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6867,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u124 Z3087 124),Z7454,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z517,(R Z4608 u120 120),Z517,Z517⟩,⟨Z1178,(R Z6100 u64 64),Z1178,Z1178⟩,⟨Z2243,Z6989,Z2243,Z2243⟩,⟨Z3382,(R Z7686 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z707,Z5072,Z707,Z707⟩,⟨Z1387,Z6370,Z1387,Z1387⟩,⟨Z2576,(R Z7125 u74 74),Z2576,Z2576⟩,Z3601⟩,⟨⟨Z864,(R (R Z5347 u32 32) u96 96),Z864,Z864⟩,⟨Z1567,Z6716,Z1567,Z1567⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7269,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4122,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R (R Z5436 u32 32) u96 96) u112 112),Z917,Z917⟩,⟨(R Z1603 u96 96),Z6757,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 Z2918 57),Z7330,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z4433 u32 32) u96 96),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1101,(R Z5789 u112 112),Z1101,Z1101⟩,⟨Z2136,Z6906,Z2136,Z2136⟩,⟨(R Z3180 u64 64),Z7510,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4694 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1265 121),Z6178,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2346 u101 101) u110 110),(R Z7044 u74 74),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3445,(R Z7767 u64 64),Z3445,Z3445⟩⟩,⟨⟨Z732,Z5155,Z732,Z732⟩,⟨(R Z1441 u96 96),Z6466,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2649,(R (R Z7172 u64 64) u74 74),Z2649,Z2649⟩,Z3727⟩⟩,⟨⟨⟨Z35,(R (R Z4202 u32 32) u96 96),Z35,Z35⟩,⟨Z964,(R (R Z5520 u32 32) u96 96),Z964,Z964⟩,⟨(R u102 Z1744 102),Z6797,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2944 121),Z7399,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4451 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1122,Z5966,Z1122,Z1122⟩,⟨Z2189,(R Z6931 u64 64),Z2189,Z2189⟩,⟨Z3245,Z7576,Z3245,Z3245⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4981 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1313,Z6246,Z1313,Z1313⟩,⟨Z2417,(R Z7072 u74 74),Z2417,Z2417⟩,⟨Z3506,(R Z7848 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z748,(R Z5228 u112 112),Z748,Z748⟩,⟨Z1485,Z6538,Z1485,Z1485⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z7201 u64 64),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4278,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5619 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z6836,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7432,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z436 u74 74),Z4566,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1161,Z6038,Z1161,Z1161⟩,⟨Z2225,Z6961,Z2225,Z2225⟩,⟨Z3341,Z7647,Z3341,Z3341⟩⟩,⟨⟨Z651,Z5034,Z651,Z651⟩,⟨Z1367,Z6318,Z1367,Z1367⟩,⟨(R u46 Z2458 46),(R Z7102 u74 74),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3575⟩,⟨⟨(R Z783 u32 32),(R Z5320 u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u78 Z1534 78),Z6634,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u117 Z2748 117),(R Z7237 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4338,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1056 117),(R (R Z5638 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2021 103),(R Z6882 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3097 124),(R Z7460 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z529,Z4626,Z529,Z529⟩,⟨Z1182,(R Z6112 u74 74),Z1182,Z1182⟩,⟨(R Z2266 u60 60),Z6999,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3388,(R Z7696 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z711,Z5088,Z711,Z711⟩,⟨Z1391,Z6394,Z1391,Z1391⟩,⟨Z2583,(R Z7132 u74 74),Z2583,Z2583⟩,Z3633⟩,⟨⟨Z888,Z5376,Z888,Z888⟩,⟨Z1571,Z6728,Z1571,Z1571⟩,⟨(R u53 Z2807 53),(R Z7277 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4137 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R (R Z5441 u32 32) u96 96),Z941,Z941⟩,⟨(R u1 Z1672 1),Z6767,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2927 57),Z7338,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R (R Z4438 u32 32) u96 96),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1107,(R Z5801 u112 112),Z1107,Z1107⟩,⟨(R u46 Z2147 46),Z6910,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z3207 u110 110) u122 122),Z7522,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4914 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1274 121),Z6194,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2354 46),(R Z7051 u74 74),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3470,(R Z7790 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z736,(R Z5165 u112 112),Z736,Z736⟩,⟨Z1469,(R Z6490 u64 64),Z1469,Z1469⟩,⟨Z2661,Z7180,Z2661,Z2661⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4220,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z969,Z5572,Z969,Z969⟩,⟨Z1765,(R Z6805 u64 64),Z1765,Z1765⟩,⟨(R u57 Z2953 57),Z7403,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1126,Z5981,Z1126,Z1126⟩,⟨Z2200,Z6936,Z2200,Z2200⟩,⟨Z3258,(R Z7596 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4985 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1325,Z6274,Z1325,Z1325⟩,⟨(R u103 Z2438 103),(R Z7080 u74 74),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3531⟩,⟨⟨Z752,(R (R (R Z5240 u32 32) u96 96) u112 112),Z752,Z752⟩,⟨Z1497,(R Z6566 u64 64),Z1497,Z1497⟩,⟨(R u53 Z2728 53),Z7212,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4292,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1893 u38 38) u39 39),Z6843,(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R u121 Z3038 121),Z7436,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z464,(R Z4574 u120 120),Z464,Z464⟩,⟨Z1165,Z6054,Z1165,Z1165⟩,⟨Z2235,Z6972,Z2235,Z2235⟩,⟨Z3355,(R Z7659 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z692 78),(R Z5040 u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1373,Z6342,Z1373,Z1373⟩,⟨Z2507,(R Z7109 u74 74),Z2507,Z2507⟩,Z3583⟩,⟨⟨(R u1 Z814 1),Z5326,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1544,Z6678,Z1544,Z1544⟩,⟨(R u53 Z2755 53),Z7246,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4354 u120 120),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2089 57),(R Z6886 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7473 u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z538,Z4642,Z538,Z538⟩,⟨(R Z1203 u32 32),(R Z6126 u74 74),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u124 Z2278 124),Z7014,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3415,Z7716,Z3415,Z3415⟩⟩,⟨⟨Z715,Z5114,Z715,Z715⟩,⟨Z1397,Z6406,Z1397,Z1397⟩,⟨Z2605,(R Z7142 u74 74),Z2605,Z2605⟩,Z3642⟩,⟨⟨Z894,(R Z5390 u112 112),Z894,Z894⟩,⟨Z1591,(R Z6733 u74 74),Z1591,Z1591⟩,⟨(R u53 Z2819 53),Z7290,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4069 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z905,(R Z5402 u112 112),Z905,Z905⟩,⟨Z1596,(R Z6746 u74 74),Z1596,Z1596⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7299,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4372 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1076,(R (R Z5652 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R Z6898 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7488 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z545,(R Z4656 u112 112),Z545,Z545⟩,⟨(R (R (R Z1233 u72 72) u96 96) u120 120),(R Z6158 u74 74),(R (R (R Z1233 u72 72) u96 96) u120 120),(R (R (R Z1233 u72 72) u96 96) u120 120)⟩,⟨(R u46 Z2304 46),Z7034,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3424,(R Z7732 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z720,(R (R Z5121 u32 32) u96 96),Z720,Z720⟩,⟨Z1422,Z6430,Z1422,Z1422⟩,⟨(R Z2611 u122 122),(R Z7153 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4152,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z948,(R (R Z5512 u32 32) u96 96),Z948,Z948⟩,⟨Z1712,Z6784,Z1712,Z1712⟩,⟨(R u121 Z2937 121),(R Z7361 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z306 u39 39),(R (R (R Z4443 u32 32) u96 96) u112 112),(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1115,(R Z5822 u112 112),Z1115,Z1115⟩,⟨Z2160,Z6917,Z2160,Z2160⟩,⟨(R Z3232 u64 64),(R Z7530 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4945 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1282,Z6222,Z1282,Z1282⟩,⟨Z2404,(R Z7059 u74 74),Z2404,Z2404⟩,⟨Z3493,Z7815,Z3493,Z3493⟩⟩,⟨⟨Z741,(R (R Z5195 u32 32) u96 96),Z741,Z741⟩,⟨Z1474,Z6514,Z1474,Z1474⟩,⟨Z2669,Z7191,Z2669,Z2669⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4258,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5611 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1802 103),Z6824,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u57 Z3011 57),Z7415,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4465 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1135,Z6002,Z1135,Z1135⟩,⟨Z2216,Z6944,Z2216,Z2216⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7633,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u78 Z632 78),Z5013,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1340 u74 74) u122 122),Z6294,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2443,(R Z7087 u74 74),Z2443,Z2443⟩,Z3546⟩,⟨⟨Z757,Z5271,Z757,Z757⟩,⟨Z1507,(R Z6597 u64 64),Z1507,Z1507⟩,⟨(R u117 Z2737 117),Z7227,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4314,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R (R Z5630 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6860,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u124 Z3084 124),Z7450,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z512,(R Z4596 u112 112),Z512,Z512⟩,⟨Z1174,Z6090,Z1174,Z1174⟩,⟨Z2240,Z6979,Z2240,Z2240⟩,⟨Z3375,(R Z7672 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z5058,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1381,Z6358,Z1381,Z1381⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7117 u64 64) u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3593⟩,⟨⟨(R u65 Z851 65),(R (R Z5344 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1564,(R Z6710 u64 64),Z1564,Z1564⟩,⟨(R u117 Z2784 117),Z7263,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4086,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z914,(R (R Z5433 u32 32) u96 96),Z914,Z914⟩,⟨(R Z1600 u96 96),Z6753,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2881 u64 64),Z7318,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4429 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1093,Z5762,Z1093,Z1093⟩,⟨(R u121 Z2126 121),Z6902,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7503,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4676,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1242 57),(R (R Z6168 u64 64) u74 74),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,(R Z7038 u74 74),Z2334,Z2334⟩,⟨Z3430,(R Z7753 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z724,(R (R Z5126 u32 32) u96 96),Z724,Z724⟩,⟨(R u124 Z1430 124),(R Z6448 u64 64),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2635,(R (R Z7166 u64 64) u74 74),Z2635,Z2635⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4194,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,(R (R Z5516 u32 32) u96 96),Z956,Z956⟩,⟨Z1736,Z6791,Z1736,Z1736⟩,⟨(R u121 Z2941 121),(R Z7396 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4448 u32 32) u96 96),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1119,Z5954,Z1119,Z1119⟩,⟨(R (R Z2186 u74 74) u122 122),Z6924,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3237,Z7567,Z3237,Z3237⟩⟩,⟨⟨Z615,Z4960,Z615,Z615⟩,⟨Z1302,Z6234,Z1302,Z1302⟩,⟨Z2411,(R Z7068 u74 74),Z2411,Z2411⟩,⟨Z3501,(R Z7831 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z745,Z5217,Z745,Z745⟩,⟨Z1479,(R Z6530 u64 64),Z1479,Z1479⟩,⟨(R u124 Z2694 124),Z7197,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4264 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5616 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1815 u100 100),Z6830,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z3015 57),Z7426,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4556,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1157,(R Z6028 u64 64),Z1157,Z1157⟩,⟨Z2221,Z6956,Z2221,Z2221⟩,⟨Z3327,Z7641,Z3327,Z3327⟩⟩,⟨⟨Z637,Z5028,Z637,Z637⟩,⟨Z1349,Z6310,Z1349,Z1349⟩,⟨(R u103 Z2447 103),(R (R Z7094 u64 64) u74 74),(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3566⟩,⟨⟨(R Z780 u14 14),(R Z5296 u112 112),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1531,Z6618,Z1531,Z1531⟩,⟨(R u117 Z2742 117),Z7233,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4320 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z6868 u64 64),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u124 Z3088 124),Z7456,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z518,Z4614,Z518,Z518⟩,⟨Z1179,(R Z6102 u74 74),Z1179,Z1179⟩,⟨Z2247,Z6990,Z2247,Z2247⟩,⟨Z3384,(R Z7687 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z708,(R (R Z5075 u32 32) u96 96),Z708,Z708⟩,⟨Z1388,Z6374,Z1388,Z1388⟩,⟨Z2580,(R Z7126 u74 74),Z2580,Z2580⟩,Z3613⟩,⟨⟨Z882,(R (R (R Z5348 u32 32) u96 96) u120 120),Z882,Z882⟩,⟨Z1568,Z6719,Z1568,Z1568⟩,⟨(R u117 Z2788 117),Z7270,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4126,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R Z5437 u32 32) u96 96),Z935,Z935⟩,⟨(R Z1604 u96 96),Z6761,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u57 Z2920 57),Z7332,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4434 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1103,Z5795,Z1103,Z1103⟩,⟨(R u46 Z2137 46),Z6907,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3199,(R Z7511 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z561 4),Z4704,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1268 121),Z6182,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2347 u101 101),(R Z7045 u74 74),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3446,(R Z7768 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z733,Z5157,Z733,Z733⟩,⟨Z1447,Z6474,Z1447,Z1447⟩,⟨Z2658,Z7173,Z2658,Z2658⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4203 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z5543,Z966,Z966⟩,⟨Z1746,Z6798,Z1746,Z1746⟩,⟨(R (R u121 Z2945 121) u122 122),Z7400,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4452 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1123,Z5970,Z1123,Z1123⟩,⟨Z2194,Z6933,Z2194,Z2194⟩,⟨Z3246,(R Z7577 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z622 u14 14),(R (R Z4982 u32 32) u96 96),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1315,Z6258,Z1315,Z1315⟩,⟨Z2420,(R Z7073 u74 74),Z2420,Z2420⟩,⟨Z3527,(R Z7852 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z749,(R (R Z5237 u32 32) u96 96),Z749,Z749⟩,⟨Z1487,Z6542,Z1487,Z1487⟩,⟨(R u53 Z2721 53),Z7204,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4282,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1002 68),(R (R Z5620 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z6837,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7433 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z456,Z4567,Z456,Z456⟩,⟨Z1162,Z6042,Z1162,Z1162⟩,⟨Z2228,Z6968,Z2228,Z2228⟩,⟨Z3351,Z7649,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z680 78),Z5035,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1368,Z6322,Z1368,Z1368⟩,⟨Z2461,(R Z7105 u74 74),Z2461,Z2461⟩,Z3579⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5321,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1535,Z6642,Z1535,Z1535⟩,⟨(R u117 Z2750 117),Z7238,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4340,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z6883 u64 64),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u124 Z3098 124),Z7461,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z531,Z4630,Z531,Z531⟩,⟨Z1186,(R Z6114 u74 74),Z1186,Z1186⟩,⟨(R Z2267 u60 60),(R Z7000 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3390,Z7703,Z3390,Z3390⟩⟩,⟨⟨Z712,(R (R Z5089 u32 32) u96 96),Z712,Z712⟩,⟨Z1392,(R Z6398 u64 64),Z1392,Z1392⟩,⟨Z2585,(R Z7135 u74 74),Z2585,Z2585⟩,Z3635⟩,⟨⟨Z889,Z5382,Z889,Z889⟩,⟨Z1572,Z6729,Z1572,Z1572⟩,⟨(R u53 Z2808 53),Z7284,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4138 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z942,(R (R Z5442 u32 32) u96 96),Z942,Z942⟩,⟨(R u65 Z1689 65),Z6768,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2928 57),Z7340,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z281,(R (R Z4439 u32 32) u96 96),Z281,Z281⟩,⟨Z1108,Z5802,Z1108,Z1108⟩,⟨(R u46 Z2149 46),Z6912,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R Z3209 u110 110) u122 122),Z7523,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4924 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1276 121),Z6198,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2360 46),(R (R Z7052 u64 64) u74 74),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3471,(R Z7795 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z737,Z5170,Z737,Z737⟩,⟨Z1470,(R Z6492 u64 64),Z1470,Z1470⟩,⟨Z2663,Z7185,Z2663,Z2663⟩,Z3743⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4224,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z5583 u120 120),Z970,Z970⟩,⟨(R Z1787 u39 39),Z6806,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 Z2954 57),Z7409,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1127,Z5982,Z1127,Z1127⟩,⟨Z2207,Z6937,Z2207,Z2207⟩,⟨Z3259,Z7602,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4986 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1336 u122 122),Z6282,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2439,(R (R Z7081 u64 64) u74 74),Z2439,Z2439⟩,Z3534⟩,⟨⟨Z753,(R (R Z5241 u32 32) u96 96),Z753,Z753⟩,⟨Z1498,(R Z6568 u64 64),Z1498,Z1498⟩,⟨(R u53 Z2729 53),Z7213,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4296,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6845,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u121 Z3039 121),Z7441,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z465 u14 14),Z4582,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1166,Z6058,Z1166,Z1166⟩,⟨Z2236,Z6973,Z2236,Z2236⟩,⟨Z3357,Z7660,Z3357,Z3357⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R Z5041 u112 112),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1374,(R Z6346 u64 64),Z1374,Z1374⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7110 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3585⟩,⟨⟨(R u65 Z840 65),(R (R Z5327 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1545 78),Z6682,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u53 Z2757 53),(R Z7247 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4362,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1065 117),(R (R Z5645 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2095 57),(R Z6888 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7480,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z540,Z4644,Z540,Z540⟩,⟨Z1209,(R Z6130 u74 74),Z1209,Z1209⟩,⟨(R u124 Z2284 124),(R Z7015 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3417,Z7725,Z3417,Z3417⟩⟩,⟨⟨Z716,(R (R Z5117 u32 32) u96 96),Z716,Z716⟩,⟨(R Z1415 u32 32),Z6410,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2607 u122 122),(R Z7143 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3644⟩,⟨⟨Z895,Z5392,Z895,Z895⟩,⟨Z1592,(R Z6736 u74 74),Z1592,Z1592⟩,⟨(R u53 Z2821 53),(R Z7291 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4070 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,Z5417,Z908,Z908⟩,⟨Z1597,(R (R Z6747 u64 64) u74 74),Z1597,Z1597⟩,⟨(R u117 Z2847 117),Z7304,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4382,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1087,Z5753,Z1087,Z1087⟩,⟨(R u121 Z2121 121),(R Z6899 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7499,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z546,(R (R Z4660 u112 112) u120 120),Z546,Z546⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R Z6162 u74 74),(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R (R Z1234 u72 72) u96 96) u120 120)⟩,⟨Z2310,(R Z7035 u64 64),Z2310,Z2310⟩,⟨Z3425,(R Z7740 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z721,(R (R Z5122 u32 32) u96 96),Z721,Z721⟩,⟨Z1423,Z6438,Z1423,Z1423⟩,⟨Z2613,(R Z7156 u74 74),Z2613,Z2613⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4154,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z950,(R (R Z5513 u32 32) u96 96),Z950,Z950⟩,⟨Z1726,Z6785,Z1726,Z1726⟩,⟨(R u121 Z2938 121),Z7368,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z307 u39 39),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1116,Z5823,Z1116,Z1116⟩,⟨Z2164,Z6920,Z2164,Z2164⟩,⟨(R Z3233 u64 64),(R Z7551 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4946,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1288,Z6226,Z1288,Z1288⟩,⟨Z2405,(R Z7065 u74 74),Z2405,Z2405⟩,⟨Z3495,(R Z7816 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z742,(R (R Z5209 u32 32) u96 96),Z742,Z742⟩,⟨Z1475,Z6522,Z1475,Z1475⟩,⟨Z2672,Z7192,Z2672,Z2672⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4261 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5612 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1803 103),Z6826,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u57 Z3012 57),Z7421,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4466 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1137,Z6018,Z1137,Z1137⟩,⟨Z2217,(R Z6945 u64 64),Z2217,Z2217⟩,⟨Z3317,Z7635,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z633 78),Z5019,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1341,Z6298,Z1341,Z1341⟩,⟨(R u103 Z2444 103),(R Z7090 u74 74),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3547⟩,⟨⟨Z758,Z5276,Z758,Z758⟩,⟨Z1509,(R Z6600 u64 64),Z1509,Z1509⟩,⟨(R u117 Z2738 117),Z7228,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4317 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1018,(R (R Z5631 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6861,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u124 Z3085 124),(R Z7452 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z514,Z4598,Z514,Z514⟩,⟨Z1176,Z6094,Z1176,Z1176⟩,⟨Z2241,Z6980,Z2241,Z2241⟩,⟨Z3376,Z7679,Z3376,Z3376⟩⟩,⟨⟨Z705,Z5059,Z705,Z705⟩,⟨Z1384,Z6362,Z1384,Z1384⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7119 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3594⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1565,(R Z6713 u74 74),Z1565,Z1565⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7264 u64 64),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4104,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R (R Z5434 u32 32) u96 96),Z915,Z915⟩,⟨(R Z1601 u96 96),Z6755,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7319 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4430 u32 32) u96 96),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1098,Z5763,Z1098,Z1098⟩,⟨(R u121 Z2128 121),Z6904,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7507,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4678 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1248 57),Z6170,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z7041 u74 74),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨Z3441,Z7760,Z3441,Z3441⟩⟩,⟨⟨Z725,Z5149,Z725,Z725⟩,⟨(R u124 Z1435 124),Z6450,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2639,(R Z7170 u74 74),Z2639,Z2639⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4198,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R (R (R Z5517 u32 32) u96 96) u120 120),Z958,Z958⟩,⟨(R Z1738 u38 38),(R Z6792 u64 64),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 Z2942 121),(R Z7397 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u103 Z327 103),(R (R Z4449 u32 32) u96 96),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1120,(R Z5958 u74 74),Z1120,Z1120⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z6929,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨Z3243,Z7568,Z3243,Z3243⟩⟩,⟨⟨Z619,(R (R Z4966 u32 32) u96 96),Z619,Z619⟩,⟨Z1305,Z6238,Z1305,Z1305⟩,⟨Z2413,(R Z7070 u74 74),Z2413,Z2413⟩,⟨Z3503,(R Z7832 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z746,(R (R Z5222 u32 32) u96 96),Z746,Z746⟩,⟨Z1481,(R Z6532 u64 64),Z1481,Z1481⟩,⟨(R u124 Z2701 124),Z7199,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4274,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5617 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),Z6831,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7429,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4560,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1158,(R Z6030 u74 74),Z1158,Z1158⟩,⟨Z2222,Z6957,Z2222,Z2222⟩,⟨Z3331,(R Z7642 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z639,(R Z5029 u112 112),Z639,Z639⟩,⟨Z1358,Z6314,Z1358,Z1358⟩,⟨(R Z2450 u112 112),(R Z7095 u74 74),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3570⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R Z5297 u112 112),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u78 Z1532 78),Z6622,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u117 Z2743 117),Z7235,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3832⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),Z4332,(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨(R u53 Z1038 53),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6876,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u124 Z3095 124),Z7458,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z525,Z4616,Z525,Z525⟩,⟨Z1180,(R Z6106 u74 74),Z1180,Z1180⟩,⟨Z2253,(R Z6991 u64 64),Z2253,Z2253⟩,⟨Z3385,Z7689,Z3385,Z3385⟩⟩,⟨⟨Z709,Z5078,Z709,Z709⟩,⟨Z1389,Z6382,Z1389,Z1389⟩,⟨Z2581,(R (R Z7127 u64 64) u74 74),Z2581,Z2581⟩,Z3620⟩,⟨⟨Z885,(R (R Z5350 u32 32) u96 96),Z885,Z885⟩,⟨Z1569,Z6720,Z1569,Z1569⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z7271 u64 64),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4127,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R Z5438 u32 32) u96 96),Z938,Z938⟩,⟨Z1659,Z6762,Z1659,Z1659⟩,⟨(R u57 Z2921 57),Z7333,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R (R Z4436 u32 32) u96 96),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1104,(R (R Z5798 u112 112) u120 120),Z1104,Z1104⟩,⟨(R u46 Z2143 46),Z6908,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3205 u110 110) u122 122),Z7514,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4716 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1270 121),Z6186,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2349 46),(R Z7048 u74 74),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3462,(R Z7781 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z734,(R Z5158 u112 112),Z734,Z734⟩,⟨Z1450,Z6482,Z1450,Z1450⟩,⟨Z2659,Z7176,Z2659,Z2659⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4204 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,Z5564,Z967,Z967⟩,⟨(R u102 Z1755 102),Z6801,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2951 57),Z7401,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1124,Z5974,Z1124,Z1124⟩,⟨Z2196,Z6934,Z2196,Z2196⟩,⟨Z3247,Z7586,Z3247,Z3247⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4983 u32 32) u96 96),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1316,Z6262,Z1316,Z1316⟩,⟨(R Z2423 u39 39),(R Z7074 u74 74),(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3528⟩,⟨⟨Z750,(R (R Z5238 u32 32) u96 96),Z750,Z750⟩,⟨Z1495,Z6550,Z1495,Z1495⟩,⟨(R u53 Z2725 53),Z7205,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4286 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),(R Z6838 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z3036 121),Z7434,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4568,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1163,Z6046,Z1163,Z1163⟩,⟨Z2230,(R Z6970 u64 64),Z2230,Z2230⟩,⟨Z3352,(R Z7651 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z681 78),(R Z5036 u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1370,Z6330,Z1370,Z1370⟩,⟨(R u46 Z2467 46),(R Z7107 u74 74),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3581⟩,⟨⟨(R u78 Z785 78),Z5322,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u78 Z1536 78),Z6646,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u117 (R Z2752 u101 101) 117),Z7240,(R u117 (R Z2752 u101 101) 117),(R u117 (R Z2752 u101 101) 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4342 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1059 117),(R (R Z5641 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2083,(R Z6884 u74 74),Z2083,Z2083⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7466,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z532,Z4632,Z532,Z532⟩,⟨Z1195,(R Z6118 u74 74),Z1195,Z1195⟩,⟨(R Z2268 u60 60),Z7006,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3412,(R Z7704 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z713,Z5101,Z713,Z713⟩,⟨Z1393,(R Z6400 u64 64),Z1393,Z1393⟩,⟨Z2599,(R (R Z7136 u64 64) u74 74),Z2599,Z2599⟩,Z3637⟩,⟨⟨Z890,(R Z5383 u112 112),Z890,Z890⟩,⟨Z1573,(R Z6730 u64 64),Z1573,Z1573⟩,⟨(R u53 Z2810 53),Z7285,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4139 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z944,(R Z5493 u112 112),Z944,Z944⟩,⟨(R u65 Z1694 65),Z6779,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2929 57),(R Z7342 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z302,(R (R Z4440 u32 32) u96 96),Z302,Z302⟩,⟨Z1110,Z5809,Z1110,Z1110⟩,⟨Z2151,Z6914,Z2151,Z2151⟩,⟨Z3211,Z7526,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z580 68),(R Z4930 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1277 121),Z6202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),(R Z7053 u74 74),(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,⟨Z3472,(R Z7796 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z738,Z5171,Z738,Z738⟩,⟨Z1471,Z6494,Z1471,Z1471⟩,⟨Z2665,Z7186,Z2665,Z2665⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4230,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5608 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1788 u39 39),Z6818,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 Z2955 57),(R Z7410 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z387,(R (R Z4461 u32 32) u96 96),Z387,Z387⟩,⟨Z1128,Z5986,Z1128,Z1128⟩,⟨Z2210,Z6938,Z2210,Z2210⟩,⟨Z3260,(R Z7604 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1337 u74 74) u122 122),Z6286,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2440,(R Z7083 u74 74),Z2440,Z2440⟩,Z3538⟩,⟨⟨Z754,(R (R (R Z5243 u32 32) u96 96) u120 120),Z754,Z754⟩,⟨Z1499,Z6570,Z1499,Z1499⟩,⟨(R u53 Z2732 53),Z7218,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4298 u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),(R (R Z5626 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6847 u64 64),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z3040 121),Z7442,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4584,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1167,Z6070,Z1167,Z1167⟩,⟨Z2237,Z6974,Z2237,Z2237⟩,⟨Z3359,Z7665,Z3359,Z3359⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z5042,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1375,(R Z6348 u64 64),Z1375,Z1375⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7113 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3586⟩,⟨⟨(R u65 Z843 65),Z5334,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1546 78),(R Z6686 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u53 Z2758 53),Z7254,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4364,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),(R (R Z5646 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2112 121),(R Z6889 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7482 u64 64),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z541,(R Z4650 u112 112),Z541,Z541⟩,⟨(R (R Z1229 u72 72) u96 96),(R Z6138 u74 74),(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7020,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3418,(R Z7726 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z717,(R (R Z5118 u32 32) u96 96),Z717,Z717⟩,⟨(R Z1418 u60 60),Z6414,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2608 u122 122),(R (R Z7144 u64 64) u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3645⟩,⟨⟨Z897,Z5395,Z897,Z897⟩,⟨Z1593,(R Z6737 u74 74),Z1593,Z1593⟩,⟨(R u117 Z2843 117),(R Z7292 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32063 ok32063)
