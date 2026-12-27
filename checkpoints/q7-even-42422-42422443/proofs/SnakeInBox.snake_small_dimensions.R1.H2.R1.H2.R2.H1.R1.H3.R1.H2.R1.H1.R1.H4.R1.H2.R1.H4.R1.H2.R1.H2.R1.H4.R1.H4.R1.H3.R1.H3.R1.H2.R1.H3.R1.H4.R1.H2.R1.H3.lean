import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s33799 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95666437521454) (lf 972862187813339162) (lf 90119)) (node (lf 11745452171) (lf 1117004865827602476) (lf 11745452171) (lf 11745452171)) (node (lf 9002984002601856041108) (lf 8855464088253328293964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13651122103079349665842) (lf 6051207673089068548108) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1384601) (lf 1144014369366392837) (lf 122059078811680) (lf 1384601)) (node (lf 135252212498582) (lf 9371864819434403758126) (lf 135252212498582) (lf 135252212498582)) (node (lf 122610245066907) (lf 9372026973210245202010) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056411) (lf 999881590177972238) (lf 2056411) (lf 2056411))) (node (node (lf 14161191059) (lf 125353251864654) (lf 990899676335603760) (lf 14161191059)) (node (lf 5436416071) (lf 1035945568885194804) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 1022438071759241238) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 675621311724306452) (lf 3457327) (lf 3457327))) (node (node (lf 4228079639) (lf 1080990363466727526) (lf 8117540284307098763344) (lf 4228079639)) (node (lf 1712209) (lf 981896874993221690) (lf 1712209) (lf 1712209)) (node (lf 1958091) (lf 127558583386160) (lf 1958091) (lf 1958091)) (node (lf 3424615) (lf 738672806019235862) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204359) (lf 1144009971319816197) (lf 999913476820959258) (lf 1204359)) (node (lf 96218744414351) (lf 1035945568885194796) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 1117010363385823310) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 882782497342226444) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 119855827861562) (lf 990882084149395492) (lf 11476787339)) (node (lf 69823216705591) (lf 8486529190285791756334) (lf 69823216705591) (lf 69823216705591)) (node (lf 761933) (lf 1022408384273760268) (lf 761933) (lf 761933)) (node (lf 1148555360443678942) (lf 122055320403982) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1237015) (lf 1035944471454072916) (lf 14898675768) (lf 1237015)) (node (lf 14564335817) (lf 1144046255204073524) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243941) (lf 138003608715290) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440955) (lf 738671706507608084) (lf 3440955) (lf 3440955))) (node (node (lf 29140078370853) (lf 1144050653854679160) (lf 29140078370853) (lf 29140078370853)) (node (lf 131955422757008) (lf 1035944469373550650) (lf 131955422757008) (lf 131955422757008)) (node (lf 893005) (lf 118753900298302) (lf 893005) (lf 893005)) (node (lf 3252619) (lf 122055857405974) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1220741) (lf 119855693643828) (lf 891803990382395424) (lf 1220741)) (node (lf 1466419) (lf 1144046255204073516) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 8855401042256591503444) (lf 8120901719) (lf 8120901719)) (node (lf 8523817079) (lf 936825693676224524) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723237347941498886) (lf 139646432919559) (lf 8560226089090658467876) (lf 81605370723237347941498886)) (node (lf 1613893) (lf 1080963973643681844) (lf 1613893) (lf 1613893)) (node (lf 5973352481) (lf 124804099604494) (lf 5973352481) (lf 5973352481)) (node (lf 3326217) (lf 891790796242944014) (lf 3326217) (lf 3326217))) (node (node (lf 3825410069) (lf 1080981567239487574) (lf 990899676335603774) (lf 3825410069)) (node (lf 1679437) (lf 8855355989767643299894) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 16846143520) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408207) (lf 990873288056487956) (lf 3408207) (lf 3408207))) (node (node (lf 88859811120682653817520134) (lf 117653515960364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134419) (lf 1080989262411497530) (lf 14430134419) (lf 14430134419)) (node (lf 8523735087) (lf 138003609075782) (lf 8523735087) (lf 8523735087)) (node (lf 3383707) (lf 999906879482658838) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598021) (lf 918834388467810358) (lf 118753161838624) (lf 598021)) (node (lf 11363716796102272647188) (lf 95662746583086) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 977398781112287384) (lf 9371927891819419615318) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 16577781943) (lf 666610813397794830) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 1035940073541779532) (lf 7969930279830390702118) (lf 5436219409)) (node (lf 8412670170696942895236) (lf 981896874993221684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 64328477483077) (lf 1022431474555158548) (lf 64328477483077) (lf 64328477483077)) (node (lf 3293463) (lf 999906878945787918) (lf 3293463) (lf 3293463))) (node (node (lf 14832328853) (lf 1117012562409111559) (lf 7969930296323065118788) (lf 14832328853)) (node (lf 114912724033677) (lf 8412697182392592056374) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 124805710331942) (lf 909421) (lf 909421)) (node (lf 3391835) (lf 7674539171474529533974) (lf 3391835) (lf 3391835))) (node (node (lf 7046766631) (lf 112155286781996) (lf 7046766631) (lf 7046766631)) (node (lf 121510599237843) (lf 7896161338824648720460) (lf 121510599237843) (lf 121510599237843)) (node (lf 16175194321) (lf 127558584352872) (lf 16175194321) (lf 16175194321)) (node (lf 112155286667271) (lf 84666153697306) (lf 112155286667271) (lf 112155286667271))))) (node (node (node (node (lf 155659) (lf 95666571788334) (lf 972862187813404698) (lf 155659)) (node (lf 11068532859376786292772) (lf 125351037091884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48934106488855) (lf 9150621000632472748108) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 7231799293808627335180) (lf 2007219) (lf 2007219))) (node (node (lf 1138699) (lf 112155286781957) (lf 122059749982240) (lf 1138699)) (node (lf 66524279119897) (lf 1116988373153202222) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029609626) (lf 9150666049822886068324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 25502318684) (lf 693632412101591054) (lf 25502318684) (lf 25502318684))) (node (node (lf 12013756563) (lf 131950321729614) (lf 122059078811696) (lf 12013756563)) (node (lf 5973286981) (lf 1026940568519524404) (lf 5973286981) (lf 5973286981)) (node (lf 108203214755541699262988326) (lf 1130531059885998102) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309873) (lf 8559964871516177481748) (lf 3309873) (lf 3309873))) (node (node (lf 1288063580033433614) (lf 1144040758115811430) (lf 8560280156475442823248) (lf 1288063580033433614)) (node (lf 7583965263) (lf 1117004865827602490) (lf 7583965263) (lf 7583965263)) (node (lf 2056395) (lf 124807857881144) (lf 2056395) (lf 2056395)) (node (lf 3359083) (lf 8117306065240637866006) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335435) (lf 100064484048948) (lf 999920073890824218) (lf 1335435)) (node (lf 1071952929991475342) (lf 1026940568519524396) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122609976533143) (lf 1117012562409111630) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 7231862344203410636812) (lf 8121131061) (lf 8121131061))) (node (node (lf 7453250302387237781643) (lf 126450682773509) (lf 990882084149461028) (lf 7453250302387237781643)) (node (lf 4228309039) (lf 9150620984139798331438) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 1022424876948422668) (lf 14832853197) (lf 14832853197)) (node (lf 2040049) (lf 738668408375377934) (lf 2040049) (lf 2040049))) (node (node (lf 118209782145171) (lf 1080980467862077524) (lf 936857579513495608) (lf 118209782145171)) (node (lf 5302231115) (lf 954863182198292534) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 15234105376) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 81367618945044) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 954858784151683116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5839167571) (lf 981902372551442490) (lf 5839167571) (lf 5839167571)) (node (lf 16175177933) (lf 127558583386174) (lf 16175177933) (lf 16175177933)) (node (lf 3449251) (lf 990874387568066582) (lf 3449251) (lf 3449251)))) (node (node (node (lf 122887) (lf 126450682724359) (lf 122056931065888) (lf 122887)) (node (lf 3959840803) (lf 981880382318608430) (lf 3959840803) (lf 3959840803)) (node (lf 66526426865689) (lf 8486484175180238897236) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800679) (lf 8117450174931155845132) (lf 8523800679) (lf 8523800679))) (node (node (lf 95667176464518) (lf 112155421147143) (lf 891803990382477350) (lf 95667176464518)) (node (lf 55531042086981) (lf 5234966580) (lf 55531042086981) (lf 55531042086981)) (node (lf 193519952724000) (lf 1022431474152505358) (lf 193519952724000) (lf 193519952724000)) (node (lf 3260685) (lf 1044913185855242254) (lf 3260685) (lf 3260685))) (node (node (lf 5973155865) (lf 1117010363385823239) (lf 972891874627551294) (lf 5973155865)) (node (lf 44535388872717) (lf 1026920777310126134) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 124805575999524) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277139) (lf 999907978860085268) (lf 3277139) (lf 3277139))) (node (node (lf 127005338427555) (lf 131948911951916) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933972369477) (lf 1117019159478976570) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194287) (lf 122059750137936) (lf 16175194287) (lf 16175194287)) (node (lf 3506559) (lf 8117459187627968741398) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79791760605869320014184452) (lf 954863185486839862) (lf 107756703432736) (lf 79791760605869320014184452)) (node (lf 34638441930775) (lf 1026916379263451182) (lf 34638441930775) (lf 34638441930775)) (node (lf 1117012018828214424) (lf 9371981935014948159574) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 66527500640313) (lf 999880490666328078) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 114358941237388) (lf 1117004866700378188) (lf 4161208368) (lf 114358941237388)) (node (lf 56630687948871) (lf 116553870327860) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 138003608666132) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 999907978457432078) (lf 3195173) (lf 3195173))) (node (node (lf 1220749) (lf 1144034161180262490) (lf 999917877686108228) (lf 1220749)) (node (lf 8707854109071898132676) (lf 8486529194683838267446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909387) (lf 1022438072832983078) (lf 909387) (lf 909387)) (node (lf 3539291) (lf 8559982887014198624278) (lf 3539291) (lf 3539291))) (node (node (lf 3825606697) (lf 119852807700524) (lf 3825606697) (lf 3825606697)) (node (lf 121510599237829) (lf 8855392030659290234956) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175145169) (lf 639588116121894924) (lf 16175145169) (lf 16175145169)) (node (lf 116557292929068) (lf 972862187813208090) (lf 116557292929068) (lf 116557292929068))))) (node (node (node (node (lf 548883) (lf 954858787440328750) (lf 972862187813453850) (lf 548883)) (node (lf 26941189349415) (lf 963886874261880876) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104419007622332438) (lf 9372062994310682837068) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023603) (lf 8559964867118130970636) (lf 2023603) (lf 2023603))) (node (node (lf 5033271307) (lf 9060335674) (lf 1044953867785797664) (lf 5033271307)) (node (lf 34638576115739) (lf 9150539919346505515054) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869909) (lf 9372026979807314968678) (lf 6241869909) (lf 6241869909)) (node (lf 210015244697710) (lf 8559982882616152113166) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10182836929063844724740) (lf 139646903238734) (lf 1044949469739221040) (lf 10182836929063844724740)) (node (lf 7047159881) (lf 1035953265466703924) (lf 7047159881) (lf 7047159881)) (node (lf 128108608413863) (lf 124804904976410) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424567) (lf 81367081943060) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 1117024657037197319) (lf 1044957173837004888) (lf 2617548835)) (node (lf 5436448785) (lf 119852807864378) (lf 5436448785) (lf 5436448785)) (node (lf 1941613) (lf 14898978872) (lf 1941613) (lf 1941613)) (node (lf 3408241) (lf 7674593214670058078230) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597603) (lf 112159112134708) (lf 90163711868960) (lf 1597603)) (node (lf 62125695688749) (lf 1144034160575987756) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 1117019159478976590) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564565) (lf 76969975087116) (lf 7852564565) (lf 7852564565))) (node (node (lf 81000834017446539126980612) (lf 131948912001029) (lf 990882084149510180) (lf 81000834017446539126980612)) (node (lf 4765294659) (lf 9372062977818008420398) (lf 4765294659) (lf 4765294659)) (node (lf 139652943790294) (lf 1022438071088152588) (lf 139652943790294) (lf 139652943790294)) (node (lf 3416479) (lf 8117306060842591354894) (lf 3416479) (lf 3416479))) (node (node (lf 963870386017198214) (lf 1144030862041055239) (lf 122059749982264) (lf 963870386017198214)) (node (lf 5302214667) (lf 1080963973643714614) (lf 5302214667) (lf 5302214667)) (node (lf 66527500754985) (lf 16844832800) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342661) (lf 990873288056373268) (lf 3342661) (lf 3342661))) (node (node (lf 1026913085091496068) (lf 1080959575597105196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107586579) (lf 1117010363385823290) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 1022438074846249028) (lf 7584211047) (lf 7584211047)) (node (lf 3375485) (lf 936831191234363414) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1171591) (lf 136347495333893) (lf 114354578391072) (lf 1171591)) (node (lf 100067571941522) (lf 1144009971319865390) (lf 100067571941522) (lf 100067571941522)) (node (lf 119311441764553) (lf 8855464092651374805076) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986667575) (lf 999913475881435148) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731791) (lf 963882479369502796) (lf 990883183661088806) (lf 2214731791)) (node (lf 97926681115943860034904068) (lf 125351036928052) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 843875) (lf 1044959917650018318) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 1044913185855307790) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1144031962157006934) (lf 990910671452045374) (lf 1269787)) (node (lf 100344237589254090412032012) (lf 8043735279319965663286) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899593) (lf 1022425978070679588) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424599) (lf 999917874464882708) (lf 3424599) (lf 3424599))) (node (node (lf 8486285992611741450374) (lf 918834384642424876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51133264076821) (lf 1144050653250650170) (lf 51133264076821) (lf 51133264076821)) (node (lf 1144046262788341934) (lf 990910671921840216) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 117656804573189) (lf 999913476552523798) (lf 117656804573189) (lf 117656804573189)))) (node (node (node (lf 1646727) (lf 981884783385329718) (lf 120952453578784) (lf 1646727)) (node (lf 93696104730989123407855638) (lf 1144009971319914542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558296054712647706) (lf 8486529214475047567450) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 16712130793) (lf 6051207674188580175886) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422724115) (lf 1144026464598868044) (lf 14898626608) (lf 3422724115)) (node (lf 127008023044291) (lf 136347495546932) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474179749) (lf 1022408384944848918) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 8560226076996030562318) (lf 3162407) (lf 3162407))) (node (node (lf 120956615032972) (lf 1080989262411497479) (lf 8117504250012521594950) (lf 120956615032972)) (node (lf 8707854107422429315212) (lf 8855473083357955145782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13355938164704931299370) (lf 15234220080) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3440993) (lf 82467533094934) (lf 3440993) (lf 3440993))) (node (node (lf 15637749927) (lf 136347495383084) (lf 15637749927) (lf 15637749927)) (node (lf 119311307415701) (lf 8855401037858544992332) (lf 119311307415701) (lf 119311307415701)) (node (lf 958547) (lf 5534689831825006821388) (lf 958547) (lf 958547)) (node (lf 125353251864620) (lf 738675005445144602) (lf 125353251864620) (lf 125353251864620))))) (node (node (node (node (lf 1204357) (lf 1080959577006932014) (lf 8560172040397571784730) (lf 1204357)) (node (lf 34637904994319) (lf 1117009263874179116) (lf 34637904994319) (lf 34637904994319)) (node (lf 122610110881991) (lf 1117009263874179150) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 7674539165976971395084) (lf 1859795) (lf 1859795))) (node (node (lf 10403029131) (lf 117653516009477) (lf 8560036937906308562980) (lf 10403029131)) (node (lf 1414162721943142426) (lf 8412697177994545545262) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6241869909) (lf 1022399588180606988) (lf 6241869909) (lf 6241869909)) (node (lf 1720444884563640382) (lf 78069486583822) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117108257235091) (lf 963886877550231636) (lf 127558247841840) (lf 117108257235091)) (node (lf 15638012103) (lf 1080990361923141684) (lf 15638012103) (lf 15638012103)) (node (lf 8781695141208057757862) (lf 1022431474957811738) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277113) (lf 936830091722489876) (lf 3277113) (lf 3277113))) (node (node (lf 11476983971) (lf 1144046255808168048) (lf 11476983971) (lf 11476983971)) (node (lf 132505178579089) (lf 136347495546938) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194605) (lf 124807723647038) (lf 7584194605) (lf 7584194605)) (node (lf 3359091) (lf 82467533226006) (lf 3359091) (lf 3359091)))) (node (node (node (lf 172037) (lf 116557158711348) (lf 122056796831776) (lf 172037)) (node (lf 11215841098488869093392) (lf 1144039658134208556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1144050653250650190) (lf 1777753) (lf 1777753)) (node (lf 16712114389) (lf 882782497342423052) (lf 16712114389) (lf 16712114389))) (node (node (lf 13758505101) (lf 136348368306234) (lf 7674737337554715590692) (lf 13758505101)) (node (lf 13624713411) (lf 954863182198259764) (lf 13624713411) (lf 13624713411)) (node (lf 17047478486) (lf 1022398488803180558) (lf 17047478486) (lf 17047478486)) (node (lf 3211529) (lf 8117315068041846112270) (lf 3211529) (lf 3211529))) (node (node (lf 2214797335) (lf 1026938371710943318) (lf 1044956066809086008) (lf 2214797335)) (node (lf 14698520779) (lf 7822338321638029361206) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738633) (lf 138002668584992) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342667) (lf 1044916484390191124) (lf 3342667) (lf 3342667))) (node (node (lf 1368103) (lf 3892740140) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 1080983764853276730) (lf 14295916739) (lf 14295916739)) (node (lf 8523735143) (lf 1022431477910601798) (lf 8523735143) (lf 8523735143)) (node (lf 3473789) (lf 1044917583901868054) (lf 3473789) (lf 3473789)))) (node (node (node (lf 139271) (lf 139646432870407) (lf 127550328537120) (lf 139271)) (node (lf 64325255864341) (lf 8043600166933097791534) (lf 64325255864341) (lf 64325255864341)) (node (lf 136903762043033) (lf 9372026969911710318676) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783975) (lf 999920072951300108) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 1026932874152804428) (lf 990883183661137958) (lf 3288473613)) (node (lf 117111747322053) (lf 139646432919604) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892579) (lf 124804502323220) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 990869989521604622) (lf 3293461) (lf 3293461))) (node (node (lf 14698111115) (lf 1080983766262743130) (lf 1044956066809086014) (lf 14698111115)) (node (lf 114912724082885) (lf 8412679167994082541622) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 1022438072698765348) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277145) (lf 693636808134836246) (lf 3277145) (lf 3277145))) (node (node (lf 1384489) (lf 981884780365135916) (lf 1384489) (lf 1384489)) (node (lf 102762089264516544363790356) (lf 1026932871938031692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 1044959922616074328) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3892674565) (lf 999920073622388758) (lf 3892674565) (lf 3892674565)))) (node (node (node (lf 1646725) (lf 1080963975053443126) (lf 936856480001851424) (lf 1646725)) (node (lf 100617260679318) (lf 8043699246124900122670) (lf 100617260679318) (lf 100617260679318)) (node (lf 122610379350227) (lf 8855473103149164445786) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712114393) (lf 7305586271203111387150) (lf 16712114393) (lf 16712114393))) (node (node (lf 5570256915) (lf 119852807864325) (lf 120952453578800) (lf 5570256915)) (node (lf 1035945575462789254) (lf 1080980466318344244) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8707908163813707907236) (lf 1022425977131155478) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 8560280120191559106574) (lf 3457325) (lf 3457325))) (node (node (lf 2214780943) (lf 1144039658604183652) (lf 8560262136579375169606) (lf 2214780943)) (node (lf 100949364581849158054887438) (lf 9372062982216054931510) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941707) (lf 124809065988144) (lf 1941707) (lf 1941707)) (node (lf 3424613) (lf 972859988789952534) (lf 3424613) (lf 3424613))) (node (node (lf 3154485291) (lf 981896874993221676) (lf 3154485291) (lf 3154485291)) (node (lf 134704470204565) (lf 8855419052257054507084) (lf 134704470204565) (lf 134704470204565)) (node (lf 974899) (lf 8117234002149041668108) (lf 974899) (lf 974899)) (node (lf 131948911886343) (lf 84666153828378) (lf 131948911886343) (lf 131948911886343)))))) (node (node (node (node (node (lf 155655) (lf 95661404307461) (lf 990876586591256602) (lf 155655)) (node (lf 95668988559498) (lf 1144026463994478636) (lf 95668988559498) (lf 95668988559498)) (node (lf 9003002017000365523092) (lf 9150611993433217990732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023669) (lf 675616913140924428) (lf 2023669) (lf 2023669))) (node (node (lf 1646745) (lf 1144014369836744758) (lf 1044943972181000224) (lf 1646745)) (node (lf 1107986125593821334) (lf 981880382318821422) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245001371) (lf 9372063002007264231514) (lf 122610245001371) (lf 122610245001371)) (node (lf 7852630109) (lf 8559964868217642598414) (lf 7852630109) (lf 7852630109))) (node (node (lf 10403111059) (lf 125353386082382) (lf 1044942872669356080) (lf 10403111059)) (node (lf 5973286983) (lf 1080981565829988404) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 124809469149206) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 675621312126959636) (lf 3211569) (lf 3211569))) (node (node (lf 4228079631) (lf 1117019160351539302) (lf 999917878491414608) (lf 4228079631)) (node (lf 5436465229) (lf 1026932871938015290) (lf 5436465229) (lf 5436465229)) (node (lf 1958059) (lf 15234220088) (lf 1958059) (lf 1958059)) (node (lf 3457383) (lf 738672806421889046) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 1144009971790233646) (lf 8560226083593100328986) (lf 1335431)) (node (lf 131403384938639) (lf 1080981565829988396) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415255) (lf 1144031961552699470) (lf 135804250415255) (lf 135804250415255)) (node (lf 991349) (lf 936825693675978764) (lf 991349) (lf 991349))) (node (node (lf 13624270987) (lf 125351036928005) (lf 1044925280483147812) (lf 13624270987)) (node (lf 4228341807) (lf 9150611976940543574062) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 124803965386764) (lf 6241820749) (lf 6241820749)) (node (lf 17114800369) (lf 1044913185855111182) (lf 17114800369) (lf 17114800369))) (node (node (lf 5838921751) (lf 1035944471588290644) (lf 127550328651832) (lf 5838921751)) (node (lf 15638077641) (lf 1144050653250650164) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 1044959918455324698) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 738671706910261268) (lf 3506491) (lf 3506491))) (node (node (lf 55528894308389) (lf 95661001654316) (lf 55528894308389) (lf 55528894308389)) (node (lf 131955422724240) (lf 1080980466318344250) (lf 131955422724240) (lf 131955422724240)) (node (lf 892973) (lf 124809065988158) (lf 892973) (lf 892973)) (node (lf 3375481) (lf 1044917583901753366) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1351813) (lf 125353251864628) (lf 936839987327189024) (lf 1351813)) (node (lf 3691421747) (lf 1144050653250650156) (lf 3691421747) (lf 3691421747)) (node (lf 5973385289) (lf 9150548947436481200212) (lf 5973385289) (lf 5973385289)) (node (lf 8121147495) (lf 972854491232059404) (lf 8121147495) (lf 8121147495))) (node (node (lf 96216999387275) (lf 139647037456442) (lf 999917875538624548) (lf 96216999387275)) (node (lf 55530236715075) (lf 1116992771199516724) (lf 55530236715075) (lf 55530236715075)) (node (lf 193520221225040) (lf 1022424877082640398) (lf 193520221225040) (lf 193520221225040)) (node (lf 3178765) (lf 936826793187737614) (lf 3178765) (lf 3178765))) (node (node (lf 5972893717) (lf 1080981567373705302) (lf 936857579513495614) (lf 5972893717)) (node (lf 44535388921869) (lf 9150503894947532996662) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205353373736) (lf 127558583386144) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440975) (lf 122055723302932) (lf 3440975) (lf 3440975))) (node (node (lf 100616656707747) (lf 119852807651372) (lf 100616656707747) (lf 100616656707747)) (node (lf 14698569923) (lf 1117018059967332410) (lf 14698569923) (lf 14698569923)) (node (lf 7449731119) (lf 1044959921408114758) (lf 7449731119) (lf 7449731119)) (node (lf 3408255) (lf 8560172038198548529174) (lf 3408255) (lf 3408255)))) (node (node (node (lf 598033) (lf 918834388602028086) (lf 120952453529632) (lf 598033)) (node (lf 1499191) (lf 954858784151781422) (lf 1499191) (lf 1499191)) (node (lf 1117012018962530456) (lf 9150611998930776129622) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 16577650871) (lf 666610814337318926) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956877) (lf 1080976069681348684) (lf 8117504232420335550502) (lf 9731956877)) (node (lf 8412670172895966150788) (lf 1080976068271767604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 1022435872601735188) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408159) (lf 7674737325460087685134) (lf 3408159) (lf 3408159))) (node (node (lf 1269901) (lf 1117012563415990362) (lf 8117504248913009967172) (lf 1269901)) (node (lf 130306960662733) (lf 8855419040162426601526) (lf 130306960662733) (lf 130306960662733)) (node (lf 893027) (lf 1022424878693253158) (lf 893027) (lf 893027)) (node (lf 3440987) (lf 7969687076654419230742) (lf 3440987) (lf 3440987))) (node (node (lf 3288670245) (lf 5234966572) (lf 3288670245) (lf 3288670245)) (node (lf 119311307530437) (lf 8043735291414593568844) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175177961) (lf 138004280361064) (lf 16175177961) (lf 16175177961)) (node (lf 8926117932) (lf 84666556350490) (lf 8926117932) (lf 8926117932))))) (node (node (node (node (lf 286731) (lf 918829990421299246) (lf 122056125906970) (lf 286731)) (node (lf 11068532859376786292748) (lf 131948912164908) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104419557713788998) (lf 9371981929517390020684) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056439) (lf 7674521151578461880332) (lf 2056439) (lf 2056439))) (node (node (lf 1006739467) (lf 112159112134714) (lf 1044949469739221024) (lf 1006739467)) (node (lf 11511025036863824265240) (lf 1144009971320078382) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224362949183415074970) (lf 9372026978707803340900) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 25502253148) (lf 7674539167076483022862) (lf 25502253148) (lf 25502253148))) (node (node (lf 14161240211) (lf 131950455947342) (lf 972891874627551280) (lf 14161240211)) (node (lf 7047028805) (lf 1080983764853276724) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 124804904779802) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424565) (lf 7674539170375017906196) (lf 3424565) (lf 3424565))) (node (node (lf 270361) (lf 1144040757645852679) (lf 1044957173300133968) (lf 270361)) (node (lf 5436465169) (lf 1144026463994478650) (lf 5436465169) (lf 5436465169)) (node (lf 2056363) (lf 124808529051704) (lf 2056363) (lf 2056363)) (node (lf 3391851) (lf 999889287296352278) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597579) (lf 3892740101) (lf 8560280126788628873242) (lf 1597579)) (node (lf 130853629149326) (lf 1035947767908483116) (lf 130853629149326) (lf 130853629149326)) (node (lf 135804116066455) (lf 1144034160575987790) (lf 135804116066455) (lf 135804116066455)) (node (lf 958565) (lf 7674584201973245181964) (lf 958565) (lf 958565))) (node (node (lf 1155085) (lf 126452763508794) (lf 1044925280483213348) (lf 1155085)) (node (lf 69823216672815) (lf 9371981913024715604014) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832804045) (lf 1022425976460066828) (lf 14832804045) (lf 14832804045)) (node (lf 17047683312) (lf 7305649321597894688782) (lf 17047683312) (lf 17047683312))) (node (node (lf 819738705199775878) (lf 1117009264746889300) (lf 122059078811704) (lf 819738705199775878)) (node (lf 6107537483) (lf 963870381587251254) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243913) (lf 16844718112) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195205) (lf 81368021598228) (lf 3195205) (lf 3195205))) (node (node (lf 88255274414891845003001860) (lf 963865983540641836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107603027) (lf 1026938369496236090) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 1022425980218163268) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 1044917583901818902) (lf 3473785) (lf 3473785)))) (node (node (node (lf 188423) (lf 126452897726516) (lf 3758489632) (lf 188423)) (node (lf 3959840787) (lf 1026916379263402030) (lf 3959840787) (lf 3959840787)) (node (lf 8120901705) (lf 8855419056655101018196) (lf 8120901705) (lf 8120901705)) (node (lf 8523800663) (lf 999906878811570188) (lf 8523800663) (lf 8523800663))) (node (node (lf 95667109314694) (lf 112159246368844) (lf 990883183661023270) (lf 95667109314694)) (node (lf 97926090784102505085681668) (lf 116553870164020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585317652275527712) (lf 1022435872199081998) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3293453) (lf 78069486780430) (lf 3293453) (lf 3293453))) (node (node (lf 10268893333) (lf 1117010364392734806) (lf 990906273405468734) (lf 10268893333)) (node (lf 51132727140365) (lf 1080963973643878454) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803301) (lf 124805576065060) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424597) (lf 8117504222524730900500) (lf 3424597) (lf 3424597))) (node (node (lf 127005875298467) (lf 136347495333932) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972369429) (lf 1144040757645852730) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114718439) (lf 124809469624400) (lf 17114718439) (lf 17114718439)) (node (lf 95666437472263) (lf 999907978994302998) (lf 95666437472263) (lf 95666437472263)))) (node (node (node (lf 1187975) (lf 954863185621057590) (lf 108856349278240) (lf 1187975)) (node (lf 31339772698647) (lf 1035923578652409902) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164312) (lf 8559955861018387841038) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 1117004866834595916) (lf 107756703383600) (lf 1204243)) (node (lf 98530627489893313900199942) (lf 117653516173364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 1044959918052671508) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 7969930266636251168782) (lf 3227941) (lf 3227941))) (node (node (lf 14832279693) (lf 1035953267547095140) (lf 8560262135479863541828) (lf 14832279693)) (node (lf 8117504253868195217548) (lf 8855464076158700388406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909355) (lf 138003608813606) (lf 909355) (lf 909355)) (node (lf 3318163) (lf 738672804677025814) (lf 3318163) (lf 3318163))) (node (node (lf 7046832169) (lf 125351036928044) (lf 7046832169) (lf 7046832169)) (node (lf 134705007239381) (lf 9150539935839179931724) (lf 134705007239381) (lf 134705007239381)) (node (lf 1085498367919587536) (lf 639588117061419020) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 117656670355500) (lf 990876586591125530) (lf 117656670355500) (lf 117656670355500))))) (node (node (node (node (lf 548899) (lf 963865986695086126) (lf 990876586591371290) (lf 548899)) (node (lf 26941189349391) (lf 981901273039798316) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110882003) (lf 963886874261880910) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 693631310576697356) (lf 2056419) (lf 2056419))) (node (node (lf 1812062219) (lf 116553870163973) (lf 122060555386912) (lf 1812062219)) (node (lf 1414164371814629418) (lf 9371900848231422787630) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6241869901) (lf 9372063008604333998182) (lf 6241869901) (lf 6241869901)) (node (lf 1720444884563640382) (lf 738668406630514702) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10182981044251920580612) (lf 139646433083399) (lf 990910671452045360) (lf 10182981044251920580612)) (node (lf 13490512069) (lf 1080989262411497524) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 124804905025562) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178809) (lf 81367618813972) (lf 3178809) (lf 3178809))) (node (node (lf 11208532131) (lf 1144046255204073477) (lf 1044957174105440348) (lf 11208532131)) (node (lf 7583965257) (lf 125351037091898) (lf 7583965257) (lf 7583965257)) (node (lf 7584194661) (lf 15235530808) (lf 7584194661) (lf 7584194661)) (node (lf 3441009) (lf 8117315072439892623382) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7158066364012550996100) (lf 112159246352436) (lf 90164114522144) (lf 7158066364012550996100)) (node (lf 62125695688745) (lf 1035953265466703916) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 1144040757645852750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 882782497342357516) (lf 7852564533) (lf 7852564533))) (node (node (lf 9887797121270128132100) (lf 131950321729594) (lf 122056797044772) (lf 9887797121270128132100)) (node (lf 5033746499) (lf 100059450884148) (lf 5033746499) (lf 5033746499)) (node (lf 14967062742) (lf 124809469067276) (lf 14967062742) (lf 14967062742)) (node (lf 3514795) (lf 8560027918612425900046) (lf 3514795) (lf 3514795))) (node (node (lf 963870385950048390) (lf 1144030862645379156) (lf 1044949469739221048) (lf 963870385950048390)) (node (lf 6107521091) (lf 1116992771199549494) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642341) (lf 124807723647008) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162439) (lf 1044916484390125588) (lf 3162439) (lf 3162439))) (node (node (lf 1026913085091496068) (lf 1116988373152940076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 102157552558725185994768402) (lf 1144031961552699450) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8523751535) (lf 124809469526084) (lf 8523751535) (lf 8523751535)) (node (lf 3391869) (lf 972859988790198294) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1237127) (lf 136348368306228) (lf 118753161773088) (lf 1237127)) (node (lf 31339638579237) (lf 819750793585803310) (lf 31339638579237) (lf 31339638579237)) (node (lf 136903762043093) (lf 9371972926716181774420) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130791) (lf 8560226075896518934540) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473615) (lf 963882479503720524) (lf 1044926379994841126) (lf 3288473615)) (node (lf 117111747289283) (lf 126450682773556) (lf 117111747289283) (lf 117111747289283)) (node (lf 811075) (lf 1022401787740766228) (lf 811075) (lf 811075)) (node (lf 3195157) (lf 891790796243058702) (lf 3195157) (lf 3195157))) (node (node (lf 6107127827) (lf 1026940570734198874) (lf 122060286918718) (lf 6107127827)) (node (lf 100344827939109294114947084) (lf 8412670160794827784246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899561) (lf 936838889090973732) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473751) (lf 8560262109091584475156) (lf 3473751) (lf 3473751))) (node (node (lf 8486322021408760414342) (lf 100060793061420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933972254741) (lf 954875276826361932) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 1022438076188426328) (lf 1974385) (lf 1974385)) (node (lf 95666437472300) (lf 8560226081394077073430) (lf 95666437472300) (lf 95666437472300)))) (node (node (node (lf 1187973) (lf 1026920779524898870) (lf 14898675744) (lf 1187973)) (node (lf 93696104730988573316399126) (lf 918829986730311726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558296054712582170) (lf 8855464095949909688410) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 16712130777) (lf 675618012652552206) (lf 16712130777) (lf 16712130777))) (node (node (lf 5570207763) (lf 116557158711374) (lf 127550328602672) (lf 5570207763)) (node (lf 963880284776317062) (lf 139646433083444) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307497435301) (lf 137998776008726) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211559) (lf 8117540248023215046670) (lf 3211559) (lf 3211559))) (node (node (lf 2214813719) (lf 1080989263955099748) (lf 999913479773749318) (lf 2214813719)) (node (lf 8707854109071898083468) (lf 9371981917422762115126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 124807723647024) (lf 1958125) (lf 1958125)) (node (lf 3473761) (lf 882787994900365334) (lf 3473761) (lf 3473761))) (node (node (lf 15637749925) (lf 139646432919596) (lf 15637749925) (lf 15637749925)) (node (lf 134704738771093) (lf 9150548943038434689100) (lf 134704738771093) (lf 134704738771093)) (node (lf 958515) (lf 666609712812425228) (lf 958515) (lf 958515)) (node (lf 125351036813319) (lf 7674584209669826576410) (lf 125351036813319) (lf 125351036813319))))) (node (node (node (node (lf 1335429) (lf 1080959577141149742) (lf 7674737332057157451802) (lf 1335429)) (node (lf 34637770711055) (lf 1144030862041055276) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804653084887) (lf 1144030862041055310) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 8559982881516640485388) (lf 1859763) (lf 1859763))) (node (node (lf 11476770955) (lf 117656670355514) (lf 90163711967268) (lf 11476770955)) (node (lf 11584834533905444192282) (lf 8855419035764380090414) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241869901) (lf 1022401787203895308) (lf 6241869901) (lf 6241869901)) (node (lf 17114783983) (lf 936826793187606542) (lf 17114783983) (lf 17114783983))) (node (node (lf 14295408787) (lf 981901276059746388) (lf 107756703432760) (lf 14295408787)) (node (lf 14027399365) (lf 1117019159478976564) (lf 14027399365) (lf 14027399365)) (node (lf 9076843046387410583718) (lf 1022435873004388378) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309881) (lf 972858889278324756) (lf 3309881) (lf 3309881))) (node (node (lf 12013854883) (lf 1144050653250650117) (lf 12013854883) (lf 12013854883)) (node (lf 131955422757064) (lf 139646433083450) (lf 131955422757064) (lf 131955422757064)) (node (lf 893029) (lf 124807857881150) (lf 893029) (lf 893029)) (node (lf 3391859) (lf 882787994900496406) (lf 3391859) (lf 3391859)))) (node (node (node (lf 303109) (lf 116553870114823) (lf 1044925280483049504) (lf 303109)) (node (lf 91882494582086001678942224) (lf 1080990361923141676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973401685) (lf 8043744303011894837332) (lf 5973401685) (lf 5973401685)) (node (lf 16443547861) (lf 936825693676175372) (lf 16443547861) (lf 16443547861))) (node (node (lf 918813498284261508) (lf 136348502523962) (lf 999907979933827108) (lf 918813498284261508)) (node (lf 13624729795) (lf 963870381587218484) (lf 13624729795) (lf 13624729795)) (node (lf 6241853521) (lf 1022399588314824718) (lf 6241853521) (lf 6241853521)) (node (lf 3227913) (lf 999890386271125518) (lf 3227913) (lf 3227913))) (node (node (lf 3825410071) (lf 1026938371845161046) (lf 127558247841848) (lf 3825410071)) (node (lf 13758980235) (lf 7896125297933001785398) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738601) (lf 124809065988128) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375437) (lf 882786895388983316) (lf 3375437) (lf 3375437))) (node (node (lf 56628540203047) (lf 112155286732844) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916691) (lf 1117012562409111610) (lf 14295916691) (lf 14295916691)) (node (lf 7449927759) (lf 1022435875957178438) (lf 7449927759) (lf 7449927759)) (node (lf 3506557) (lf 7305793441184017317910) (lf 3506557) (lf 3506557)))) (node (node (node (lf 204807) (lf 139647037456436) (lf 4161208352) (lf 204807)) (node (lf 64324987297813) (lf 8412535048407959912494) (lf 64324987297813) (lf 64324987297813)) (node (lf 136903762026697) (lf 9372062998708729348180) (lf 136903762026697) (lf 136903762026697)) (node (lf 17114783959) (lf 5534689832924518449166) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957261) (lf 1026932871938015239) (lf 122056931262502) (lf 5435957261)) (node (lf 125908377247941) (lf 112155421147188) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859779) (lf 124804502372372) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 122055320649742) (lf 3326229) (lf 3326229))) (node (node (lf 119857170497674) (lf 1080983764853276679) (lf 127558247841854) (lf 119857170497674)) (node (lf 121510062301387) (lf 8855401025763917086774) (lf 121510062301387) (lf 121510062301387)) (node (lf 9150634525732254580904) (lf 1044959919126413348) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293529) (lf 693636809208578070) (lf 3293529) (lf 3293529))) (node (node (lf 2751782949) (lf 1080963973643681836) (lf 2751782949) (lf 2751782949)) (node (lf 102762974726248130400632852) (lf 1035940071326990412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992432) (lf 124809469722716) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 8925954092) (lf 8560280124589605617686) (lf 8925954092) (lf 8925954092)))) (node (node (node (lf 1253521) (lf 1080963973643681799) (lf 1044942872669356064) (lf 1253521)) (node (lf 135252212596902) (lf 8412634127599762243630) (lf 135252212596902) (lf 135252212596902)) (node (lf 122610379350219) (lf 9150621008329054142554) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712016089) (lf 7674521152677973508110) (lf 16712016089) (lf 16712016089))) (node (node (lf 10134659219) (lf 119855693643854) (lf 14898675760) (lf 10134659219)) (node (lf 1035945575395639430) (lf 1117009263874179124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003056068993060733092) (lf 1022431474689376278) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 1044957168870948878) (lf 3522861) (lf 3522861))) (node (node (lf 4228128791) (lf 1144039658134208519) (lf 999920076843614278) (lf 4228128791)) (node (lf 12322920481182758551566) (lf 112155421147194) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941675) (lf 124809334456368) (lf 1941675) (lf 1941675)) (node (lf 3457381) (lf 990874387567869974) (lf 3457381) (lf 3457381))) (node (node (lf 3959791659) (lf 1026932871938015276) (lf 3959791659) (lf 3959791659)) (node (lf 9003002018649834406084) (lf 9150566957436944203852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 811091) (lf 999880490532110348) (lf 811091) (lf 811091)) (node (lf 136348368306220) (lf 84666556481562) (lf 136348368306220) (lf 136348368306220)))))) (node (node (node (node (node (lf 286727) (lf 95666437570606) (lf 1044919782925008922) (lf 286727)) (node (lf 26941055131661) (lf 116553870327852) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 9371972922318135263308) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007267) (lf 675616913677795340) (lf 2007267) (lf 2007267))) (node (node (lf 1646761) (lf 1144014369366392839) (lf 972891874627551264) (lf 1646761)) (node (lf 66524279136309) (lf 1035923578652573742) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 9150621013826612281444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 208914994790492) (lf 693632410088325134) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 12013723795) (lf 126452763508814) (lf 936857579513495600) (lf 12013723795)) (node (lf 7047028807) (lf 1117010363385823284) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 138003608682518) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 7674521155976508391444) (lf 3244337) (lf 3244337))) (node (node (lf 4228046863) (lf 1117019160485757030) (lf 8560262142076933308496) (lf 4228046863)) (node (lf 62127843434573) (lf 1035940071326974010) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859787) (lf 107758783856696) (lf 1859787) (lf 1859787)) (node (lf 3211625) (lf 7674584207470803320854) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597575) (lf 1144009971319816199) (lf 999917874867535898) (lf 1597575)) (node (lf 96218677297294) (lf 1117010363385823276) (lf 96218677297294) (lf 96218677297294)) (node (lf 122609976631447) (lf 1035947767908483150) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131109) (lf 122055186186252) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476885643) (lf 125353251864634) (lf 90164114685988) (lf 11476885643)) (node (lf 69823216705583) (lf 9371972905825460846638) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733455565) (lf 124803965452300) (lf 121510733455565) (lf 121510733455565)) (node (lf 2089209) (lf 738668407435853838) (lf 2089209) (lf 2089209))) (node (node (lf 84023517546404981246148614) (lf 1080980467727859796) (lf 936856480001851448) (lf 84023517546404981246148614)) (node (lf 15638143177) (lf 918834384642457654) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498697) (lf 124805575901216) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522875) (lf 7674584206371291693076) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 819750793317302316) (lf 55528894341157) (lf 55528894341157)) (node (lf 1080978823225868432) (lf 1117009263874179130) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7315497005) (lf 15235530814) (lf 7315497005) (lf 7315497005)) (node (lf 3408249) (lf 82467533291542) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1613957) (lf 125351036878855) (lf 972868784883023904) (lf 1613957)) (node (lf 3959857203) (lf 95661404356654) (lf 3959857203) (lf 3959857203)) (node (lf 8120901717) (lf 9371909876321398472788) (lf 8120901717) (lf 8120901717)) (node (lf 8121147479) (lf 122055186432012) (lf 8121147479) (lf 8121147479))) (node (node (lf 783705509597364358) (lf 112155421147141) (lf 8560280132286187012132) (lf 783705509597364358)) (node (lf 55530505183301) (lf 1144014369366392884) (lf 55530505183301) (lf 55530505183301)) (node (lf 193520221224992) (lf 1022425976594284558) (lf 193520221224992) (lf 193520221224992)) (node (lf 3195149) (lf 990869989521489934) (lf 3195149) (lf 3195149))) (node (node (lf 3825475609) (lf 1117010363385823237) (lf 972886377069330494) (lf 3825475609)) (node (lf 42336231399437) (lf 9371864823832450269238) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404901) (lf 138004279394336) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457359) (lf 1044916484390240276) (lf 3457359) (lf 3457359))) (node (node (lf 100617059377319) (lf 125351036878892) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698569875) (lf 1144039658134208570) (lf 14698569875) (lf 14698569875)) (node (lf 16175194343) (lf 1022435876628267088) (lf 16175194343) (lf 16175194343)) (node (lf 3441023) (lf 7674737329858134196246) (lf 3441023) (lf 3441023)))) (node (node (node (lf 598041) (lf 100064484245558) (lf 14898626592) (lf 598041)) (node (lf 31339772796967) (lf 963865983540740142) (lf 31339772796967) (lf 31339772796967)) (node (lf 9150562459341049888920) (lf 9371972927815693402198) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372063017957162926262) (lf 7674512145478718750734) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14026940559) (lf 1080976068271767559) (lf 999913477626265638) (lf 14026940559)) (node (lf 8412670172896167501956) (lf 1117004865827602484) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076773038304280644) (lf 1022438071625023508) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490079) (lf 7969885230639977381902) (lf 3490079) (lf 3490079))) (node (node (lf 14832328845) (lf 1144034161046044762) (lf 999913479639531588) (lf 14832328845)) (node (lf 130306155323533) (lf 9150566945342316298294) (lf 130306155323533) (lf 130306155323533)) (node (lf 893003) (lf 1022431475763118118) (lf 893003) (lf 893003)) (node (lf 3473755) (lf 8117261029244364079126) (lf 3473755) (lf 3473755))) (node (node (lf 3825541157) (lf 116553870164012) (lf 3825541157) (lf 3825541157)) (node (lf 119311307530389) (lf 8412670172889455689804) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057856721) (lf 5534662810227242549260) (lf 132507057856721) (lf 132507057856721)) (node (lf 9060335660) (lf 882790193923620890) (lf 9060335660) (lf 9060335660))))) (node (node (node (node (lf 548875) (lf 95666437734446) (lf 882790193923866650) (lf 548875)) (node (lf 11068532857727317475340) (lf 136347495546924) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104419557713788950) (lf 9150666036628746534988) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023651) (lf 8117243009348296425484) (lf 2023651) (lf 2023651))) (node (node (lf 1812045835) (lf 112159246352442) (lf 990910671452045344) (lf 1812045835)) (node (lf 11511308765289750265880) (lf 8043735274921919152174) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956382669815962) (lf 9372063007504822370404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 208914994790492) (lf 7969687072256372719630) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7748434236364146507923) (lf 136348368306254) (lf 990906273405468720) (lf 7748434236364146507923)) (node (lf 5973352521) (lf 1117012562409111604) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777095) (lf 1022407285701640218) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473717) (lf 999883789603913748) (lf 3473717) (lf 3473717))) (node (node (lf 270353) (lf 1144040758250029158) (lf 999920078051573848) (lf 270353)) (node (lf 5436448841) (lf 116553870327866) (lf 5436448841) (lf 5436448841)) (node (lf 1663147) (lf 124809065988152) (lf 1663147) (lf 1663147)) (node (lf 3457387) (lf 8560027923010472411158) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 8925954100) (lf 1044957169676255258) (lf 1335443)) (node (lf 130853629116558) (lf 1080983764853276716) (lf 130853629116558) (lf 130853629116558)) (node (lf 9076798002144061571270) (lf 1117018059967332430) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958549) (lf 999889286625263628) (lf 958549) (lf 958549))) (node (node (lf 9887652990688889487364) (lf 126450682773511) (lf 936838887815757860) (lf 9887652990688889487364)) (node (lf 8523341879) (lf 9150666020136072118318) (lf 8523341879) (lf 8523341879)) (node (lf 121510666338508) (lf 1022431474018287628) (lf 121510666338508) (lf 121510666338508)) (node (lf 3162371) (lf 7674584203072756809742) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 1117009264881107028) (lf 972891874627551288) (lf 963853893275631750)) (node (lf 5302214723) (lf 981884780365168694) (lf 5302214723) (lf 5302214723)) (node (lf 62129454243881) (lf 15234170912) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227973) (lf 882786895388868628) (lf 3227973) (lf 3227973))) (node (node (lf 88255274414894044227608580) (lf 981880382318559276) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6107619411) (lf 1035945568885194810) (lf 6107619411) (lf 6107619411)) (node (lf 131957302001868) (lf 1022431477776384068) (lf 131957302001868) (lf 131957302001868)) (node (lf 3187075) (lf 882787994900611094) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 131950321729588) (lf 4161142816) (lf 319495)) (node (lf 12282388643) (lf 1080959575597154350) (lf 12282388643) (lf 12282388643)) (node (lf 8120901657) (lf 9150566961834990714964) (lf 8120901657) (lf 8120901657)) (node (lf 8523800631) (lf 999907978323214348) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 954875280114745420) (lf 1044926379994775590) (lf 1187857)) (node (lf 97926681079912863791333380) (lf 117653516009524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1022438071222370318) (lf 1859683) (lf 1859683)) (node (lf 3326221) (lf 936826793187803150) (lf 3326221) (lf 3326221))) (node (node (lf 14563877015) (lf 1144031962022789206) (lf 122059749982270) (lf 14563877015)) (node (lf 51132458639373) (lf 1116992771199713334) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388489) (lf 124805576114212) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490133) (lf 999913476418306068) (lf 3490133) (lf 3490133))) (node (node (lf 127005875364007) (lf 139646432870444) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734814781461) (lf 1117024657037197370) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040911023) (lf 138003609157712) (lf 16040911023) (lf 16040911023)) (node (lf 9060171781) (lf 7969930271034297679894) (lf 9060171781) (lf 9060171781)))) (node (node (node (lf 1253511) (lf 963870384741597238) (lf 114354578505760) (lf 1253511)) (node (lf 34638307581975) (lf 1080959575597203502) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 9372026971011221946454) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872496543863466164280) (lf 5682272792713718054926) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1543675923) (lf 1144026464464650316) (lf 114354578456624) (lf 1543675923)) (node (lf 98531217785703672605851654) (lf 119852807864372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 1022401787874983958) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260709) (lf 8117504219226196017166) (lf 3260709) (lf 3260709))) (node (node (lf 1810581) (lf 1035953267681312868) (lf 999920076709396548) (lf 1810581)) (node (lf 8707800064226900869260) (lf 9150611981338590085174) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811051) (lf 1044959919260631078) (lf 811051) (lf 811051)) (node (lf 3375457) (lf 82466593570838) (lf 3375457) (lf 3375457))) (node (node (lf 7046897705) (lf 126450682773548) (lf 7046897705) (lf 7046897705)) (node (lf 121510599237781) (lf 9371900864724097204300) (lf 121510599237781) (lf 121510599237781)) (node (lf 974965) (lf 7305550241306580729868) (lf 974965) (lf 974965)) (node (lf 119855693643820) (lf 122056125710362) (lf 119855693643820) (lf 119855693643820))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981880385338818606) (lf 122056125956122) (lf 77978150488493595035746308)) (node (lf 34637904994343) (lf 1026937269984591916) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441748167) (lf 981901273039798350) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056403) (lf 693631311650439180) (lf 2056403) (lf 2056403))) (node (node (lf 5033385995) (lf 116557158711354) (lf 1044956066809085984) (lf 5033385995)) (node (lf 1414164371814629402) (lf 8855401021365870575662) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 761947) (lf 1022395190134030348) (lf 761947) (lf 761947)) (node (lf 210015244697662) (lf 78068547059726) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 83418980840614172431630340) (lf 139647037456462) (lf 122060286918704) (lf 83418980840614172431630340)) (node (lf 14027399367) (lf 1117018059967332404) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394310) (lf 1022424877887946778) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211577) (lf 81368021467156) (lf 3211577) (lf 3211577))) (node (node (lf 11476967587) (lf 1144046255673950320) (lf 11476967587) (lf 11476967587)) (node (lf 101553901283135817486237712) (lf 126450682937402) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 925805) (lf 16846143544) (lf 925805) (lf 925805)) (node (lf 3457393) (lf 999890386807996438) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1089541) (lf 8926117940) (lf 891802890870751264) (lf 1089541)) (node (lf 62125695672361) (lf 1080989262411497516) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061472918) (lf 1117024657037197390) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852433461) (lf 936825693676109836) (lf 7852433461) (lf 7852433461))) (node (node (lf 9887797121270329483268) (lf 131948912001031) (lf 1044925280483262500) (lf 9887797121270329483268)) (node (lf 5570617411) (lf 918834384642424884) (lf 5570617411) (lf 5570617411)) (node (lf 139652943790294) (lf 138003608600588) (lf 139652943790294) (lf 139652943790294)) (node (lf 3383707) (lf 7305658328797149446158) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 981902375437156438) (lf 122060286918712) (lf 1253401)) (node (lf 99739700883462732043010058) (lf 1144014369366425654) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 124807857881120) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260743) (lf 936830091722686484) (lf 3260743) (lf 3260743))) (node (node (lf 125355399856260) (lf 1144009971319816236) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430150867) (lf 1026940568519524410) (lf 14430150867) (lf 14430150867)) (node (lf 7584211023) (lf 138003609059396) (lf 7584211023) (lf 7584211023)) (node (lf 3416479) (lf 990874387568115734) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 136347495333895) (lf 120952453464096) (lf 1368199)) (node (lf 31339638579221) (lf 819750794927980590) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441764505) (lf 9371981933915436531796) (lf 119311441764505) (lf 119311441764505)) (node (lf 16712130775) (lf 8117540246923703418892) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957263) (lf 981896877879017548) (lf 882796790993633318) (lf 5435957263)) (node (lf 125907840311491) (lf 131948912001076) (lf 125907840311491) (lf 125907840311491)) (node (lf 811043) (lf 124804502126612) (lf 811043) (lf 811043)) (node (lf 3227925) (lf 936826793187852302) (lf 3227925) (lf 3227925))) (node (node (lf 6107389979) (lf 1026940570868416602) (lf 1044953867785797694) (lf 6107389979)) (node (lf 100344827939107644646129676) (lf 8855392018564662329398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 1022431475628900388) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490135) (lf 999920073488171028) (lf 3490135) (lf 3490135))) (node (node (lf 8486322024707362447494) (lf 954863182198259756) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 51132995510293) (lf 963882476215320652) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722499121) (lf 124809469689944) (lf 62129722499121) (lf 62129722499121)) (node (lf 3490021381) (lf 8117540252421261557782) (lf 3490021381) (lf 3490021381)))) (node (node (node (lf 1253509) (lf 1035927978913873974) (lf 127550328651808) (lf 1253509)) (node (lf 100617327796375) (lf 7822338317239982850094) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765561280206010400794) (lf 9150612001129799385178) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 136905775456473) (lf 675618013189423118) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1812127763) (lf 116557292929102) (lf 114354578505776) (lf 1812127763)) (node (lf 1035937878814244998) (lf 963886874261880884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041039229124) (lf 124804636540950) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 999917874062229518) (lf 3227943) (lf 3227943))) (node (node (lf 2214813711) (lf 1117018060839911524) (lf 8560226107782356140102) (lf 2214813711)) (node (lf 44535523106831) (lf 9150666024534118629430) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941731) (lf 114355853721648) (lf 1941731) (lf 1941731)) (node (lf 3490145) (lf 891795194289324054) (lf 3490145) (lf 3490145))) (node (node (lf 127554691580068) (lf 112155421147180) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510330671253) (lf 9371909871923351961676) (lf 121510330671253) (lf 121510330671253)) (node (lf 974947) (lf 6051198665889813790732) (lf 974947) (lf 974947)) (node (lf 126452763508780) (lf 999889287564787738) (lf 126452763508780) (lf 126452763508780))))) (node (node (node (node (lf 1597573) (lf 1116988374025961518) (lf 999907979262738458) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 981902372551442476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110881943) (lf 981902372551442510) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 76969035431948) (lf 1728691) (lf 1728691))) (node (node (lf 13624254603) (lf 117656804573242) (lf 90164114620452) (lf 13624254603)) (node (lf 34638576148527) (lf 9150566940944269787182) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 124803965255692) (lf 6241820749) (lf 6241820749)) (node (lf 17114783967) (lf 972855590743441422) (lf 17114783967) (lf 17114783967))) (node (node (lf 14295441557) (lf 1026937272199315540) (lf 114354578505784) (lf 14295441557)) (node (lf 14564270277) (lf 1144040757645852724) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 1022438072027676698) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 122055723057172) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 1144050653720461432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912656949392) (lf 963886874261880890) (lf 114912656949392) (lf 114912656949392)) (node (lf 7315693645) (lf 114355853721662) (lf 7315693645) (lf 7315693645)) (node (lf 3424627) (lf 936831191234248726) (lf 3424627) (lf 3424627)))) (node (node (node (lf 565253) (lf 116557292929076) (lf 91262686642208) (lf 565253)) (node (lf 11216124826914795094032) (lf 1144040757645852716) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882133) (lf 8412679184486756958292) (lf 66526426882133) (lf 66526426882133)) (node (lf 136355885383892) (lf 990868890009927692) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1171471) (lf 139646432919557) (lf 7969930278730879074340) (lf 1171471)) (node (lf 14161600707) (lf 981884780365135924) (lf 14161600707) (lf 14161600707)) (node (lf 6241853473) (lf 1022401787338113038) (lf 6241853473) (lf 6241853473)) (node (lf 3260681) (lf 78069084061710) (lf 3260681) (lf 3260681))) (node (node (lf 5972893719) (lf 1035945570965700694) (lf 936856480001851454) (lf 5972893719)) (node (lf 14698504387) (lf 8043699250522946633782) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642313) (lf 124809334456352) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 936830091722735636) (lf 3457357) (lf 3457357))) (node (node (lf 88858040197222780681601030) (lf 5234917420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698602707) (lf 1144034160575987770) (lf 14698602707) (lf 14698602707)) (node (lf 7449927727) (lf 1022438074980466758) (lf 7449927727) (lf 7449927727)) (node (lf 3539325) (lf 7674728322658879438870) (lf 3539325) (lf 3539325)))) (node (node (node (lf 335879) (lf 100064484081718) (lf 107756703383584) (lf 335879)) (node (lf 11363716797751741530148) (lf 9371765740242601426990) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 136903762026649) (lf 8855419057754612645974) (lf 136903762026649) (lf 136903762026649)) (node (lf 17114783927) (lf 666610812324053006) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288604689) (lf 1026932874287022156) (lf 999907980068044838) (lf 3288604689)) (node (lf 7822338331541218279556) (lf 954875276826345524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859747) (lf 1022424877485293588) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 1044913185855356942) (lf 3162391) (lf 3162391))) (node (node (lf 10403094669) (lf 1080983766396960858) (lf 999907982081310788) (lf 10403094669)) (node (lf 121510062301381) (lf 9150548930943806783542) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579047833768) (lf 124805710217254) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342681) (lf 693636810148102166) (lf 3342681) (lf 3342681))) (node (node (lf 3288670247) (lf 1116992771199516716) (lf 3288670247) (lf 3288670247)) (node (lf 102762974726246480931749908) (lf 1117004865827618892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488510795824) (lf 138003609256028) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 9060171820) (lf 1044957169407819798) (lf 9060171820) (lf 9060171820)))) (node (node (node (lf 1384593) (lf 1080963975187660854) (lf 936857579513495584) (lf 1384593)) (node (lf 135252212596886) (lf 8855355985369596788782) (lf 135252212596886) (lf 135252212596886)) (node (lf 122610379350171) (lf 9371981937213971415130) (lf 122610379350171) (lf 122610379350171)) (node (lf 1121531563521933528) (lf 7969669057857863204878) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10403094675) (lf 119852807864327) (lf 127550328651824) (lf 10403094675)) (node (lf 1646665) (lf 1144030862041055284) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 1130517865746268182) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 5682272796012252938260) (lf 3359023) (lf 3359023))) (node (node (lf 4228128783) (lf 1144039658738401380) (lf 8560280150977884684358) (lf 4228128783)) (node (lf 12322920481182758518798) (lf 954875276826345530) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1958115) (lf 15235530800) (lf 1958115) (lf 1958115)) (node (lf 3359079) (lf 122055857274902) (lf 3359079) (lf 3359079))) (node (node (lf 3959808043) (lf 1035940071326973996) (lf 3959808043) (lf 3959808043)) (node (lf 8117540287063797563540) (lf 9371927886321861476428) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 811059) (lf 5682272791614206427148) (lf 811059) (lf 811059)) (node (lf 139646903238700) (lf 882790193923751962) (lf 139646903238700) (lf 139646903238700)))))) (node (node (node (node (node (lf 548871) (lf 95661404307463) (lf 936833390257569818) (lf 548871)) (node (lf 26941055082509) (lf 119852807864364) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 8855473095452583051340) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 675616914080448524) (lf 2007251) (lf 2007251))) (node (node (lf 7379454317793767374980) (lf 1144014369970962486) (lf 990906273405468704) (lf 7379454317793767374980)) (node (lf 66524279136281) (lf 1080959575597367342) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 9371981942711529554020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 25502318700) (lf 693632411162066958) (lf 25502318700) (lf 25502318700))) (node (node (lf 14161207443) (lf 126452897726542) (lf 990900775847247920) (lf 14161207443)) (node (lf 5436416069) (lf 1144031961552699444) (lf 5436416069) (lf 5436416069)) (node (lf 108202919607636519910162470) (lf 1044959918186889238) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3260721) (lf 8117243013746342936596) (lf 3260721) (lf 3260721))) (node (node (lf 1288063580436119566) (lf 1144040757645852677) (lf 999920077514702928) (lf 1288063580436119566)) (node (lf 5436465225) (lf 1080976068271767610) (lf 5436465225) (lf 5436465225)) (node (lf 1859755) (lf 124807723647032) (lf 1859755) (lf 1859755)) (node (lf 3309929) (lf 7969732112650693017622) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1204363) (lf 1144009971924451374) (lf 8560262112390119358490) (lf 1204363)) (node (lf 130853629149350) (lf 1144031961552699436) (lf 130853629149350) (lf 130853629149350)) (node (lf 118211661586583) (lf 1080983764853276750) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131093) (lf 1044912086343483404) (lf 8121131093) (lf 8121131093))) (node (node (lf 13624369291) (lf 125353386082362) (lf 936838887815708708) (lf 13624369291)) (node (lf 8523341883) (lf 8855473078959908634670) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 124803965501452) (lf 14832853205) (lf 14832853205)) (node (lf 2089201) (lf 738668407972724750) (lf 2089201) (lf 2089201))) (node (node (lf 118209782161559) (lf 1080980466318344199) (lf 990899676335603768) (lf 118209782161559)) (node (lf 1663051) (lf 100060793094198) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 124805710135328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3350935) (lf 8560027921910960783380) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 95661404307500) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728595) (lf 1144030862041055290) (lf 1728595) (lf 1728595)) (node (lf 16175177957) (lf 16846143550) (lf 16175177957) (lf 16175177957)) (node (lf 3424633) (lf 936831191234314262) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 126452763508788) (lf 990883183660941344) (lf 1105927)) (node (lf 3959873587) (lf 963865983540690990) (lf 3959873587) (lf 3959873587)) (node (lf 5973385241) (lf 8412697198885266473044) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 7674728317161321299980) (lf 8121147447) (lf 8121147447))) (node (node (lf 79174434898054) (lf 112159112151116) (lf 91263223595046) (lf 79174434898054)) (node (lf 55531042054213) (lf 112155286782004) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520221159456) (lf 936826794463068174) (lf 193520221159456) (lf 193520221159456)) (node (lf 3244301) (lf 122055320535054) (lf 3244301) (lf 3244301))) (node (node (lf 5972959257) (lf 1117010364258517078) (lf 122059078811710) (lf 5972959257)) (node (lf 51132727140421) (lf 981884780365332534) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835916005) (lf 1022408385884373028) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244369) (lf 8117450179329202356244) (lf 3244369) (lf 3244369))) (node (node (lf 100617059360931) (lf 126450682724396) (lf 100617059360931) (lf 100617059360931)) (node (lf 1744981) (lf 1080990361923141690) (lf 1744981) (lf 1744981)) (node (lf 17114734831) (lf 1022438075651555408) (lf 17114734831) (lf 17114734831)) (node (lf 3473791) (lf 7969885235038023893014) (lf 3473791) (lf 3473791)))) (node (node (node (lf 598057) (lf 100064618463286) (lf 127550328602656) (lf 598057)) (node (lf 34638441930791) (lf 981880382318657582) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117012018962432152) (lf 9150621006130030886998) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2039929) (lf 8117234003248553295886) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 1080976069815566412) (lf 999917875672842278) (lf 14026940557)) (node (lf 1630279) (lf 1144026463994478644) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 124809469132820) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 8117459183229922230286) (lf 3178789) (lf 3178789))) (node (node (lf 1810587) (lf 1144034160575987719) (lf 8117540277710028996676) (lf 1810587)) (node (lf 121509793800333) (lf 9371927874227233570870) (lf 121509793800333) (lf 121509793800333)) (node (lf 892971) (lf 1022435873809694758) (lf 892971) (lf 892971)) (node (lf 3490139) (lf 999883789738131478) (lf 3490139) (lf 3490139))) (node (node (lf 7046766629) (lf 117653516009516) (lf 7046766629) (lf 7046766629)) (node (lf 117112149942421) (lf 8486457149184428113996) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175177937) (lf 639588115048153100) (lf 16175177937) (lf 16175177937)) (node (lf 116557158711340) (lf 936833390257373210) (lf 116557158711340) (lf 116557158711340))))) (node (node (node (node (lf 286739) (lf 95666571952174) (lf 936833390257618970) (lf 286739)) (node (lf 1433647) (lf 139646433083436) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713690646) (lf 9372026965513663807564) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023635) (lf 999881590043754508) (lf 2023635) (lf 2023635))) (node (node (lf 2885787659) (lf 8926117946) (lf 122060286918688) (lf 2885787659)) (node (lf 11511308765289616048152) (lf 8855392014166615818286) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810525) (lf 9150666050922397696102) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 999883789201260558) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 136348502523982) (lf 122059749982256) (lf 1220629)) (node (lf 7047094345) (lf 1144034160575987764) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288199) (lf 124804904910874) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522869) (lf 738671705165398036) (lf 3522869) (lf 3522869))) (node (node (lf 1335331) (lf 1117024657037197317) (lf 8560280160873489334360) (lf 1335331)) (node (lf 7583965261) (lf 117653516173370) (lf 7583965261) (lf 7583965261)) (node (lf 9224444023323630321834) (lf 124809334456376) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3285391) (lf 7305658333195195957270) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3892740103) (lf 90163174998048) (lf 1597587)) (node (lf 1071952929991475342) (lf 1117012562409111596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8191327264458147414166) (lf 1144039658134208590) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958517) (lf 76969572433932) (lf 958517) (lf 958517))) (node (node (lf 9887797105876965343236) (lf 126452897726522) (lf 972867685371592740) (lf 9887797105876965343236)) (node (lf 8523341871) (lf 9372026949020989390894) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612375) (lf 1022435872064864268) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227907) (lf 7969732108252646506510) (lf 3227907) (lf 3227907))) (node (node (lf 7896026202252887867526) (lf 1144030862511161428) (lf 990906273405468728) (lf 7896026202252887867526)) (node (lf 6107553867) (lf 1026920777309962294) (lf 6107553867) (lf 6107553867)) (node (lf 66527500755017) (lf 15234220064) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260741) (lf 936830091722620948) (lf 3260741) (lf 3260741))) (node (node (lf 92370051022980) (lf 1035923578652311596) (lf 92370051022980) (lf 92370051022980)) (node (lf 5839151123) (lf 1080981565829988410) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 1022435875822960708) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 891795194289569814) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 131950455947316) (lf 107756703318048) (lf 581639)) (node (lf 12282388627) (lf 1116988373152989230) (lf 12282388627) (lf 12282388627)) (node (lf 103972048106303450790821912) (lf 9371927890719907987540) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7986798679) (lf 7969930265536739541004) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973581) (lf 954875280248963148) (lf 936839987327336486) (lf 1140973581)) (node (lf 97926681115941660810297348) (lf 119852807700532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827491) (lf 124809469083662) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 990869989521555470) (lf 3162383) (lf 3162383))) (node (node (lf 14563877013) (lf 1144031961552699399) (lf 1044949469739221054) (lf 14563877013)) (node (lf 100344827939109294114947140) (lf 1144014369366589494) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 1022424878559035428) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408215) (lf 8560226080294565445652) (lf 3408215) (lf 3408215))) (node (node (lf 6715398561535624495238) (lf 100059450884140) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51133264076869) (lf 1144046255204073530) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114718383) (lf 1044959922079203408) (lf 17114718383) (lf 17114718383)) (node (lf 9060335621) (lf 8117504223624242528278) (lf 9060335621) (lf 9060335621)))) (node (node (node (lf 1384583) (lf 981884783251111990) (lf 118753161887776) (lf 1384583)) (node (lf 93696104730989123407855654) (lf 1116988373153038382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558296054712647754) (lf 9372062999808240975958) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 13872496543863466033208) (lf 675618011578810382) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1812111379) (lf 1144026463994478599) (lf 120952453529648) (lf 1812111379)) (node (lf 98531217821732469624815622) (lf 131948912164916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644037) (lf 124804636344342) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309861) (lf 999913476015652878) (lf 3309861) (lf 3309861))) (node (node (lf 1810573) (lf 1080989263820882020) (lf 7969930297422576746566) (lf 1810573)) (node (lf 8707854109071898132620) (lf 9371972910223507357750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 614443) (lf 15234170928) (lf 614443) (lf 614443)) (node (lf 3408225) (lf 82467130441750) (lf 3408225) (lf 3408225))) (node (node (lf 11342766245) (lf 131948912001068) (lf 11342766245) (lf 11342766245)) (node (lf 134704738771141) (lf 8486466156383682871372) (lf 134704738771141) (lf 134704738771141)) (node (lf 958563) (lf 7674485122781442850828) (lf 958563) (lf 958563)) (node (lf 125351036813317) (lf 1044919782924877850) (lf 125351036813317) (lf 125351036813317))))) (node (node (node (node (lf 1138821) (lf 1026916381478387758) (lf 1044919782925123610) (lf 1138821)) (node (lf 26941189316623) (lf 1080980466318344236) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748119) (lf 1080980466318344270) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056371) (lf 693631312589963276) (lf 2056371) (lf 2056371))) (node (node (lf 9597722763) (lf 116557292929082) (lf 127558247841824) (lf 9597722763)) (node (lf 1414164371814563866) (lf 9150548926545760272430) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 51133398294605) (lf 1022398488668962828) (lf 51133398294605) (lf 51133398294605)) (node (lf 210015244632126) (lf 78069083930638) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10182981059645284720644) (lf 963886877416013908) (lf 122060555386928) (lf 10182981059645284720644)) (node (lf 14564270279) (lf 1144039658134208564) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394278) (lf 1022425977399590938) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227961) (lf 891794094777696276) (lf 3227961) (lf 3227961))) (node (node (lf 12013838499) (lf 1144046255204073479) (lf 12013838499) (lf 12013838499)) (node (lf 132505178579145) (lf 131948912164922) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194637) (lf 127558583386168) (lf 7584194637) (lf 7584194637)) (node (lf 3482023) (lf 82467130572822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106501) (lf 9060335668) (lf 936838887815544864) (lf 106501)) (node (lf 62125695672337) (lf 1117018059967332396) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798001593970114710) (lf 1144046255204073550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 990868890009862156) (lf 16712114405) (lf 16712114405))) (node (node (lf 13758472331) (lf 131950455947322) (lf 7674728330355460833316) (lf 13758472331)) (node (lf 13356277955) (lf 100060793061428) (lf 13356277955) (lf 13356277955)) (node (lf 17047478490) (lf 1044959917515800588) (lf 17047478490) (lf 17047478490)) (node (lf 3178761) (lf 7674593210272011567118) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 981902375571374166) (lf 122060555386936) (lf 1677910037)) (node (lf 13758980291) (lf 918834384776822838) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227497) (lf 124808529051680) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342663) (lf 972858889278521364) (lf 3342663) (lf 3342663))) (node (node (lf 125355601207428) (lf 100059182432300) (lf 125355601207428) (lf 125355601207428)) (node (lf 14698586323) (lf 1035947767908483130) (lf 14698586323) (lf 14698586323)) (node (lf 7584210991) (lf 1044959921273897028) (lf 7584210991) (lf 7584210991)) (node (lf 3441021) (lf 122055857520662) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1630343) (lf 139646903238708) (lf 14898561056) (lf 1630343)) (node (lf 31339638464533) (lf 7822239238048180518958) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043081) (lf 9150666041026793046100) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130743) (lf 999917873928011788) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 981896878013235276) (lf 936839987327385638) (lf 2214731789)) (node (lf 125908377182403) (lf 136347495383092) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876195) (lf 124804502257684) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 972855590743687182) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 1035947770123173978) (lf 122060555386942) (lf 14698111123)) (node (lf 100344827939109294114897932) (lf 9371900852629469298742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 1022435873675477028) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227993) (lf 8560280123490093989908) (lf 3227993) (lf 3227993))) (node (node (lf 8486322024707295297670) (lf 963870381587218476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102762974726248130400632900) (lf 981896874993238092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 138003609223256) (lf 62129454063665) (lf 62129454063665)) (node (lf 9060122668) (lf 999917874599100438) (lf 9060122668) (lf 9060122668)))) (node (node (node (lf 1384581) (lf 1080963973643681797) (lf 891820483057057824) (lf 1384581)) (node (lf 135801968320663) (lf 7896125293534955274286) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558295504352788506) (lf 9371972930014716657754) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 16712114409) (lf 675618013592076302) (lf 16712114409) (lf 16712114409))) (node (node (lf 3422740499) (lf 117656804573262) (lf 118753161887792) (lf 3422740499)) (node (lf 8486466154191170060422) (lf 981901273039798324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 1022424877619511318) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 999920073085517838) (lf 3260711) (lf 3260711))) (node (node (lf 4228128795) (lf 1144039658134208517) (lf 999917877820325958) (lf 4228128795)) (node (lf 12322920481182758551622) (lf 9372026953419035902006) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056429) (lf 124808529051696) (lf 2056429) (lf 2056429)) (node (lf 3514795) (lf 936831191234117654) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 963882476215304236) (lf 1400875) (lf 1400875)) (node (lf 134705007206549) (lf 8486484170782192386124) (lf 134705007206549) (lf 134705007206549)) (node (lf 974931) (lf 666609713886167052) (lf 974931) (lf 974931)) (node (lf 131950321729580) (lf 999890387076431898) (lf 131950321729580) (lf 131950321729580))))) (node (node (node (node (lf 1138823) (lf 1116988373152940039) (lf 8117504225823265783834) (lf 1138823)) (node (lf 91277957943849737030778894) (lf 1026938369496236076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415303) (lf 1080981565829988430) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056518695862450) (lf 76969974956044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403045515) (lf 119855693643834) (lf 936838887815643172) (lf 10403045515)) (node (lf 4228341815) (lf 9371927869829187059758) (lf 4228341815) (lf 4228341815)) (node (lf 761941) (lf 1022407284762116108) (lf 761941) (lf 761941)) (node (lf 17114718431) (lf 990869989521358862) (lf 17114718431) (lf 17114718431))) (node (node (lf 954846693886673028) (lf 1026937272333533268) (lf 120952453578808) (lf 954846693886673028)) (node (lf 15638012101) (lf 1117024657037197364) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 124809469181978) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 1044916484389994516) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 1144050653250650119) (lf 1351717) (lf 1351717)) (node (lf 1080978823225868432) (lf 981901273039798330) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7315693613) (lf 124808529051710) (lf 7315693613) (lf 7315693613)) (node (lf 3506547) (lf 990874387568001046) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1155205) (lf 117656670355508) (lf 91263626166304) (lf 1155205)) (node (lf 11216124826914660876304) (lf 1117024657037197356) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973401673) (lf 8486466160781729382484) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 122055186382860) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 139646903238714) (lf 999913477492047908) (lf 5301985295)) (node (lf 8338874188302428700867) (lf 1026920777309929524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241787937) (lf 124804099473422) (lf 6241787937) (lf 6241787937)) (node (lf 3293449) (lf 78069486714894) (lf 3293449) (lf 3293449))) (node (node (lf 2214797333) (lf 1035945571099918422) (lf 972885277557686334) (lf 2214797333)) (node (lf 14698504331) (lf 8412634131997808754742) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642281) (lf 15235530784) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359055) (lf 972858889278570516) (lf 3359055) (lf 3359055))) (node (node (lf 88859811084653856798556166) (lf 116553870114860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134467) (lf 1035953265466703930) (lf 14430134467) (lf 14430134467)) (node (lf 8523735119) (lf 124809469542470) (lf 8523735119) (lf 8523735119)) (node (lf 3359103) (lf 8117450180428713984022) (lf 3359103) (lf 3359103)))) (node (node (node (lf 598023) (lf 100064618299446) (lf 114354578456608) (lf 598023)) (node (lf 11363716797751741530132) (lf 918829986595946542) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1117012018962530504) (lf 9150566962934502342742) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 16577781975) (lf 6051198666989325418510) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 1035940073407561804) (lf 8560181054193896308774) (lf 5436088337)) (node (lf 8412634141899923931268) (lf 963882476215304244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1022425976996937748) (lf 1876069) (lf 1876069)) (node (lf 3227927) (lf 7674728318260832927758) (lf 3227927) (lf 3227927))) (node (node (lf 1269909) (lf 1117012563281772634) (lf 8560181070686570725444) (lf 1269909)) (node (lf 130306155323589) (lf 9371909859828724056118) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052578913616040) (lf 124805710282790) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359067) (lf 7231817313704694988822) (lf 3359067) (lf 3359067))) (node (node (lf 3825541159) (lf 1144014369366392876) (lf 3825541159) (lf 3825541159)) (node (lf 102762974726248130400518164) (lf 1144026463994495052) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194345) (lf 1044959922884509788) (lf 16175194345) (lf 16175194345)) (node (lf 112159112134700) (lf 84665616826394) (lf 112159112134700) (lf 112159112134700)))) (node (node (node (lf 1646737) (lf 1116992772072472630) (lf 990900775847247904) (lf 1646737)) (node (lf 1107986125593821334) (lf 9150503890549486485550) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733373595) (lf 9150666044325327929434) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089211) (lf 8117243010447808053262) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 119855827861582) (lf 936856480001851440) (lf 12013707411)) (node (lf 4899528773) (lf 981902372551442484) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 1022435872735952918) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 675621310113693716) (lf 3408175) (lf 3408175))) (node (node (lf 1812127759) (lf 1080990363332509798) (lf 1044957172629045318) (lf 1812127759)) (node (lf 12322920480632667160590) (lf 963882476215304250) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056431) (lf 16846143536) (lf 2056431) (lf 2056431)) (node (lf 3408231) (lf 1044917583901622294) (lf 3408231) (lf 3408231))) (node (node (lf 11745452195) (lf 1080976068271767596) (lf 11745452195) (lf 11745452195)) (node (lf 9003002018649834406036) (lf 8486529206778466173004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 679987) (lf 675616912067182604) (lf 679987) (lf 679987)) (node (lf 139647037456428) (lf 936833390257504282) (lf 139647037456428) (lf 139647037456428)))))))
set_option maxRecDepth 524288 in
private def p33799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ec14b52258b9208aa42ad19f0c5a4772428c2970e4a11da3dfc3bd057a0bca202c1e3034d0ff61fe860708091c9639287290ed11d463d487508f071ca439245718f2e1e0a231c2a124490cc6123829f052509261248b2306622c342b88b1f0b52118c572457184922c8c2d98ad70ae20a9c34b45718b221efc3e087b10ae248ec572457186622c342c892348663272c1248b2315ae0cc494787b10f8207ec2b882a70f1b1efc38e86930bf20a4a2b8c24924ca2c8a198c2491646164419883bd076e2c1457d864b09462b942d48b1f0b6648ec21fc7b10f821efc34843318af2123c2bb848b02a209245918ad7065b0a9c8d5424b8ba61aaa124d22b161a2b5c2c8857b0af215dc2b98af1250e092424784a1093e2b9457d85ab0b520edc4e58b15163e122c0fd85b502a248ec3dc87b10f2e1f043ca871d0bba17648d082310a422b0c5279281163509269158b0d252a2bc494384af160a2b5c2c885790aee2154428928f0f721ec43d987970f821ed43a2878d0f2a1c743b79299098e130c0c5818d087610fc57d86a7094e2c7c24585b502a217742ec81eb00d21adc3d686ad253a2b942d589cb162a07ec26782990ae2092c1248331065a005294ec34106520e6c1bd929b82fa452a94acad724564a545865299877a0edc58291cf15f54a562bb8573252a465456152978ede131294ac5910af215dc123829f252a0e9c1de83b7160a2bec328862d0d0e158c3d8848f0f82122438e815105294a562bc8577090a12342478151251e4a4e14a9291a3b21ec2915cad7092a4a3c3d887c10ebe48ac945528f8b221a2a946c3ad08dd4a2e0aa8472a5131ed43b7528787120e0c58f85a915c94a163d8873f8f821cfa913c4d1244d4a0e32485b90d214a060e68226a4ff161430c848aa4fb0ba428152418eea490293dc38f098d49e62148282a4ef0c7c043527586720edc252848aa40f481c03447178f421c5a939c1f30ab91d6e3ad871b8ed61c6a938c3ad081949be2d98690a4db1e342b8526b8b92089a934c62d15f51ac635887b2a4cf0e142ee52318656168491846b58d6a1ec434352658b7e2bc2931c2db06d149863e0875ea48311cc23885692481497e2df8696a4bb02fc76d51df8c9a1a523bac7bf0f861ad435887b10ec2477a359c6b30ee948260349209051d496e081813288c7493c578445f8876103221ac5a324ae1a421ddc45f0106118a1dcc3b9077600ca217c4350c1e10ba342c685245a496632485b90d25142e268850aa4af48b4345525583e207bc27b525389b213740e847898d6a1e242b852518d1a15c43d887c10f111d9e3598766a49f168424d924da4921a14925c7b10d6a1d7c3df91c6a4930cbc2df85ed0be21a44923c3a108dd49163da8760a4870cec19b803287430e843b05229a4521f12920c5f70d2148fe26d84dd006548ee2d5923b162948f632586908e7b1e5c39e523b8c561a1a91cc5db246f1ecc3da8790a14b07b40f390a4a46b0cac91852338756125c23752318f861ac43b087bf0d6a1ec424d86850be211ba917c5ab0b1d48b690b87bea4570cbc57852298f521e023c5c78b0ae1489e174850a8ea71e0c3cb8752a44b091c14952238ace15bc2ee821306f548860fe82470535487e0a6812aa43b0ea4205521b8702176290cc75f242f1f043d847018f2e1c0290ac0cb0192009c03d812ca427073c2e681d2a42303ec08f520f80aa073c2e68732a41b195c33e520b851a01a4904c719240f1e3c35e5205849e187c083827ca4070adc17a41b1808607bc0d84101877a121a07fc10101fe187a900c12b0cc604b28ccc661233147fe18a839ea3fb184430e842c8827104c20d861ea3f747ec82581ed20b147ee0f481eb20cd47e626c85130b1d06c60c981b0a3e7015c8f951f7a0d60c1483a51f1a3e241ec183908aa0ef41dc18082ff20f141de83e830720ed47d669a83011a6d47ce15d82f2a3e30c3c1859078a3df07a414551ed8906163a8f5c3390b1d47a618a83a2a3cf17a41d251e580ae0c6404351e389b219fc32c861e8dd31ebc374473383de01540c981d28e3f1eb439946e38e3e1ed437151e18e3a1c8c35a86b30f621d9c8efc47108e617c48eec5650d191c8615180bf030d1a6632682ad0d31158e2b1868d0f621ad438e8799052615b430045638ac6159c30082930f3a1ea439051db8caa115c21651d98f821c720e1c24d038609ea8ebc2470c9a0a6c8ead1b90d25474e8e284c287431ac43e1439b873601fc1d051d187060ca41a951af899e18cc2cf91aea39f10ec26151cd89ae13d28e5c6630c3d472634083390915471e2df832f0d2217dc23751c5a3361db28e1c4d705b613f28e0c62f237f168c34351b5992246d41538bc6a36b32445e391b50f621ad438e87bf237b1a5434b85f90ad60a4a8dad1b50c5e2c628dac6870b4628ea8d5d1b50d6a1ec48d5871f0d6246ee3e186950d2e17b42b08686a3570a542f991aaa3731f0c8dbc7b50e3d46d638e87bf052a17e434a51b3848a0a4a8d8c4cf235f069427451ad8706130a8d5c2970ace1a1a8d4c75f0ec21ad435887b10f86469e34285610d211e2e3da878aa34b188c8d1c5a10d0d46861238298a33f0eac24c846ea33b055414b519b8f821efa8ccc4d90b9a073428e519785760bea8cac65d0d41155e19482e906ed15562aa80850aad) (ReplayFast.packedGroup 6 0xb2c9a6c73100d14d2e3cb93498cd64d1e39a87a2a68b147c33553438d621d3a9a0c79b0f854cfe3b38600a67b027c062533b8d621e9299cc6250a4619b294bc855252d4cde3d8926125162cc299ac62f0d1145167e3818522894cce115822d03fe074a998c7090d714cbe97f8472a65b091414a532b813e032a983c5ab260d4ca625583faa64f1ae4384823ca3af16748eb53258b461a32991c2a716614c860c6920aa63f10340bd84c4a63b0edc25282db07f5215692286b110a94c6e09286dd0d5d4c6631d91cca4c716ac9315317813e031a98ac6b10d194c4e3dd868ca6231294987c3b709094c361c19172a617168434653098b5618ec983c2db2399479e31691e6a60b486434445578706155a981c6232603168424d92f125ff486434652fd81ca032297dc7450ec94be6222849109854bde0ba84c6a5eb106423352f38d66130a8e7c49f239d4bc61d692ef89364bb6195846ea5d707a490552e987564b6e197846ea5930f5c3a48762a55f4a448d9527d820604aa936c6230d0d48d631384450cd548ce35c8709047d488e2d084a10d0948862d189daa42b0ef424251e7893e1a228ebc2c909c91f06220866a8f6b07f414d47af856e0bda3c5c78b0efd1eb6291866a8f53051490547a7887a19aa3d0c32b24651e7e01b92ae8f33170c91147978c9e49f23cac59524691e3e19091e68f0f0a848eb45578b76155a3bec4d125b51de634092c8880b00ec202477780a648523b5c29d2441142626885088a0f134428344e5899e1392088c0390221140e2688502835300ec0d441ab807606aa0d3c03b034d0b3601e82cc859700f416542cf807a0b3a058c037016102ce01b80b2815b00dc05640af806e02ba05ac037016904960258124822b00e408a40c1809203020dfc04d037d070602681c0837b01340de41178072045a168c03d05a106b601d81ac822700e408942ed809e0bb2177c04f05dd0bae02782ea8a0b134428246bf8f821afa39ac7c10ef91cbe3c7872e8def1e3c37b46ed8f1e1bb2364c78f0d911c1e3c787068e5b1e3c39a40158f420052394c7a10e591bd63d086f48dbf1e8436f46d58f421b52387c7290e1d1bee39486fa8eab1ddc3aa474d8eee1d32372c7770dc91d863cb926c8ebb1e5c3ca474b8f521e9a385c7a90e151d263d4874a8e4f1ea43bc43358e4e0cd2398c7270e611ce6393875c8e6f1c9c39b472b8ed61e1a384c76b0e111bbe3b586ee8de31ebc39546ad8f5a1ab2360c7ad0de118063cf86008d7f1e6430043b38e920eca19ac739066901a636080688d731afc03446b78d7201a2357c6b700d10056357801488ef0a9c0aa82950bfe0a5c2b785f90ad61a4c3e187b50ec211da273c4cf09cd13a626784e8a5af015c96b52d580a24b5290fc053243d4ab626c92ac8f7f015c3df520180a64802907c1ef241d484e02a9212a4ab135c92a521180824842901c0572405496e029925aa5cf16fc91e41018d0204020e7c055039d074602a81d083a701540e941d780aa075a17bc05705ed0bee02b82fa85eb015c17a42f380ae0bca17cc05705f1465e02b91968d4319fc35051958cfe46520eac05503a912263408488890f1a04243448d8d021232242c6810909122e340848a833b13740ce42bf89b60afa065c0510195147626c851c825b014c096412f80a604ba099c053026504c602981308193014406440c580a20312063c051018d02ee01f80ba823f010408f412b80a604aa27bc4d709ed13ee26b84fa8a37136428d451989b2146228bc4d90a2d145626c8514835f010c0d741b7808606da0d9c043036506d602181b485bf011416f42dd808a0b72171c04505c50b8602282e085cb011417244f989ae13e227ec4d709f94b6602892d8a4eb1a0493a44f58b4e13d293fc68124fd494e02a92528d5b1ab400a52e581c2482a802d00520b205d476452e38146163a970c06902221b4c35c52df8c3e043496e43c1877e0f0401952dd8b0e1614054923ea5b716e428252d981ca4b5296bc2bb05e94b5605180c6a42f13640e69216a5a7167c0d28208a5a3015c21752cf86520e0c1bd52cd88a610ba965c3b508014b2631c83b70c3d4b1e81c8f1d04ae419278bcf191cba0dd478b4e699e9a39a41ba8f48a58b18ac961c1fd25130a9496147b3a5121eca961c5c10f194b060a0920aa57f222c2518894a57b18ac2cd8686a577136490b46f98f2e1be295cc32f233d46ce0fe91b2a42f152432992ac8f1b1a1c90b878c8e8b1e5c3a252b78032005c241815a8e3b11f40ad46b58d6a1c7295ac2510c3d4ace0fd84628dfb1f0437e52b183b635b294fd29f00d14abe034929f01694ab62e28516a55712748e752a980820114200840308724a9e24784c28f030edc25384028ebf1d7c3e0876d098513d626b84f48e871e043d4874289eb18dc2a584f4a54b114c216477b8f2e1dea35dc7a10d7601a2932d26500d14a1e0349287034d4a8e3bc87a90f6d1b763d686dc8f371ed43cd8600a543125492646bd8d7a01a2369c7af0da54a7e36286b8a53b08f414692998e2e1c1294ac2ff24151c463d48710a51f18cc3cec7a90f3a18023abc7a10ead1b3e3d686ce8d8b1ebc3624c47892a311a4aac95512a6021a943c6e90d711c362b8870c8d7b1af4089878f0dad499635d87a10e8d1bae3d086eaa47725e44be8086a457)) (q (ReplayFast.packedGroup 6 0x6aaa1fc6e1287641b417e936123ee020416d845d0bd2157aa1ec07b073950ee17e8301060e41ac9b090688dc350ec8348455080e05347b8814f1e2a03b482d806500ce0bf4a1e906d06020c3c8359075056e480c170851109be13c481f903304d6064412b812503561bbc370543d80f60bf41d185e9286e47daa1dc07b05fa0c2c183907520da50e62f483a2a86f10648395435812e038c06354338c36183413f54318d2650be8dc8292a85b48e434653a7892a4e9a93bc04524ed50ae04b80baa853127c24a8c48a84f0ef421854258ac21a4a2b1c2470ac5508e95184e4a843034c0689050a83f037c06a8e94a83b0c346e7526583b64992a0dcdbb1ace14046ec5419895212d22a1c6b90e56150aa0bc5a3282b18b43435413a0aa444c260910ca8234cec34447af86261ebaa07c74b0f8950360c881a68d0b18ac342540b89560ffa390c045007e0db2371c2a303fa1c843718296a8130b9c20854078b461a2aa02c3a907b5500e2e08692a80305fc74c53ff8e16097a9fec38317e14fee9a1845ea7f3079c90353f78c461a229fac62d264916762ce93bea7e71b2436b53efa40e4fba9f8c6410d294fbe3ac844e98834fb4620844518d54fb6220843b18ad4fae0e68282a7d3168434553e7820604b29f2c5f70ad211ba9f1c24304e14f860fc93a0a7bf1a5c34a85610bda1a329eecb9707062e1a8cec1fd23394f6e32093baa7b30c942af53d7834a18cc27353d5855a477a9e9c2af0d294f4615785c10d2d4f3e321879ca79b09340e853cb8ace0a629e4c15505314f1e12b904aa78b069412e53ab8b424eaa9e1c59b0b4628d29e0c3ab08e14efe16484e8a77b2b8c1c18aee87430e8423953bb8d1a48b434a53b98c5e4c929dbc09700654ed62e786a0a76716fc34c53b1887a10329d7d1a924814eb60a5812aa757168c4ff53a9853e2f3a9d3c7750d294e960918fb2a74707ec19853a1817e170c10e539f82e605dc7d9539d8c4618b462b53998d7e1ec29cbc085010211a29c6c0bf0b864b3a300c60108194d4e091865108bf0ea422f5337848e0a52991d1e105294c7e0a68130a53318ec18982de96e30ffc1fe8b4b8c760b7a5a0c3b507fd21ee16983fa85370a6c5b8887b25320edc242833916960e6c5a083830942461a94cc87b16e22d8c24a935316ee4c8c8ab5137a53208fa43dc29b094e2d8c14d887b16ee12ac5a0924f169521ee5b1829b0d4a2dd4311887a96b7196c350487b891e12ac5a0832b266d0a6e98f829b0c0e2d545b8849f271a121419c8b4b07362d041c1918690ef3f5c0bc8ef485374e3498f8b550c5a2dc443b887b093e4e5c5bb86ab0cce0a6c5ad864b08764e0c9be918d03160634261867b226e464c0f6830f24150a6e1de865502020a6c5a5539796e22d543528b75088a46341dd83bd0cb612142c086a0a71b123c98f8b550c5a4e345bb84a91682468c3dc87b10f761d148cd86b3169648862df925f07064884967538da63e1a945aa862d09522d045ba844526ba2d2a9c3c6d30d6d4e1603d8468a63f2d5498f8b62a6b316ac17047a18c5a468c90c87a0a63f12649c392e916952dc65b8931f0d562ddc31c8b55270a4d6298fcb71271a12bc5a586a516b62dd4220862126ba2d0498f863b24ea2dac56081510b362cc41229396a6df07ec1228298a63f2d5424f931e96e34e345b88b772732128424f936f16814e669cc862f15814e6e22984b8a7334e349cc8b5516e21aac5bb84b9094e0edc32a845316964e6c1fd829b0f720b0493a848b0e7a2d0419385a107060d3a9cdd1a30d1a2d042cd931d16d54e669c68b710d5612e43168b77077a19545a585bf053621f45a091a307061ee43d887bb0e8a466c35992cf24be48860be84c690fb0ce4254848a85371a0443e887902a205640ab8b31247e0a9c30f925f04821f0c35891b70d1a159c14d4b718d0221f443c869d0d3e12bc5a58b710942127c5a08b55076e49d4910815902ae0544598923f0c3e09043528b750c464e5e34387b123b2276c8f1c1fb05312dc65ad86a516ea188c322844126ba2d0498f83b724ea4d7c5b5859b0d1a1edc3a5866b0a3e148c5b891e30a2e055c9cac19b04a14c7e5ad8b75088219143118b5507760ea4254915124421a343db87bb0ea21acc98f53938f6613129bac6210b7e4dd29c8c30f03da49969328394a71f1904311843ea71b4d4c25b5315a62a1f0a9c5c59b0c561a329a9c6a516c64d4c5a55337a66e468a9c4c0a101954d4e24a8b750c460cbc9109352a70f18b4982537b87564dea9c2c5bf16954e0e316864b08764e069be84c4a60f151c983443fa35211bc2b28569087e1a329bdc62d093221548d4846f0f864dea9bfc17709894df63b7876d0d62466c8d3537b8ad21a429bcc77b09c94dde28f82e70a294dd62cd9373a6d21a429b8c6b10d0d4d6624f86210c6e2dac2cd9358a6df2d5493a8151065a2cc29b6c4390cd54dae1db83faa6d348b434353598d1a1ec48cd9358a6cf173428a5365832e06ba3a6c74d0f7516b62d6858ea6c709149495361856e0bca9afc4a5076e4c7498382db064a119c0a78402a6bb12848d1838325e74bcc3dd5293a5261a1a300c7550c014d6e2e586590a3a14540f8855ea6b34c8c34b5357876a0fea061c201018608aa9aac12b004e032a9a9d3370d194d460819200a69f) (ReplayFast.packedGroup 6 0x6f410780c48dcf035c01b804b01da1af2370c57b0b1a0dba36dc04f00963f2a366c5cb0d4119d616587310d99143e2ae84ff8102119a278c07b08cd107e07383a2882b0ce498844058c06183c1ff43598ae616041b742c3858611142208a108587286421d8a2485031cc436d4279810a01f41d141c18b2a50b20dfc3050d7506ae33085cd039a145a0d4c055029603ec04381c5025502c6140861104f101861f183ef0c3d002e82680b120d60c04836800b1c3e0bfc834836101ce01841ac878f20dd02c61ac906f016241b4a1b943a8163002c70f806101ce0bf4a1c406185fa41d4187830b20da41a407383610739002e17e800b20ea47dc185806120d1002e005944680c7042430f400b8016018a033c0ed0225018e8fb9075061641a417e8061a6c20d64a1b906e8017002c81981f300c218ec0db4061801640cc0f9835920de06ac17e8d2f1a62018483582ff20d20f8c27880630cea156c32f846680c30d6483782fd00c2143c20f82f880c3002c81981f306b241bc6978d3100c241a41f184f100c7187c0cb81b280c3002c81981f30356010c8f2830720da039474c81af0116002c819835920de018c03382fd1a5e34c4018818f0326065c81f861f042e0f8420a907105ee0d3427f80af289a06fa009c4f10abd002e370906905fe41ac05882070026002c78a840503e240fc0c8835920de06ac031806100be019c17e86e707da41c41a680b50d8e1bac37a81a90586046c0af8fe3011a005407a8f71084204bc13181c109fe0be2373c6e120d2002c78a820700c61b9c37090690162081c009800b1e2a10140f8903f032206ac030805f00ce1b1c36186eb03520b0c08f80eb01fa1ab40468fe28dcf02b405a808d069a3f8c0b090708dc302c4103801300163c5420281f1207e06441ac906f03560fc4370802f023d1b86031806705fa517a202c04106b241bc0d582fd23ca021c835805505fe40fc834819107e21012005c20700ca018c370800b001e02b436386d5288a0442370c207288a1436032806300ce069c37786d90d96044400480ac880b018c03382fd00a2009474c82e10116137ca27423b80ca018c005800f0a1906b6210812c8163081c1ac906f00ca018c03382fd20ea47dc1859069056e02c41e383f11e2a06b436380ad016a0024005834102260b7c36b84df0dda06a20d6c35920de0c2c83483f11e2a0f1c0329458816347dc83a830b20d20adc0cf835920de06ac17e81ac8027081c0cf835920de06ac17e801320ea47dc187830b20da41a415b80b1035b0b8416e85ab09ee18dc23440b181ca3a64045835920de0bf41f886e71e2a03b47b8842126c1004e0098f1528b641a4183906d01ca3a64045807d040e018c0d682c501621b1c36586c30dd61c24a2e800f288a10120d6c0131e2a516c834830720da039474c820700ce08eca2281ac8477022c031944a8027516c834830720da039474c808b040e018ca25807d28b641a4183906d01ca3a64009800f01d60bfc835820706b241bc0d5806705fa06a426f82c5023e08ec27f851128a240fa11dc07d0ab6114c17c401381160bfc835820706b241bc031806705fa02b436386cb0d861bac384945d0352063c0098191207e14440e8820f04761b842e982f908a61572370c1ab05fa047c908802f1ee20bdc20386e0a8bb0bfc835806300c2017c03382fd09be0b0c356818f032240fc28881d10ab2083c2e9823aa8b7081c031806705fa516c004800b01163a64072906d060241ac15b945d28bf0b8416e84df068206a437586c7016951761ac906f00ca018c1e383f107d23c54838811306961b5c36480b4a8b7081c1ac906f00ca018ca2383c707e23c5405686c728b31b54a228116a8af09d430f54558dde1b2aa27c1a928971baca24c6c70159511e1ac906f03560bf433d84688dcf0d64837806500c60f1c1f88f150a1b02b49f9811286b30c34836944701ca3a64373830d20da511c0738e1f01ca3a64826807d061241a4181906b056e0c4483a82fd1a5e34c41a0835906be0bd427f850d0a22163c81f944928a2063c0c8903309e206caa24c207206613c40ca81b2a88f512c7b8830920d20c0c83582b700ae0c34836831120ea06ac17e8d2f1a6249dc0f881f3207e40cc82d904d032209aca23834106c20d641af8e1f040e512474c82f50a1a510ea21858ea893018c03382170116513c0de5447856e5122373c31120ea0c24834830320d60adc17e82df09e240cc26f830d20da019c17a944709fe1444073903f1c3e41340c882170dcd514e07781128dcf081c0df86e7035151460318067042e022c0df944f8162513636286f2a8970c0c83582fd061241a415b9073287f10a417941ab85fa06ac837830d20da01ec188943ea8930b7ca23c2f50a8a0e7aa22c25720b5510e05080c68dcf1b0437354418dde1b62370c06500c2017c36e86ad024a064413181d3207d06ae370807b05fa50ec83681ab20d20c2ca1fd43920e906ae370943b20da01ec17e839d035600c40a68f71029e3c54076905b0102019416a943f0d8e1b540888257036640caa1fc6e1287641b41b08e1f03560d04015807b00c602bc04580c71d3106ae17e86e126c247dca1d906d029a3dc40a78f1501da416c032806300ce50f41a083611c3e50fc17084df09e240cc12b81110dae1b2437680af0016))) (q (q (ReplayFast.packedGroup 6 0x10241678759089d569e16e955d05c10fe631d84fa87cf0f9c1fc861eab4b197c28d55a3809604f435d55a18c6e13daacfc20104464b8aacec0550066072c095559b81ca4c5aaccc1ed02921aea286c03d0e521aec00382ca847708ec286559784ae045aacad35b0aa9564e32a8436ab23039406240a7814e02942c7554787d2551aac7c63b0e555636072839cab1716a42c75299880a0ffc1fe9299086556262d0832b09360d3aac3c329069d5616222849f0cde17dc1eb4583a46e1772278c31505e908b603f84f0844b08b42c18224ab0716dc10e558189a216c43c4557f8a8e06aaabec48909160ef425c5359a6b20dba1b5c36b06de16aca4a557b8f721dec274557989b6135c1705573aae6061a8e2d26f238a1322abbc10727ce122aabac3bd095e1212ab9c6e50f91451605f82af1dad3b968a28ee4aae31654a25556f8c464dcaab6cef523060dd48bb556b8b8a1452ab4c76d23364b9a033c13700cd559e214812caacb1b14aa0472b8b4e13da085c72b0a81018e0858062aac70d2cab0c08b2ac1470e2d591c2aac3033c057555f823611a2aaec5ab09ed556e0c881bcaab30c5c04355578ba60e6aaa8c02f2aa119ce33c86732621555612b828eaaa70394063555188420bcaaa7c51106320bd2aa6c36917c5552e18f82e0aa930c641795547856e0c4c16e5545863a1182aa1c0db069202baaa0c08d015d54fe18082eaaa7b129ca9dc3b7091554e607d812caa6f0edc24341bf809e06faa9ac19704a154ce00b801f010d54c637a8116aa5f0d3405742b985720b7aa29c04f05624d3a04ec13f28a5026e04d809d0b1d54b620e95268dbf03b436f812504c60942a95c1ef29251af601c86bcaa5300e40a1830d0d79549e0a693e6a8570ed421b436586ca50aaa2ac32107492f8e24a849f09422f8aa06c0b328aa5032a92c0ef04ae0442a91c081010614442ae55218632144496b4013863e004aa8fc14d083a04b2a8ec6b92a371c6c1454107884a041c09655198206487a99fc1e504d20a2a07bc3b508a618e420040f581ea03dc99f8474aa2f0e8c1ce95158b520dc29b0c31326c1544e65684c1195d54466d184c11b3d543e04f923eaa1b346c2608d18a867014c02a94328ebf0eac3af550b89823632a84c0d11991541e2eb8d36aa0b3354a81c1431a7554061a480db016953fe2908c08a9e7135c26c8b11162a14a458954f1a9e236dc1838dcea56353cc9588d5aa9fb051c09f8ce2a9d7038ca7554fba40e19a438c828ea9f3035ca7bc08d015953d60a783ed08d1537ea6f8b1aa9e7079c0f08d46a9e30c3c1858daca50f064494354ef8d6e1b4c08b4c3d987a310aa76cdcf09823762a75c097018935766ae8d8103ba35b26aec1eb03c23572a5fc317297d53a669f94e79b9613046ea54e599c6130467054e39b8e175c6bd54e199b60f4c6cc4be597d62f9c2918be4a9bf148458f54dd9b1e19a46e954db9b16361c1a48ca4a9b33444686825719a5535e2718d32a9ab0c143cf54d3809e012c67c54d181ba48ca61fd4a124fd30f626b84d9187e148c61e54cf9a5a12f46c754cd8c1a186426c84db05ea10caa5cd4cb1a7a52e469d54cba996130425f8dd2a997371c25e8dc4a993135c26e94c783e606caa62cd3307a634eaa61c3ad08e1530626b84db07d20b82395c72b0d7152fe26c84db08320bdaa5ec35d29770c6c16f54b9897634daa50c041294152de29094b59ab633ac12b8d96a96713c41d154b180d21cc416854af9a96138c6c354ad83a6089aa55d331047152a6073839ca94f18cc271825ca94b34b4692825719a9528e6df8dd50812340aa50c0fd013248faa4fc4d709b2020c0408558a7971ee43d8875d23b24f2c2ec549d82b2055c019549b8b66190434941098212056a3adc28d0eb6113a8f7c6b90e3647baa4cc5730af608aaa4bc14d084204baa4ac2b705c11d66397875888574c440954427884e10ac30f5457a62204ca900d20128ae04aa908c14b2421524e0c981aea92318bc3158a4aa91f13f40f991cca91b0e3c1c48a72a6f318949bc548b8c9a1a4aa44c3390909521e200836707fd4a5e24a8445252d521632583ad290552061d69480a907125421f479789a21e5aa40c49528ff1a3490c92da8ebf1d7c96d547d8c8a1254220947b8d1a4cec33552f787120cbc2da8595092a1a343dc87b10f761d1493086b306f64bdc2395479895e1a829a5c5b509a214a49a547358e6a1ec2a3bc7b90eba1762a3ac3bd085951ce299866aa8e348b492f546f8f8a51b63a5866aa38718ec8e1470381b208e405686c50e054d1e33593470a050f2e385874b0f3a097c1e5866e8f271d2c3c9546b8cbe1452a34c1f3036d1afe12186bea8cf0c7c16f54658a8e19f2a31c7670f761a2aa30c1fb0525517e16d84f4a8bb147c984545b8326073aa2cc339067a0b7aa28c1512355513e1da8466a6f314cc27247aba6f21eaa3cac5b30f2a1a42a26c5ab06d20dc48e680e70aa61544043544b8c5e1a1aa23c38f0942130aa22c2db080550ee1de887ca86f127c24a8a12a85b095c0d35311820e041430f51f783fe0724835c5cd044d1b0636086ae835b05340d6503f8ae616041b6437386e615e41b54d3182221e3e14586f58e361b62140c2ff0562044c14082ca8ddf035c01b813f022e1b5c36492070ddb000405746c18d82) (ReplayFast.packedGroup 6 0x11dc8dc8850ad9b10c432f9202ad93191cb6456cba70e0452b64c62308c550c62df8aee88c7091c15094310d0e118cb6156c78cbe173428b45198b8a1462b48c3c124865a4401953e184624f82b62c0b706760dba097c14b025d4f8e14293e2ad8750c4adb44638f6215ac8ec8462a8d71734a3556c18b8a197c2a28514ad7f0ce4254957c820b04140995399a7320a4ab5ed3a327334a4434653798b2a189c34693990f721edc3bd874b26f1591e099925b2c8d5aee385825cad7316a439056b7abc21472b3fd67f0f615ace2b996b2ad6b165434656b386b20dc418d83a2a733133c9cc938aa7ff4ffc3db51d583f647529bbc3290bb24ddc1bb56b186460e72b57c5b326294de6313853326f15ab60fd941725220a4ab55c1fb2be30ca4af856a98a52140ab53c64124dd48f62d9923cad4b0a8c8d956a3848a0982b42c2a728c1139e2e286612d09094e291933904a6139ab50c58d04555a7e05e822ead3b51e42c09574ad37170c1948788ad33172434085a92c2d59aeb3593f4ac4f0cbcb13569789525222b4ac1c704f55a4e30e9609067a1232a12d4250d195a46af082d585aa0afa224c62708920a2433755c5ab865714242568f82b20cfc246568d838e089ab45c5bf0d215836268960cad13148c9eb450b8b72142a944c1fb0b464a228eed2450d624774aed51ef83d247bab43c3392ae95a16322843d07521d443a5840b26ee1e9ab41c3bd095e51e42c09668ad030a8c05f8ed6acff498495c5631a43258c2b3ed1d9279159ee2d1967985464aba39ac735238159de9e1868caceb07ec151823127414676151919cace7128c9855671895e57eab04c24d2c1159be32d861eacdb07ec198566ba52248aab34c48502ce1232b33c3bd095e1232b32c5cf28f3196ca3c5663a09a3e640bc8ebe878749fc1e1848aacc3198495655b1ab6246cab2fc64126f5597618e8468acb70ce42549574acb30f2c3db56578a8a17aab2ac0bf1de9585e19c84a910fa49fc1e1c3c3078a585c2c7472180f2011401f80732a2e1c82b29ced91f6a05e48385651897e442ab27c6e104555816ad583252c091afe32386beac9b172c28a42e5863a0b92b25c045008613f2b24c06b0065591e1e2887ca7630ea49d8564586720dbab21c66b079e1392b20c54503554f3e26893ceac7f148c605563d8d121c3e38787bcac77161430f56398c5a0ea4aff456d8ada17f414956378a422f12b1ac12103720a0a0cec24d033a071c0ca8581044d58ce01f804102e158c624c93c0abb71264aed562f8c6e574aa70c30f0d75368ea708da2ac5b28e42908a3cac57194c28a56298c12184433e56278b861d829bcc66b07924de2b12c05500ae14722b1c6470ac5588e04281d0ac4358843db8688ac43191c12183caac3f4c5c115561d8b5647321eec039007a0f723a3c7470e520b32b0dc5290c8619b2b0cc5ab09f157fe26895fea56b00bc01892b4ac2f08040ff8032ac2b0e14ac356138b3e1392b08c4d10b761d82b07c3bd0c3d58362dd8788ac1700c416a95d2ac13093c01947a78c4e1e9aaf2c6272bc958062da96009e970d247a54e55a3020d2472a47a78c8a1e9a71cce3b068e38e2b03c0832c0b02042af56038b2614cc2ec5601870a1762affc64f0f3957be2e586590a2d0f2e31383ca892f125caf7436b86e60c4c1b555fd8d9a1552afdc5cf23290d0e1a185dca76319149d855f9805e056aafbc06302b557d605c83729c7b44bc1a48e3ca3d716a48f555f38cbe4ab2af8c5a50ec1499e2da92669e7f0f5479f55ef87560cac23a55ed863a0b82af5c5b70bb557a62a395e78ca6145aaf2c645087a19baaf1c14f023d578602b82f10065577e0a6812ca7d719849f555dd8a52321aaedc3ab08e957668fe921f086d575e0e38224abab523c2ae91cca4ab49540e855d389fa523c0d75247a47a0eb492355d1853e2d5aae7c1cd04f557360e6866104f5572e28f85da833b07fc0e3819cab9306ac8cc83190f7e47cc24555c78b3618ac2734489ab8652742438489078a571619f8032ab870f0c19e848486631a1c9488330a5031734940485182aa1a5c34a856b0ad217dc42855c1a33255240d555bf8d0e48b49ea55bda38248b49e8532f8656126c99755bb83f208c48e092d32b731bec3de55b7a6d21a4a957d2af289551861229460ab6b0a14323866c8dbf04dc36f475b82921d6a07ac3b101e9513631b944ca62b165498a5299876a4a62a8dc1e52a35514e17f9452a81b076ca064d31828234c29a5c64f2695475632691d48eb30c0c3ac55998622566299fc139267d55be320956e8dcf04e4373450f864a143a0d4c04103514d7e31d935eab53196cad455978282565aa92c1412a4954e609f8112a85b0794a1648558932215299cc64326710d960718364a983052ca9c401383e6004a9bcc59326f11e5e2dd8796a87f0c54a1f542181aa5082a0fc0e1283d4eae2ca93aaa60f18dc98353c38b2a4f0a98ec63b26391df6324877ca8b707bca2d549586265252a45c31d29811b3632c86cca41f0c5496b41938326483a901c3132405475615091d508c54c5698a948aab6706e413d55b18f061ef434455af867212a424454318ac2159ca1855ad817e170c15786930f8e1c043a2821f0ade0dfaad5c32508d156a62e586cd0852147293cd199039a49e23acc13d0562)) (q (ReplayFast.packedGroup 6 0xcbcb8c48ad854e0ab4599434f8b6a16dc545410b869e2e8424f810b23ce1eec35984c7069e2e845d68bcb021622a45e486a92e2d22a624f862d088a19049c0410b975a2f2c1a78ba1093e22bc5c2862d115a22a40c5818d02160e0456985d30b521aa45e4864126f62edc19c84a906d227b416093250f6e1ec43a4874b2336561491a968b27212b4eb8b810b831a062c5d68bcb069e2e8424f862d115a22a45df866723ce1aa43dc87b10f762f1c3ae919b0d66165493793d5098617e4221810b13da16cc2ec853724165aec5694bbf975a2f2c1a78ba1093e2f2435584450c825c542614bad869e2e8424f86a70d4a2f1c5e48595088a50543dd86b309861a9cb8b4b958b2a4dca457c34f17424f5c3d89261115e5c245db4a6b862e0bda457c34f17424f5c3dd86b3115e2eb49558b94915f0d3c5d093d70f761acc3d8919b0f721d142518b95271a4884535966517951e5632a867c869f2e541a7863917921e545e586410c764dd45df48ab8b7e4dca3cac795176e0d3c4558b85082a18e45e4863b177e166c31084af175a110432288af26e21e92457d4730d4e2f1a455c6391792180c8d287b90e8a4f1c5e588ab276a29ac9c68b94915718e45e486210f2a2edc25791a8869f27b44558bc7115e2e141c785990f2a2edc56984a1094e47048d8815f0f761acc3dc873d076e122c19384c32daa0d3a8d8c7bb0d660edc1ff8439098522be4558bc70b321e545db84a7076e49d40af8ad3080618bc8e092a3236122ae3538bcb115629ac4f695bd15a522ae3ca8bb7115622bcb8d8b8509424902b8dc5c9094e0edc93a83390b52055c0ac923f23d607fca4e82d306e2057420152418d522f243538bcb0c824904b8d53c78c824694920c7b123365a2c5ca51a9975a5bfc5ca479593da22a4456973117925c845e586410c465c8c5c2879524624f448d287b70e96124c9be8695235249040bb84c707220e34262844d2e661ee437c86910ad616849e35733a64e07a40f5866ca78f4154104816d1e224f1c5695731ae422f2cb918b852e5e1e543548bc6ae5f168424985f70bda4bfc9775721ae421a945e45721ae462e14b9692ef0be21a9cb90572d8ece1eec8d2572b8c5e4bda9d3c7b3098d4c4e05395f68eeb4fcc03345618eea49049d386970ece17b42b09312ae53009c096572388d612ac24a97232126455c0bd817d02ee3f6477b9029a0525c9e0819725813e056ab91c4952e361ec4930919b2e4617c42f6862308de2f242b486a50d222f2ab91c46b2e3e5c865e392f717295c7e35384b6ae375c6c99289ec85b30b641fe571d82f20df2b8dc62f15a546c616082db23622efab8cc5bf248d4aae1c192aa821716cc2ca85dd0bb207ac06e810aae2f2f1c1c48b94ae2b4df431186a917915c4e1c4859509861ecc34657118c821a42b87c51f26f15c3631d84f6ae1712549c55709a5722e52b83c43909914a1e0ed9286a67304c4095865526211eae99c85230f555b2e0a180ef2d955c161d583d6ad730ce4b5c5701882a135c9af841326395bfe220935cad774ee40d296bb0f6d5b761d692daada3571c951938aad130b040878402ace703b435e565786561d8223bc2a708ed59362cf9688a77f18c49df5621ace25702b05c5ab2c1547ae34091eaa823169cb2b459d8c621672285c6490a154f5e3169672a3af18c48eb53798b3e4f5a360c04d0d814cee03e855ea3fb1d149c646fd86420e72356c6592c99158e24f80938d5a158c1d496ff0126189c3538b03088a165434687bb0d66130c1c48aea8d5b158c2fd8627050a588226ac6b32da1134e294852316250f6e922928c81275c0499d8093091e5a72049d7010d4e024a143d1fd2715024eb80933b095e1b34313844528225c0499d8647048e1bf42ca9379282a1edc3a592350cde14fc29e8529050e12bc32d93b5077a5a3cb4b829f0b2a50543d891d90f6e1c443a482472d5a5b744d781fd0b6e1dac0a8966701960e6c19387890bf6134c26a83db07ae0f7407781110da21b5c356872f240e024c1668391198d1bf614f933b2e0212bc1de96970c4e1114a08865b276a2c6452685bd149a2bbc58c8ae303fa1bf2b81c5bb2d555c0624f96ff888a189cb6482472822273414f96acad7b168cb5e56fd8a8a13e28fec52323f94e1603f9384ab0f0e0cac356fb985e4d7460256f98eba5bcab7bc5930f2714cca3987932de55bd63b784c2ade716d41c485d8ade316c42ec533bade61a9c99d46fd83760e0c37e533b893e5bc4313844528224cec2ca868d0f761acc261838915d94cee313844528225bc458551fda67648d237ec0bf0986087c37e876c885719fc32d861f086e47f40a6842aa823191c14294110cdd5bceb7896c92de6505c51856f38f6247649d18a30ade312641d585638c4e0a7c2b152678b2e499ab01c5b50712580ab77d2a30d1930ee2208c3aaddb0adc16f56eb87121772b74c5b30bb15b9e2df95f0acaf1714b2b56e5892a12844fc56e3a6fa130aa12c7a50f461ac48cd9424a6db18ec98482db0a3e4db41fd56e1894e54dab6fc49527755b76026804b04e55b6e195849325155b662c08370ab6b18a4ada446d8bf611b4b6bc1fb0b321d82b6ac2c108720feaa39c62528e52f661c4838f17b15b4e1c78adaada30e3c26156cf863a100a8dcc2c10805214622084c288ef) (q (ReplayFast.packedGroup 6 0xef4a444333866601b402b805500a2014c03887dd114222dc461889d077a10dc32f86550cc6042c45d846910be188c20a888d24460aac1128808913b1f7445088b711860ccc0368071087222742308415111a12844489569235922de199806b00ae01c463f9007021622dc44883a30712400444e82e922e5400632d83bd17991f7644887dd111a1254199805700a610e4197900109860e2445b9007118616fc923924d249222742cd88a72d82042c94186490f8a4dec3a58897259a4c249a288baa00f01b403886a308ce11a432d83b517994006197805700a61dbc3b6924523364b6c94691c7074e2274461865b086d1f7621c88910f5b0e0c3b8c4950a365bd2199c3331121152e941810a8a37491435892ef0be25d52199c51b08721eb419985f10bda18b444b84530fba22742a584c30ee21db43a8919b08164b9c17490008a9712842a5888c8fbb0e241c188b728be2232199c7ad0a3610e49ae888d0666152e2d5806b00e2123c24a849f1142225c19c945f05b60e8c1b4433388724d7444687ad0a36137c036805700aa01c43ee87b10f76466c35984c50986037c1c488b70a96517c28c8461112e042c1999283114212bc46147dda64a1f72800c8c318fe042a3d6c8bb0c4601b403884691176146c21c935d111a4c2428f87ad1186323e320946f1b411eb6037807118fe1a9c2ae451b914e10e4315851b1176323c3db87b10e96466c6d088c318fe042c32187ac9b4316fcb884c8fa57a229a28dc8a70a36015495d810b0d46166c46192830f861ac4a0a939b112d146e453805700aa22dc35288c3191e042c329867b0a35323e2cd92830a425be43e34c7f8b961964b124c6b82f241fc1ba908698af0dd473f45498a9258aa61ad2f1177248f45de4c0d862e5544a4b4bcd80a6015c21b4b75921624240194b1f84860a141e546118c225762556c663049a187a51fc6570ef1263e07d93ac8e43015caac46018b1a15ec390448b979a1aac4c781512eb631fc61a8a3f155a173ca3c8c6b0c022dd458f95c9191e193c1748c57076e49d42458c0d0736465c1c184a122e1315e62b975d2686479a58fd75b18fe129c25493ed273a4d746064601931e30d40a8975b18fe0a7c3009275094e30341cd83830942452a300c29f18d6315c1dd93ed273a0ea46d08600947f28fcb3d8b1e9913599c4c8c58128f1263e4c78aad054648ac51f498faeb631fc1078c89204a12bc6358c35131e401c1cd927518ae46c48f3498f98d65d6c63f8991131e0e1c1c58383181a49d41dd93ed20220a7c8008fe92012062c9755007a01e0a7c7ff8fe7200e03740c581e925394096bad8c7f186a409419c93a4a04b5d6c63f9667091a31ac1db83bb27da40929d2cc0d07360e0c8104c89947e5d6c63f975f095e32241dd8c6b27da573c6358b7524b60a7c9d255cf83f65d6c63f975f095e322462b869d2b9e479a644cc8916ea5d7c34e975b18fe12bc51f81fb2e9e573e6358c350f721ec42b891d90532090413d95cf0372489c647522ba4561e0c3de974e99135d6c63f975f095e31ac23e8263053e048c92d8fb5094230349af8a3f2e623222bafcc352eb631fcafd8b75053e5d7c20a8c0d07360e0c8a6575fabf62dd4bad8c7f2ebe5994635575f880e048c9f6925b07763f5abaecc5727da4872b4fc1b92d3d5d6e51f8b1f092a4ee43d891d924c22f340fd8470aeb307ec15285c10f195d5e2d195b6aeab126c98557538c964dcaba8c1751db55d3e8e08b1eae9b09143179398ae9717cc34352278c9e489ab1dc6812c761232ba4c2452d5959b693f8681090e122c19e833f0972582432e861ea703168cb3646b5816e0dc21abc6b5053107f60fe938086a30d5c2b283508ab7136426b855aae8f4f5c951859ca85f1dec9bc478d8f1a5d1c2f9942eae8f1a4c2f6878cae8b165434357438be60a6215dc51d0a2e0aecaa457418c76135c32e867f0af608041dc861f2ba60b5cb04573f840e3e0a913c5bb244d5cf63249372ae770cbc239573985ae574ab9bc09900651a162cd8684ac1f1a04b075735888a10ec6374bc7836214745e38516a5234a4414c53c99d3a06147bc40158daa005402d81108dd7078c11c87050dd61aec00281a688e305549e485ff08e15cc6915929125794d1e32282e90b764d1ab91c7b125791f0632287c0aa3b062c0c6951c850f190c24f8286ae4306541015715ae2a0da2b8dc59b25555c560b7836ca3af5c548eb5719a57230dab8bc49927154d1e2919346ac87590c1455715a5464f5ab84c20d01b20822b21c53b03ca571ab1ac59b0c82148c94187c70f8a1f0c3bd874b0d62590c9c556318b8a57cc28a958583725612ad9c5bf0b822982ad6d15702fa3bdaac2c2e72b5946f615391bcab0748b434b54058b3650529e3c43b28094e061518296882358d420843d7875210ec1eb53758b661a5a9b8c1f90462560a955c3ab093251fa920c4af276947761c4941523631ecc8e74601848e048c3288600892f055424b51a98a425bc2231c64d08c52f2e3dc85710c86182430195b30a092f262e491ea978f0c640f9855e977f1654a0a4497892e48649eb4bb78c12180cae74747893247721cad63128290cce1d587b70f621d2493083d725b6467c183839506661d1a5d6d22d23cd2e862e485ea970b10741dd4ad38c861654294947a93db) (ReplayFast.packedGroup 6 0x155c0558c65086610b409484b708fa4b3c05e92dc824f125c28f8575013215f42f584d703de32344bc94330a4e19a42208c65299a04a409394cf2476039c0728d9325ba11f425b45278132147c2ba857d09ae17ac4bc94331af214c491d83990516149a298c4d709b2321c298852f12f625dc04c85d30c1a186c09a8d3b01ba4c9c107925304f5149e1c08526892f15f42ba851f013217ac1c084d703de32340428081092e11a4629849f088a35e4293cd3b09ae026431184d9190e14c4297897b12ee174c0c594d125e64c9224bc4d70132147c2ba857d00fa02142f58381191a188ca198497087214ec293848f254e1dbc35893251471149e30c860508060e742c2857506e230fc293453b89ae25e4a4592e50a4f135c63b84b7092a376a24bc4d70132147c2ba857d010a17ac4bc943309b6125c16f835d273a537224bc6190c0a0fec25584d70c4630148d187b90b421364643860d0c36133451c827b038a2a942de81f90ec20cac2538c7686a30fc495d41ef8a3e02642be85750bd60e040f78439092e123c1a844cb9312148c4ce44978afa15d428f80990bd60c8430c8605092e01140208075080611a224bc4390a3e15d404c857d0bd60e04a1982630a76148c29385251336267c24b938b1b1e35ec3dd86b32736132a29dc3810a760d46979938a83df026428f85750afa17aca19826309ae136c0f7804506360b7c1ae836106a2148ca6e853b89b24b94634435189b2324c4cd899f0a4e14941a88497892a4b9464143519b1e32c46e98d7b0292036490541ef8132147c2ba857d0bd650cc26c84db06a20d041cb82f50a76267461c849727161ec4930859d03de4ae464184a925c9167630c86052651125e30c84d90c0a125a29dc3810c3213643028523130e14ec24bc48f093e125a29dc53b27161eec35984c3098e19a422684451ade361c6c480dd28a50d4604c851f0aea15f42f5838109b2302c4c984d903de501424f87b90ef61cf4164859d06a2361c6b98daf040e19a45214c0bac7e30424c9c6050c32264a24bc3fb03dd0a2e24792e518f907be62a852318b502dea6b8d24813307bc13184dd09b650cc60580b724364a546cb8ceb02824eb4a5a8d5b03ca0a2c698871501d603bc36286d3247e348c08b949d0132027c5878ad9196e334424b9560a75b135c26e81b4a52b07bc26b84dd259a06d494a52cd89ae13649d6529583de302c13184d70c5e5d14a5292cd0f62476494a8bc527ff0914a3081fb02ee0a629fdc48f273b12549728c76a52b4a5433384d90a4214d429b81a5130e262c6a58d492737051406e920aa437135c26c804310ae25e4a5b8988a3af095c69840b789b2135c2aa8c0b0c32136c302867b016e1004a059466816f02dc985860d0afa161c30d827b03e2494c063822a816f136c26b954b0a3e07bc2ca80b70c5e5d143dc877b0eba475c9bc96f3185d475eb798a0e816f16542c284d70aea136458b8b1d15fa475c2d8941515ce1ee405b836d23b71d7490d4c0ba7f6476c60586ab09ae2c5c31780412866046c91f8605241a0fb41f8845325ca1ad46328c77260230128edc4d72866183430d84d923b5302ea19860d0c36135c26c93fb1816476e2aa939d0cf6530413d930b09b2135c2aa8041023a186430281f10ab2479493b91db07f6129c25b4c0ba7f6302c35580412866046c91f8605241a0fb41f892e51bbe1ad463ec49509422ff235ac5850aea1ad2634c49518f9302e020943327f6046c91f862b03de16142ba84d9252a4e6c29083ed07e2114c9728c6918fa4c0435a8c0aa7f7183430d921104f94b9626e84db25c94fb612b8d56a75b2c5c2908b1ca74b5bbc272539d8c1a186c13e539b83de181428f920d25294e3e6dc8dab069232aa9a4c2c113254d160718086a687091412e532183e2494a985c4d709b201fc03e8558a52b136494a52e5a93a49fa966c4d709b258b295dc31d2af14a760af811b02d24b7294ad2950a661484649529589ae1364aee8c8ca457538c6ef52239a86541c6944c919ab2138c6d8499387f605b42004507801254e20f7c4d909ae07bc2aa86671326265c131860d0c3609ec0f8867b0ab20bf419185071a7634a46968d3702921d4e0f492e48a0f5444a65817702ce54320f7c75303de135c6458999132a1364648860d0c3609f409092230916148c2838d42a447115c22d8c6d18b24af432793fa8ea7135c6458999132a1364648860d0c36181433e848b0a46350c13e85079b5205f40bb8cd11a46103e081950e83df26644ca84d9192218342be861b09ba136c21c81ef0a0e06e4929827d0242053404380c3006604a461b8c6d0c9e489c1748753081d141e306861b04f507be0ec843909ae322c4c9899709b23244131860d0c36136c13e827b037207140f78aaf0b7a488c245859b0c564af43dc877b0ae2141c292922b245252bcabc948b05be114c6c79527092a49d4640522b89ae322c69284e31a6655e41f894a5164148a60a293208a0f365c6a18d8109ca141c0a280dd2529488e32186250a464d2428251cba70a46c619083a2a32f2c8c5219379191945ee1908468a0ff1654926450ba50648a428550258062072c17a50098a3e5572569c4450cdd22ee9ff868c916f58248e548a1875a4e3a44ec5a10c4614a4a3b930a90bf461c77b837522f520263118ad28fbb))))) (q (q (q (ReplayFast.packedGroup 6 0x3c66e86e901f6052c44286190c0a0fec08f4b5f8c1a18644cdc05300ae10ca442c8851b6610743744885801e3374a6086e999ee1ba4699488180a24eda383c14f0def0c8423346e9801e33740b981791a2a03f466146d181f648fa0dec13b04d606f414686f70e310bf62f4855481fb014407e400f801e32ec6c3400f8e0e361c0a0800f19ee03b4676811116be03b40258dad1b0e050401c84d909b61b4436b86dd240e0bf4a7883011b560bdc203812504c609ac9668d62801f1c1c6d68d87028200e4029888116ee1b5c442800f1986012435b86c5275a353c12b95250222345407581a7195255844cd8b72834f137426d803f2e6d003e26b84dd19822ddc36b8d730e0e36b4442888100a6361c0a0803904ae54940888d150006003c20786b7007e1ba46548207034d2dde3838b5f0e0e36b44408d87028200e4306857d0aea1814903804f1b562ddc18b83191b5e36dc33e86691ae617ac2eb848a96ef00e43838dad1102361c0a09207009e32f46d5488185fa0c3418088811b5d1c1e5bb8d1501de361c65d81410072136c67681110dae1c1c6998d7301ba34c4131817302ea36cc67b8cc3287e4bf407280c71b56083c013804f047a04ac90f92070ba6527c8cb4ced9b0e135c26e8cec96ef2ddc6994ced84ae33060da8d4e997707a46b94b779b3205f4acd8cc296e7059c6d84b5f9b5a221606f8d329103125c6d5477f81da4b820dec1df04d606f2292c0d101ba3302272c04119d90b1e29185210915075e9fd817302ea32ea04cc0990a4a075c154829f14e2507426c810b15b2135c3bf89f309ca06941429295058d1dfe14f8bc48bb7081c38145098bb648dcba244e593e6135c5e284dd036a4a9c56c42c79a96356c13392cd1a8d075e272809909b22dcc440888509ae2dbc26e862b058e2ddc3548b790a46190c6cb8d811a9a06e40eb820f257a350c3dc87b7028a03742b8874b2e661424181866a858f026427284d916e6220444284d716de183430285211b2e36040f48d4d0e661dfc68986430c9e2de45af8d430cfa114c06e87a906a22d5c1638db69a9b13946c08525013215f42c382271ada085452e477f813213645b985b109ae2dbc29081b90a0a25dc3bf44e58132135c5b7862b0b3615f42928587259a089c52e84d916e616f428f92bd0f721edc3bd85710eba1d2cae384e51a9a1aa42f48b790c8619ac28282151aee13046944d4d813213645b985bd259a147c44088850a4a135c5bb85550bb6176433381e3042a0c1c6af92291a4d344e04c94b51589149604c84d90a4a2dcc26b8b6f1a261aa45bb85211b52026426c852516e6344c3548b770b62135c5b785210cf6166c95e8d2f2a22476c3dc4d138132135c2928b6f0c5613645b98b790a46190c68985550bd24af46978d9f0f6e1304a364d13813213642928b7309ae2dbc2918da8933f045c0278305270d1496689899f1ac20264a198d831ae24e6c6a690a5007634bc0a280dd09ae136458e8b1710b21492a19c099283b15f42c384d90e66089a9fdccef02fe32fa94acbd10a424a5207ec04109ba136c04f80fd00654e762ca859b19154e6e2be8587044e4b346d44d139ac2135c26e81b5273635c42ce8d4d214a05a40af8ca71a26081c0468702a73736a42c3857d133e02649668226a647055424a9322a693091c994c1fb2731267e9d68d6109ae29446a6899f15494b3626c84dd03e2074a292d2cd0a4a4c9a953c1a51a95358626c84dd0132083c0eb92a703763582953d2a709b2042a953c4d909ba026410781d71ac2135c26c81bb190e166c9578b1ca52b1aa45e74d499a9236e2687cd0f1a69486e90d8311061e371290dd41d1bb1465e18283031bb1364e26b84db297935266e785011ac9343e69385011a8534362cd862b2af64e2a676d29d242132f626c84db05e9324e6d584e31aa131a693f8be2987f531466a4c0b816e350a4cfc1a51369266e654834b1b5925de35892bc8e5b521c16f44cd993a34a41038d248767137426d80732c910ad66768cbd02f2342a143cd0d1a1e081c64d41efa6f21c9c3db91c081f30c942ad40ab80fe01f42ad409981560a1c4bb862f28660264306861b099a135c26c827b03721aa48e087b90f6e1ec43bd85710e9649848ec9379232e321c5e287c10c8609140fd81ef246a14243ce85050cd60a6415a80f90ad216ec22582eb25161cb41d94977850e02ac4bb49939af635641038cb0930f35bc6a58207194925ee0f281e91a9125de30d860d04f606e426b8b170c56136458e85a30132098c35492bd12ee2c8a143c287139925de3dc87b70c861dec2b8874b0cd619b427285090a0a1f0422581492c860ac42dd87130e3e0baa200c2c108010a1e31780ab0132135c51c859b09b228f430c86050d524af452187b90f6e0a1c321877b0e96286c33584e508724d222cecd4d1b06095c66d453b8c1a18142f4867c8a6307a406e823e8157026435480aa86c30d8416f45279b7a12fc6dc449789b2136c21082f68517127c2508bec83df135c4bc93fa824f1684250868a8157147c04c860d0afa186c26b857503de323431185eb092e02ac21c8321024e48ec0a6827c824f0e64b7d40ab8a3e15d404c857d0bd6135c0f78c8d0c46136464389792866183430c8127062a0e5c6178c05051616ec2d091a329ba1ee439e874523a2) (ReplayFast.packedGroup 6 0x552ca64860507fe046c1a0811d008a137436084e500a604ac0198089015e1b1c36587170e1230b413194c90a6217a413184d709b21554333828d299d14c626b84d91aae081c6c68531051a174c333855489cb003c07e831f09ae136c16f94c90d8206a40088ca306821364a668d110f5e139467f8d57040e02d436587091b1a14c411c85d302f205cc107930b19964cf468d46c192f6078c6a544e589ca081c25e8d5889cb534c3cf8303097a36f20d4c757002103f600786c10c32181418d957907fe047408d872d0256139400881a901fa32fa0d4c00f008a014c18d86190c0a55e41ff83610c1a186c96e80e525fa06a413d44e5801e1b0418d95790c3218141ff872d00a602f4272472d801e1b0418d95790c3218141ff811b023a135c26e8c95036a004426c800f063653343d78d131a22534c1b0872d0eaf32bc25e8cb08e5b003c1b087570022034426b84db06360b7c1a080450afa1374ab086c70d760764958872d00aa00cc0618086992b003c360831b2af2186430283ff023604740af8011001e0d8418d95790c3218141ff84d9299a1ebc6898c95197e004406b803709b2003c18d94cd0f5e534c26b84db05be0d041b0804509ba01440728033010e02240ec8cf6992b325464c80fd19b9328e06e80d7194533de6888cf69a27465c6dd83111b8534460a3813919fd33de35b86c5015e326466ec173193532fe66584bd199932f665e8dbc8f5718943d54ca9810a01bc1764c2d828e22160a28d8c8eaf00ec01b8c9e8e5b076492992b08db3037ca8446cf8c1a186c26c84dd04fa074a360d4cb00210bb6022861909ae15d426d86052af20b7c1ff96c5023648fa08cd71f07450456683830519f102ce68d8d230cd2344204bc4d929e60bb4163853316310046008800f0c32135c26d8605197e02ccaa58119012e364c61683fe812f003c0088cbf0232335469684d709b602cc18f954b0a3e186430280970ab619ec44283ff0d9e123c08a94c91a49045626b825716ee271204bcd2d1a5207a469b80e119aa050401c84db09ae552c1e3831f05be014402285850aea13740f881f31a4e3494a52804d0d8234eca45836f012e00cc07581150dae1b64903951b23ea09ac24b8cee8d83013469480e119aa00e421c830d110a1b3c943411989ae136c059831f05be552c02880450b0a15d426e835107ea34ec3968d3706de0c340718097006603ec08c8cef24ee532409e81d903e234946968d271a5200ec135819101c21b02396c4db09ae02cc1a88d3b063e0b7c1a084d906c217a49018c9d0ab234d46968d290d9e0764027830302921d5a059c72d063655e41b08d93275a186430284cd016632a41ff40b386c24eb42668d4306a202cc696472d8e5a0d4466e8d3a8e5b34dc3968c9d01b633546a1830f275a34940f3803b00a201142be8575244617ac26687f919ee103c677813709ae136c078879f078e34361a082e299ef1fe464e8cd51a1653dc36381710d76522ca81472d99aa1cb40a08d2c8e5b34dc3968ced81c234a265dc6190c36058c086472d8e5a014426d84dd008a025c01980eb19aa350c69b830f275a34940f384d7197633b41714cbb9a864eb469281e71a6e0c3c396805109b613740228097006603ac66a836719764aec676c3c70d7932ee65d8d3c8e5b186426b84db0c0a013c0258d3519de0c4ca4a84970e5933766968d430c1a181421c86690cfa15f42ba92230bd6122a3abc0d90f3d02ce26b84db06360b7c1a09579078e0d8464e8d930c32181469d83ff0622052433480fd1a1649d404680b30d8e1d5c2278407096634fa654c35109ae136c16f83412af20f1c64e804519521b5c36480b501b234a2654ccd500a2019c677840f02e130b61b0831b0d9e327469480d909ae136c16f83412af20f1c1a88cd51a5a050405a86c70daa045ca6494a48d9f135c26e94c709990bb626c94df29e5004600782ed00211b0e2cf92c485db13649018d3506ea34dc69f84d709b60c6c16f834106c23274ab086c70daa55e41e38d930c3218141768cd507fe05c4033952d19dd0bb63ab8361193a033c01b831b2af20f1c02284d709ba0d4469d830305da33bc20495a3027a076422781b30cce34942ad81e71a850bb605e80532539004600784d90022480c69a40c1a40636e2008c00f00220302079c4d709b60f1c1e882e31b8e0d041b39561195903c609b96728183135c26d8d3706360d8416f8c9d068200dc04580cf015e1b1c36186cf0182083c07893211a4e085c69440f18092350c18280f11a760d4466a8d2d028207b435d40f1809203c2008c00f195234f466180112916350c69d80d50092135c26d82e306820d9c64e8037011602bc36380f1ab3234b2008c00f195234f46618d43291634ec30684d70c0a0044696867d0cd230b2008c00f195234f41fa8cd5078e522c6618d431a760354024814300720c04315938b1a1a1edc0f3952900d2004407980f10e6e0bb4aff953e9987135c26d831f2a9612ac16f4cbd9ba610246804ca9801e32a465e4cc18c32135c26d860505c60b7c18e83fe997b342c0b1848f0702161426b857509b60dbc16f831d197712ec69d4ca9830634ba1b0c4d709b60c6c1b04b778c56166c9d241a780a6040c0d34b738cf61552442c61909ae136c302831f0e5a552a374c317092d003e0078cdd02da)) (q (ReplayFast.packedGroup 6 0x1fcc36784e31fa20d7c7e0431381c61b6c18985a70a260c547e8804d1f2a038c18985a703623e2c1b286d11c1d0c560268f9501c60c4c2d381b11f160d9470786db062a1794b768fa11fba3f0410384e30fe50c4e0248e810db60c4c7e880e523fd0c4e1b28e0f0db613b47ee86cf11ca0c4c36544ed8ab20d9470780e309d613b47e08f8b0da30d243f082071f411b2e1b28e0f0db623941a4834b1f823f6415b82dd07d23f5c2608f7c8ab30d94707804d1f2a1b6c0d885251f163f74367897111ca138c18996ed1f8114960f883190a2215621b2c0491d02038c1b2816f1fa23f6425f8f7c86270c541898fd106923f02289cfc104470c4cb7640e380923a040268f950db63414681852500fe03947e880e30442088c7db858f2a424b5c7ee85eb03561b34367829b055a265a071c0491d0214940728fd101c6383c7d0807d009a3e5436d86cb03aa516c28985111f163f742f582070d9e1fe2365c0491d02149403e807f009a3e5436d8d050d9601249c48e808d9740940e891f90146032a292c0491d0201347ca86db1a0a149436546cf8bae3e82365c0c5005600a405080a323f2588c17a452580923a040268f951a0a340cacf80c68a0f50b4a209524892f175c1879326881f48441f283f30c3d0fd624f971286cf45941ba915c86c319a43ad4351ad922b2a176c1a702d2069c1768163001e075c68542ed834e32ec01f84dd09b62202175c017018d069e0d380d9001e34a2171c31705e9069e0078c9c822b136426d84f080230ac4175400f994650d42924009801e00440048ca306c20fd2004c011001e00241a8948b034e15d4660858506de0d9c09f92bb078e135c26e82ed022a076420782e30d8e1b5408b81b30a0e52d2176c1a706ce003c004948b06a233041a092bb078e00441768111196652fc65542ed8022003c00483512916069c2ba8cc10b0a0dbc1768179001e002418e86cb1b7e125c68146cba97e33e4a968d16822b0044007800906a2522c0d386cb0aea33042c2836f06ce04fc01c834125760f1c02782e70d6e0c14367811105c61b1c36a80670a0e348c6f0952d02290b8e008800f00124aec1e3948b06a233041a083670aea16141b786cf02225584171850789ae136428342fd89ae136417e46cf89ae13642838cb6834f00441b3813f001e002418e83610da205343658715034e12fc6bb8dcb083a119c6c5866703d21b6414741a7801e002495d83c706ce00441b086d1034e1b3c04e86d729160c7424b8527009e0534029813f007201146e3830102ea481c66681d926891b46007836100220d9c09f80390012522c36886d70e12371c6bd8d010096376ca5f85270602481c0f48d8e8e13003c1b08011097e33ec0bd8d9e8db3135c26e8257036a3552368c367001e002495d83c700221b4425f806719f51b461b3800f00124aec1e3948b00ce3402365c00f00124aec1e3836700221b4c04e948b06a233041a0844f00ce1b2c1b086cf034e33ec25f8d008d9f003c004948b0022346425f8d1c8d97002464d8c992a5a32ca283c5e916e5113e36286d30a0e02ba207c1ed03d635ba1fac01101be03746bb4367801e1364901800f0012522c1a8801119be0d9c67084bf19c90d9e007800906a20d9c675800f00120d44a458cc10d960c74a1c4367801e00241a88cd9001e00241a88cd703d60d8464b80370022522c06e8cc1068205140df86c72ac2550465c959b19a50bb6004800f09b20bb4901959b1a2d0bb666294bf199d0b8e691959b19a1044606b809d27e6550207ec301240d03061829206801303f40078cc300110236ab286b6801303f400780c107ea0f1c0468009002230b46c9921b02220b8c6e28ce3195e037c0b286bd01de346a171c4c102de32b2088c00f09ae136c30c80c10c0a03f41fa940b05be0c4c6c98011009e1b42079c0ef0d79030600780fd001200446c984d709b60b8c1b39512811b135c26e81d9011a07b40f381b31a9502360ec84d709ba365c0f281b31ab500260088c2d001e03f46c9921b09ae1364a7394ed05da53940468d8d03da00246dd87af292a10a41e386e719fd00260f6801101ae00dc00784d709ba013c0df86b70d8e1b4c00483c72b2e06d46ab4009806e1adc36984d709ba136cabc82e3010a0d040578009022206cc9f6408d8022003c07e8d9329da0bb4a7294e701ae00dc30686050cfa30b490d80450c3213642608d8b0cd207b4046847d018236e402781bf00d21b1c39c844f078e10ec0799579199201c4042840f0d9e10cc6a48c66889f113c20384b28183004400784d709b21ebca4a8429078e1b9c67d408d8022003c07e8d9301ae1364a8680c101de023401b84d709b6013c0df86bd0d8e0f1c68680ae85db004406b8037185a003c07e8d9309ae136c1fa82e3292a0d040b0950d011a02bc36382ed037e1b466dd84c11b710bb617681ed2a15139626b84d909ca156a365c399261514c60f581e91b2d139629d855885db07b46c541a980a61b4207ec011001e011430c84d709b2136c30280fd063e552c16f83ff023a0d04a6481a906c2057405c8ca905da15648f2805300a2011c02a85d31a221b642728dc51aae36ec6658d67060200ec1ba926489cb130468c817319f506a600881a91af212f46bd41a98352004407e800f063e15d426b84db05be16141b78ca30c32) (q (ReplayFast.packedGroup 6 0x22ac48644cb8656126c92342918126132c3c0872d0c820a44441851f0ff2227e6d088c69107132c14887810e5a024c32088830356237c29187f92505220e26582910e5a024c43096c911150976142824304b91496025931a85231e0439682910126220c291851f012646943dc87b70f621dec385919b1b421f8c48291af035621942928243294d220e41a88819b4248b48d2429181261cb432087810ff236843f184a105225b42437c7f5108e0694b6847f98c4a010402287c50f861d2c358866b271610e424783fc8e5b132c474872d07062432396c09309961e0447487f912be12849c587bb0d661cb23fcd24f12191e06049868f0f021fe44ba478181261a3c3c087f98f7e1aaa3c0c4cb11b246943d8919b012618066d089008997024c3478073007e010c022807923861aac2e485a906ca132c28f85eb0c021fe44a984a50672545a300c0432386024c29185e50f02180448247818086470c28f85e50b92024c26c81ab0f022204b64886f25422192440c89f01264a8444747f9812624042f292a08eb714a44b5475792b214cc4a943658086470c4ba859b00e600fc0228079121a4a844af84a506c918062df956e8997010c8e180450bca188c32080410c0219ac21c83fd0996123c2528953249a2402300c6230f4a1e8c358919b0d1a123c24a87e10c0218148f58da111f5132e02191c30bca188c020804507fa123c34696d10f62466c6d087e30523069441a409381260a443ab86ab01260a442e4885709961fe4476875b093625923fcc0990f0212544b247e180ea0104022807907fa513c20144cb81260a443ab899d0f7e25e431287fd27721ee43bd93790a3e132c0d5888304860a14b5d47bf8086011431d85a709f91e06252860123d51d6e04982910eae1d6c1c189108eb726748d287bb0d661284396c041008a130c21c872c8eaf024c02080450c721e04049829112ca011402080f7129a1d6c3ab88ec8eb7024c1488043238625e44b2859b10ae18cc022804101ee2534a4089108eaf124c97887670f76215c9dc87fc8e73133c947472d894e0ff238ac5910b361654b25896e893b1654345429185221274020804507fa01d400c801700f21a949da8467095e056cb1942918956129c24782908dcf0e3c3b842918522227c46a86a50b42257c3f688410c4646940fd82450f621eec9cc91d90d661a9c14c895902ee49ea148c073002e01e414881551116146c373876f098e031c1ce870982ee05d476a4291a3c21c243b387bb27d21a9414888e88e1311cc238832b11151b9e4458383111d11c6945856f08e10a4631182908da31684997417f82fe3df231ac61d08051276020804508cb180c3078402879b3f8ca008f7085d7079c18586e68127024c35282ea862716548ee42eb925e215c04987fd05d625e41898965034a168c497863500e600fc0228079093e1a343dc877b277e23b425483658672545c1b943138ffa168c31a84990d1a1ec493092b912210bae42b87fd0b4618d400d8043008a13d431b962f09f626542d5851f0a8e23b44c484a30b621a343dc875d0b4617641c289108127024c497899d117e0c4c42b82eb0f621eec8ec86b30ffa07ecb5684450532127c9bf42f7828a3cda175d1c10ff9024e049815105d624ac44a88f305ee57ec43482470d4e1b3449289210c4616d41c4852927965d1217bc8f3125601d4039803f008a01e417b84af08fa120c23489172a2e11041b988cd07064604727834d22c10bde00c801702b50bae049807500f20d941758469088a01d400c812b002e056c039931705ee11941e6888f0ac62192232c01d00f20bd417987bf0cb210c21e6c0730082011403c8f5122d255b41ea839d0952463217bc019002e056c039803f008a01e495b847d088a545c1b983cd1116158c43042eb8032005c0ad807500e600fc00e804500f257ecb389621256e4f9c23e82eb08ca0bdc222951706e60f3446888c711be0ba477243cd807e011424e8e5522cd024e368809306cb22e41b2887f121a1a9c245807500e601e41c4846907460a7c0208045227a45241e98f3c86cb1a9c2458bbf0f624984486859523ba4ae44a3967112bd024e35380928523469499287de81271b44313807500e600fc022807700f2024c459856310f257ec32e8469088a0a441e688e306ca16ac8cc964b23d218241b6927923e50f3600c8017003600749ae8b748523158c43c86270082011403b80790abe25bc0d584cf12fe190c29192351ea645ac81391550f4a0f34148879a81271b4404987b7177d1b661d1837281271b443a586db0db2127c222862707ea2194049888e8db7190c29492348db301dc03c95fb088a189c2ca849f282a0fd43dd86b309860e3c36c87c1120a06ac8cc81cd176e157c058964b085216ac46846d980ee01e428f8533035625ac1b288de8da324ac35389250c461654ba287b90f621d748ec86d10db2147c29481ab12411b66b7988f28da3225443493a30fcd1b2e28f84fb123917962cd85a30fe11566311947c85d701cc175452590ca243414288348a27220c497899d0ac622fa276c5a326510d9602180450b56592c27c86370ab90c5615382452d850c4e122885685070154029861d0c1e0a0a117c05500a216342c0822e81c7013436d8f9501c60d9470783130b5216ac0d885251f163f747d082070ff2) (ReplayFast.packedGroup 6 0x1a6435486008d2718b4955460180322eb434986410c92207442989830c0223a49eb87b123b21df445c47f58b4e097a300c62d0b52097c48689752e3618044af469380321fd4a0186930b7e20323fac01927a60a9c40247f18c824f4a3bec2a523651a6631685f78fee0f2600c8819251222ca12fc043008a5bf20f7d26f012748b4b5a40198fe207bc24f809304be01cc01f804500f2174c2ca8bbf0f6249848cd83a324de4a0c2fb869900320e2447d83c9120a11bc94083270af60db200cc09303de2efc3d8807300f2174c1d1919b04be16cc34b87bb0d66127c3478019002e131c0bb84b702b6408234cc07300f2174c1d1825f03de2efc3dd86b30b2a127c1e38045095a1a643fc838f22c60f4c261469984be07bc31688d52556231a12fc073007e011403c87f10ba6097c25486d884bf07bc31680930fe21a64b5a87b10fea1df40f7862d01261fc434c96b50f62466c12f87bb0d661ee43a285b3108e4a0c34b82a710ba222c4579747244206ac2a389008d33024c0f783c70946218495f87df0d3220c2430c045091e00fc1b987f10ba601cc03c83a2908f16cc15693148fe3097c35487f08feb1c543ed47f183de18b4049884d0fee22cc24f82450b4607ec153939885230b24251829089f718dc27d47eb92de238c31b83ca8f13479c38a87b08efb024c12f81ef0c5a168c34387b123361df441693d5034a4a0c42e88a52afe042a3bec0930e2b47648cd91bc8d330a9cba443c983de18b404987e3111e0f2443245059e3a3d342608f5089971f1c3ae96e88797010c02285ab09f90f26150934885234ee495191ae83df0a441e4825f0c72011402080f703de132c3be8595079614141db8403091e1a2a282c1ef0efa1654022825f008203dc0f783cb0d0e1a2c31784951081132e0f7825f008a010407b92bd0797024c3d8919b25061fd41e5923d0fd50f2e12f92170fed07be12f8045008203dc04981ef07964a0c49e92e712090f2e022825f008203dc0f786390126010c3e387c30ae21ac48e0883f108e192c2dc92bd10860fe427e851f0ae615ec28281b9044d07be12f8093242e55fc0d5851f03de1f0c35891c1257a210a0f7c3cb03de213491e883e879725bc91e89388793097c148809310721f9c8e087b90f621dec8cd9283124255fc0d5970f12390a4614883c90796097c31c8045008203dc049804310e621b41fc91c309ea147c43088790e2a16cc91e87c70eba0e3c2ec43cb87920a4434c877d0fe2024c2d9825f0c72011402080f700860fe48e185470fd61f7c26587ed076e0f2c3e4838f0d664aa23bec25f008a1fc427a87f68d330f24148877d0f121f0c04986990b7e011412f8043079624042a383f88d331a64049478984be024c02291b70d624acc8e088b309ea210a3bec77d0f1120a602580f08f13024c2d991d510591df604985b30b461934317937285230a4495e472d8c56468a1e4c09310d20f2443487c3236e1f9c04992b311290a4604987b123360a4443483c98c9a1a442df88f28523024c148864d04be011402080f70f62466c1e583c924de024c3d8919b12824b9c48443cb8126193434892830b7e24121e4c04500f2007412f804101ee172417985488523097c022804101ee1ec48cd809310da4b9c432425f81260a4439683c904be21a4b64889484bf0f2412f80930522245c3dc87b10ef6466c941888312410f2612f80930e5a188c1e589172c6a1ec48cd8da10792147c0d589048793024c39683cb0c82245c3db874b0f721dec12f86232c6a133c3c496130cd60f241e7879d0482573443743cb8f12024c39683cb282e1ec48cd8da110c9180601f8045067212a4a8a43cb8e5a097c04986410f12133c1e596c910590f2e8e082850486596212fc0930e5a188c3208291008a180448b87b70e960f2c48e887310860a1412f866e8797180448b87b123b21e24049872d07965b24b4288288797245c3d8919b0c02024c3968291008601143be84f90b4e25341e5887f10510f2e48b87b70e961804049872d0c4619041e589470cdd0f2e30089170f6e024c39686230c82011442e825f8e160a1412183cb04be0f4c6c2494dad4e24923bec9170f6e1d2c39686230126190428f866d0c021df44a3c28510b91df648b872d01261ec48cd877d0c0220a4423854510ff2134156949a8efb1e242d1872d0c464da43c485a30e5a188c34380930e5a180432082910f6e1df443f891d10e6158c452477d81261cb430086412d161df243fc4d10086011428f852909f2169c43c8925163e21323bec7b70e961ee42b880930e5a496431186410cda1df413388648c03024c48b87b123364a0c3968093122e1ec48cd8da110fe1804b2089048c031cb404989170f62466c30049178f12168c936872c90ff024c39696a71b4224223c4c2910fce024c39686230c821e2443f88df8b662e5243fc0930e5a19049bd8623007e01143ef87ed0fee0ce42d4836d06e211141c0848f2dc51e26049872d0b4255bc2df87e28e5b1fec2d1878910fe024c3268291125618b439647898b460a44495862d012600fc02286870f721ec43bd875d23364a0c4c181ab0a3e214c9bc89752c82122c2d9926f250217642fa81f70af616341c0878906da243419488e8910706ac28f87e726f220e23fcc041007e01146fc8f4b1e8d1e061e9916c8e5b)))) (q (q (ReplayFast.packedGroup 6 0xe8c1ce80a10b92562a251c3050089023601b808c88eb0ac417f82ce87bf0ed432a92a487b301fc03e855c879719142da82e90a52140c3a18376873f02c49e6827c86f3188c317926886cb18e41ff435381ae55021a2c307061e457a12dc5930c8a11043c942198c8a1104a3942158b6a1d743a2838526ed084e19485b506ed084610c821721b103de7628eb9042a3b6203cc59903f208c4104407798a6167c03b93790e4e1edca25407798a6167c498944b00eb07ec12281a50c66167c3dc87b70f621dec37c870b23b246bc10497092686098414c830b03d20504079407384860a141e4404580764fe2021c44508762ec2020c3df0be20f6201fc7230f061d9c3de84750aca1a2a01ac62d09324bfcaed401d807a0d24183934e8037413474a821b2079006676490fd0436433200bc01709460f2c039803f0086011403c83a30036238c3178373091e006400e896f238616ac492836d064e0ce44ac9305233d0076022803f002e0f2c4718373091e128cb6881a50fed00661e580170036238c00c88190946147c07b896f0b3659e4459401b803601cc03c83cb006a0e8c35280170946006401f8045003a2074474862f0b2a0dcc020851f01ee25d4add87fa803b006c0398079079600d41d186a5002e006403a8043008a165403b851f0a66007440588d907120fe423488cd088a1f7c118910a803b00d400d859500ee147c251862900e601e41e583a3007e0074022903f01ee0d9435682f328f24bdc3ab40778036128cb7987910d6255c2020c48f0d1a5be43dc401b80e601e41e5803507461a9400b84a3003200fc022880d1212231c486862f0b6e0dcc247801b038208c43f1401b8a3e14cc07b8900802f0f2c00b8909071e1f8c00c8017101a0f2c48485b70b42128c317807300f20d041cf803f008a07e41188e3521fe35d41a6834524a1005e00b8019079620642da84a3070a1f4c2d0832900e601e41a0839f008647043dc84a10e7a1d741a985dd040a081c6a98760802f006c1c180730796006403c8341073e005c062803f008201dc10382111bdd01062d281f900e60f2c2e1807906820e7c251804100863cbc84f8d7504b657c43dc868680370f2c00d87f6842300fc71a82191c8101de1e5807300f20d041cf80170032031402180bf1d59006e2cb84a30c5e1a1c1c285970b860ca4039807907960d041cf8035002e0064062801b00ee1ee43d887450eba17742ec851f04260de466382e72d361ab410881d11d6d084e1c285970432084c6ce969a806b128c1e58035003201cc03c8823132a24442db862f0b2a0e8c1c4869911da18048d14699806a165400c88230b6e00fc0228373091e5ad4300c7b90eba177411887fc8bef18bcb5a45e58b2a59e2289c17d030a3db2267c257205d128e1e5884d0032200401a885700e6005c03c86a50fd603141d18835071202fc97b84a31dde2104257883e894700d442b86a50fd6214c1e5884d0b2a010c322844123ba1e4c9ae88391086470c41843cb8d520f2c01a8043008a133c28986a712f21efc2d387f509f2592c49789890a3e00d4353899d094616f4317849f17961a22289c4cf006a01d4039807700f2179401a87bf0d4e144a2f2c6a72475133e35384a3079600d445f859b2cf1128e01a80190d4e208a1e5c0350d4e215a1b2c3650eb50f2631993c486cf0d9c77043658a66148c4bf42c58a3e13ea12fc34b21fd03de02180452c3100d607b825f058a00d42ca836507924b0c3ed43c980321f4c1b2c0350b2a16cc00c8365100a07ec153878c86cb03dc12f82c5006a16542d98043008a4a24118882d0d0e56ec3dc88a50eba16acae584f8858b1884316862b0796247212fc0350b6603dc12f8595008601143e387c30eba1ac45df88cd071e468c39685d90c421b2a12fc0f700324f44405881109464f5c3dc87bb0e8a1acc00c9221101903de01a85d30d1e1aac01a825f091e0b1491e80190082011407b8813107e18bcb5a87b123b21df444d42c58b2a495a12fc0350ba61a3c355825f008201141fe8439006a18e407b8403076e0b1491e86e712690b163e486b3288d097e01a85950082011412f82c50c7203dc20188d1076e48f446a87c3092a1ac434542c584be010402283fd087200d43f088e90c76190446c96f7118d097e01a85d300e600fc02280790db100d601a884d0c5e17da01ac3650b42180400c8043008a179401a84df09ea1efc2d384f904be1a6449588110fce13f428f8921238219042e095b705562f2c43440358c0217941b285a1006a4b0c3ed88a5099e17042d081f90d0e4a243dc882d0ef61be43b081a5235e0d1410640358c021b0c1b285a1003200d43e588010fa6205c40283c9238206940fd8463048a1ee43db877b0df21c2c3a591af26f20824b84934304c20b140f681412e66482a361c01910221f9c48e86c311291796315862f0d310f2600c8041008a1904325881d01ee204a1b2c60106ca1fb43ef87e70fc61efc3f885e507911fc625296b88a9317142a447ed86ca1fda1e4d2a10fd90d961e4860100321fe48e087b123360d9449587f110210d968e087b123360d9444f88e886cb47043d8919b06ca368432091c10f62466c00c93d310191fe63f5801910024a2441647eb8c4618bc42943c98c020f24315862f0fd61a6641c87bf10850f2635483c88c03) (ReplayFast.packedGroup 6 0xf401c930905b612ac2a985511c923d1c05c811d010d0f7601d803907b9210eadc820c89d3166c274938a908303fcaf1483f807600e4b514041807a00e4222804087bb1d2438583dd0bfe0982274d2a309d120f68d29285271913a601d803d0c5613a200bc017253906a600b81a89073005c9724835802e5d02390c0170e4120ce00b88b69063005cb36482d802e5a42413c0172d6d208e00b9608903b005cae24819802e5a4a1e1c0170785205e00b96989027005cb0b4811802e5782244c0170911203600b959c9017005ca4e4805802e51321e0c0170781200600b92de8fff005c92143b9802e0ee23fdc017247d00ce00b8032810f005c043425f8ff6097c88683492201097e1a6825e8ff738dc71a83471c651fe61a48e0c8fef07740f490ce8f4718648dc80088d7f1afc3d147f58cfe59ba3f8c22d28a91fb630c860f0c2a181ca2b47eb8ace15acac1868c8fd3560cba240158072005207ec04f01f9141e2d18506889f035c22741bd83be06f2308c61d0c2118c6318971a8c4b18949a347e78c765c023f1c62f2d75128e02784a284270e1410944e58646139215dc58105751f7e26e8aac8e8f18b43a3401185fe00421a7c5b3069d1f6e1da87e681c7012c07147d7895e40023e9c1c50449094e2f982528f0f1604b59472d888a30ea391c62f2b611afe31486be8de3198493c46e7807a514a34cc49f270513d62cb9614803b0d2428686c7015e0004006801c81fb037c07e438b86920d4a18ac6b1236e0914a25856705250a0632f962483b7125424f891a83470ed42298364823f13d44cc40f181e2245408f87f911e1047e08f80f10e46068c078891503b61cb20d1c49f034624ca0edc0f100ae047c48a8389133215244c6872300aa014434c87d309721fd43f18ee71d7219ec2808ef8823f03c448a872300da014403889a10ff223c419c811f12fa498c4998469093e111439687d30fea3bca08fc0f1122a1fe447880f10e46015402883392afa1ffc0a888c32e620a8c112882681e31b9c18a872300ae0154011806f023e0e2c1c386f1067255f40a887d70fbe1e1c25d87e906ea41040d9903503b603c424f828081e31c8c19c957d00ae011c02883c7034603c43558f170b521f6a3f4c15100a23a7419982a72ae6497a3c3c0510f0d1f7e373811f0e460c541c486f1067255f43eb83870716009403884bf031605e40bd925f0f861ac43ef85a92c8a0da417083c700aa014475c8047004601bc0d98eb10076076c90386d702ba019c73347dfa71625ca3ebc7d3097e015c02880531cde0dd47ba47d380ae01440298c571f911bc63f586e7023e0e244738071062a009416f88dd0e4601b402b80510fa612ec24f88cf0de212e4ab686a908cd1f4e3fb87c30d624e2a3c3c7f51d3d1bc61de805700aa1f9c3ef88eb08721894647851f0a461464470411f8de21b9c3f587230f0e0f1c3e98071062a009437882df023e1fac373872300ae05e40c2925f0f921acc26484390fbe12e43f688d28fa7014c7e887f109711e1e396849f119d1bc618a86e7023e1c8c19c957d02a2014c37986f12356229a379c17d030a3dda378d25f12ee1f0a140c91f0fd21f5c44b41a3876e5a5c3f384b8823f0c54391802500a201c477784b9077a047c76f82df05c247243f387d30d55047e39180510dce3bbc25c83bd00a639ec02b8ee30e5a1fac160811f23920dcc0ae8e6507aa03b409b8280823f015c0288ee305fe0ac43738eef09721cb43f585bf062a1c8c03680210fee1f1c3e487010e8a1d74359837b0ade1594193957d0f0e068c37986f105960f1c1ea811f1cc91e1e0a887871119068e46e805700a23b8c17f803d077a014c73d80551d6e011c011806f10c6198c0d9883308663ab421c81a3034a138c264955b0bb2062c0bd94d104391fde9d9874310c51fae3fc86e68fcb180c30384328e5b014402987f68dcf0c5439189030dce1f0c35894050e5a23d4465927502a222443f287d7854e5cc218ac315106e1b9c3e186b123821f92373c05727aa4f44941890710ce466440743158e4616fc3fc87d7093e1fac31786e7097e0c5425c86ca8dcf1f5c3fd84b90dce42223fdc7230ff21f5c24f87eb0c5e16fc18ac3bd0ff6233c3f388eb0c820c523fdd1c90ff61ff60a8832c8fe30ef43a187f08ff70ce493188968fd720cc3f5883c8faf1fe4391805100a61a6425c87f700ae0e243fd8833109e0ce493196c1107a212c31692830f861ac499287d68ff70e242df80570c5e1fec47396c111c2192418ac31511191fee1de85ab2c8a058c8e447f980a2014c25083830fef3f3c77687f580ae31aa3f8c88d10c6233cb6487e711d51fb620491728fc7015c02983bd0fc51fae19c92628fcf015c02984530fc7195421947e1828e051433747df877a015c029936b0c0610ca3edc15d2c891f4e2d481632c891f2e704834b1f791efe204956c8f27015c02983bd2b251c8e25b87228efb3f2c1ba8fd08eb705f40bd8e808e471c8c028805311fe12543abcef71fb205e4849474380aa014c05847238d321b2c373c05100a612fc36cceef02f23f42365c05700a24224750837521011b0e25d90888d33015c028885e8c674bc497d85568a0f07ecba186868323064428343f787ee4842300c009194e0d246cf431b86e20dbc18d80e50745140e96c80c9018e)) (q (ReplayFast.packedGroup 6 0x3c6478581771e7908a610092e3045127160698e9a934b157463f808693470c048bc499f88320af24cec9171d1605e47b049999fa605ec8a749959fb605ec8ac49899c163e144278f60930700e40f580dd027e267a4bfc97f097e13048c7497fa31212f48c249799e7a05ec782497581ba038484543539e3e0d4c78440b5840e02d24b8c0491cf108ee71380d9047525be06980d91bcd25ae78481791cd504960768124847740ec7bf8e2703c6081c11d882892cb0c1441442bda6c20bcc15e8402815b022c056495f82f23f724acc17902fa3c0a4a9c17b1d05251e0bc817d1f71030602780c0928337fc7108931861620a2426c31129f51e3e2e983a28dab3bf40bb8f028c1719cc096438b82f6398a1a9c17b1e8906ee0a0878f022d05ae78f88291efd044e31b91cc800f04fc04e80f30dae001c39782ca81d7044c6a080eb0d02373467480df098212fc6eb8ddd062e053c0b081bb07da05aca7a8d21095a118465a867b068210846f18d9506a6038c0a289310d8d044e6ca860b1a8204fc01c80eb1b9a037c26084bf1bae377418b816f02ce32d469080ef07161b1c36a8113078e0eec230867b029a378c071893087170e2c4268db50682551a305cd4101d6373426084bf1bae37742108d0502ce05cc6904515862e108424bc14d08cd03ae4a089471a82373425f80eb1bb906ee01c803719d205ac65a40eb9b9a35fc6ca8dc10602013c06f86810c2a182c0f4814501d610dc0a681bb08d212b4333867b0682378c24b8ce902c205ac690808d1969125e0a281e901be00e496084970552369a0ddc0df078e0fb41f48ce91b6a03cc00e8d2102ca32d2075c14503d23704180804f01be06ec1e383ed19d220a435e8d0501d6577a0ddc1e91b820c04027867f0c1615fc1dd84610cce19ec3548081029e14546f18ce90bae00e49609327236a098c0dd820f03aa35aa4a0c9470b1215fc340867f0aee0c7419285eb0d56116c4a0894dae2a12b24a3cd411b9a13046eb49418d0216242bb954d1bb924f62ba858506d924e6027804d208124d649a893903d607748694939926a431c0f090f2926b077c0f681e9219924c60f694e0925f0794aaa492ba1e244c42eb913a924b41bc76b81791f652486245891f871e0e245ee43a187425c4248ecf5d1fc605e47444917922e060c0bb81811cdd245e1e6817502e639da0bfc91102fe05cc74049119fda05fc75047759d563b041038dec815b1dd4056490d82821af2484c3070039241616980328bdf168c0fc832f0b8617bc3b087650f724b6c2f893248bdf17ec2f7947e92073684916932492030e242da832f092a0ddc94296b491f712845bb48f38b7e16840fd84350d1617d4b7387b891db07ec2d1974b05251e360fd878c91d3168cbac48e3832a06ba46cc1ed007205040df41438286051c0a48f1291ab009c06240a5813e029411548d3864650e2468c65b0d42173c995417f82ea05fa44fd0b1223e095c7a0479b85d21e6c3a7921c854300a444f429d853a0a82466c19b03a5231e74d9043042e4142461c141028a3bfa45fd0bf04ae44c245cd00b1e1a095c7fa48b7848a091c56248b383361472341c2450d0522be806900f0692385a453ca4523c6268a150c2a113e522962d99430914737ec71f82571c59227e0138250913701540f88086912b08c45254893832e06d2447c5b70b6a16c4542488da7ba222e1c7838916f501de57e8a1b00ee2e9a155c38f179d0a864d382ab139d0a76150829c911300f401d80371c51220e15482a3055e2cd243fca71055a294a43cd52b044d09be326826e90e70794960486fa0b640cc12b8f1490db00bc01882508fe73d9c0bc8e8e8a87138c185854284872cd41218ad88d07090c4e742a58546294214ec9df053a26d2150c2a505422692249c32b092611ca237c5650be21a0c23744c993d6132451c82a70fe64fc49ba8a370d5228d23f9c7c3062a27122b0c2a702aa15823f7c33d067e00ca264c6a70d4a28dc31184c92cee1ee43ae93c3146a1fbc50f8a092de614a451985cb28f24bdc51447ef8d4e1a9451b8623099228d4220886e899327ac3528a370c461a9c9e18a350fde1fcc2478495094221b451489fb23920ce40a88a092aea287c22086870b6a0e243dc87b10f761d748ec86b32de61774264853f0a7a062c0c686bb0e0a07f411c486fae2628220e7c0cb019200a403e81ce90db125424f8a29076e28523d9c4c70f661a2a434c61f07f60b0400448658a424de2431c62715a519be14286470cdd21862cb838f2de121762d0946325e1024e049923c8e73091439c48578a3e19f2429d6cf07fd213e10394f8802b03bc8eb4005800e00140018001002a51221a1c5970eba0d0c3b0484d81b655023f0c0df0cde19ac3f093908ceb550c1a486749097135c31b861e8fab1f5434a86970ece4f9224bc1eb092d20fe0a783f12a891f6628f87cc8fab1f243dd849527bd1f3656a89ef26f22f022a9cbc315ae4de44f8455195ae27c428f9379178513a692a80b087bb026c05d43a586460e921aac2312bd5083610687d510961f62106c0370076168c106883f105508362d184e9006e00ec01e862f27721ee43db873d0df21c2c1ee820d0aa6224c2b787cd114615441aa8888909718bcb1e85529087165492b923c907f07ec421868a8aa718bc41f4551806e) (q (ReplayFast.packedGroup 6 0x412a6f4c5d71bcb40b40b98fdc9bc725d46eed0570bae42224bad1f120b241ec7138f7f12ea35826e6d4592cd1302e60584cd0991022e045904a9b6b373487d4c99998632644378045215936ce2e986a516b60fc41f48db296b71b3431d83f909fa143c2b98b5a9b67174c35286cd0c7636740b88db307f2100c1da850e9b67174c36691c30c760f8c616822d0fe2143c27b8db51b664cac6ee85d5231537762eb86d89b9b456c2eb914c9b6f41d42eb906c9b6b174c366850f0fe208b41e38c951b664cac4b24db3a62e526264ad1fb138a414464a8e1c9b5b3a8c6d68f7e9b630c5c97a4dafaa7a12ca6d6c18520e90d161808344990b14d429e852b190936ae77f8f15030a39726d4c17b1f4d33ee67d81e503da43126cec1631b39332e35b882919951e8e30287a29b3f0edc2594d9da86a0f32136c26d223a3ec413590d684db09b47d382671f2109b6134826d219d328e134826d21a10f3665183cc8c6b182431a4d998ba61554445948d12b20a8c83a895f1db91b6636c90888bab1754445948d04620e3cb3c89ba99d7174c2aa8ceb0a7e419a6cac139028a3e9a6c9c65d073d361e08687fa9b0b136c95a409d813a019c7b04d83a04205cc7e84d7fa0ba3c4c6bcc307105134ce7b685d71efd34be82a85d721291af669789c481df1af441480ef1eb134be8f891fb1a0b34bc6824cff9cf61bcc7d84cc5809633fa58fcfc502e6406a07ec4bf0bae03f48be49178d9a173cafd9332879b0f3448b8e85030a3d624e2cd331e3105ae0b589c5163d05ae0b58cc49aeb05cc0bd9014985b196c3668d74923b30b448e8d7897b304fc5ec491d922e05f448e4d799cf6175c7414d75a40610da616c17302f624724b2cc2d1f4105ae0b5907d1eee3c644b2908a9ae715cc3504d7184d200526b6c1e303d240c20b5c5d702d535aea9a861e938b03844e246eda05e0794825450d8a1a1bb40064d6783d6078c0f48d4b215532be6578de49ac7382c2eb8e109ac347ec2e98d610276345c1cd905e9ac30f1c414804b0ba60074006839b1e320fb4843400d807a1aec363834d2a5e00349a74d49819a037407080d90746388a045ce1d209e3db482c9055199e3a5401b813b0616022a168ccb5009600047018f9d1f460b447cd4cb59a9232d266bc14504be358401e850d269e1b1c0068cd7015e38d266bc145003a335c70a4d619c6602347fe4d5f9c3a413c7b691f119824142376c6c70dd9354e1c08d49195220a46a98e029ab7352c6a34d53905200747cd416b82d60c048414d4f814e00ca64ac38101b63252449c893036a137430f4d4d9f8605cc80c4d4b83b2524c49a4d49860e0c3c8814d4783ca07b48514d3583c642aa699cf110bae3c7a697c38102d6175c64a4d299f2e05ec8744d1b9e52175c79c40f381be3e5c84d90f31ff2012c0f3830f01e5345e82585d720cd27ee0f289fa9a2b47ec78c903713f7095c4fd42eb9f4e3cd48999125214e0bac71d4d0d828a3432689c2a102b5344601d84e3061652c2686cf851e4a38ac85b90c1009603b406b830b03da1af208bc257022d022e35d808b0d8e54ba682d1f110523dda67fc04f009a3e3a67dd0a903ce44e267bcdff003a3dca675c1e503da40ea667c04b199d33a602486bb0d8e05e478395631be1338e6718f3903ce3c82671c1e503da3c9a4b5c30f12d50116022830f19d2095c7d581791da10116671805d19d601147d581e71f01011603386d702f23b440228ea699d707940f68ce99f1a05e47594ce3807220a467182571f5239d4702956300924a7a671c829007238047388f890696012422786b699c33b2c0bd8e7499bb41447ff81731f39335e70e81731c052b4e5698e7302f63afa669c38f0712232a29bc4c122290b461a49543003a1b1c29b872905a1333e0248e6e9997012473d4cc9807253ba426c1ed10990bde0a182f6998f3d8c0bd9010998b3c4481e905903c232524acc5d312b1314e014802d02b526764ce891718a63a12661c141027e04dc7b749319e5e444487f90ed12623e72660c13b003914fe29f85370a5a321265fce531c8e24c47054cbb819a32640288086997354cc05d4ca99e5e3ccc6fb8f2919523cb265ad111061643fa658ca8520a2413c8f8904b1e2247ec70e8141003924c60f68930995f05f47034ca9828a07b4185801c9947245c48e817d02f639b252ec29f14b92a1654280d701be38d2542ce1d01b64142067ca851d2a033c70e4c99993232a46514cab98a63a6a654c0db01aa379a651ce23019e3a6a64cc0d701be03446f74c95a0a241647b6830f1051315e77784bf1ded314e379906c98773d3c25f8f56985b05e47634bd9828a04e47804bcba22e2e5625f910e96ef19fc098812d0cba48125b9d3b529d52c7ea10941f1d852566490853317b1128e25196512225128e26084bd22190e2e4ac838b1cb5045e08b84a30dad2b4e28981791f312ab62ca85dd0f2246dc35892bd2e8a1324311850717852a1606b80d11bd1026e63f85cb013600ca284c5950c461422529c31f056e088c2a382f49473204415f4a37892a1eca04dc09b014e05c251ac5770b120dba519d2bd0c56508a056d0a71c76081c0564a299e323c140bc8e64943f0e3c1c489f4942b28041c28a0c815b3cd471d8ecd015a3e9a461c13b118528261c7958893f70504a98828e93d7) (ReplayFast.packedGroup 6 0x8840ec893526660752110c6ad044205ec0bc8829190a3b72110c6ad0476088464289471d0508ee027897084431adc2278cae81df1ebc675823b05e6333c4b789750d8e03bc05a95611d2503be4a08df2815b12ac0b887a3064219fc1f7835f00c6029c1d18d95045901162e98005073612ac6ce8045013b057c8d880e5079901160b8959b00cd007620c822d23d100160b5869d1b3a1a9433f83c70ba6001419282b909be135c31d804507da0f841f481670c3e02b46a4801d044203bc4f58b1f013a1b5c364872f131211d40bd82d182e64032077cf1920da417c81b8f771fce07a46b8401d864a174c077801d044310646d8952301620b4200ecbd905d61b54180822100390c0618083071f7500761c7801d02ee001c7d6401d9ebe00746fe42eb82f605cc70b8ff1201a078c484422183d2078c7c040ef87260bcc175804b06a607a407782211e290d4e81881e31afd0bce6618eff02763c4a110c22103020bae7b781e919ed02b666e8a85078e03cc05642d190da0bca056d04b205e3db48278f1103ca35e2022c5d30d4a05ac00282b9238618ec26b83250d3e1a746ce867f078e01141f283f1029e046c0af861f111213f46d88579057e02b46a482d105d603f607e8f6102ee3ec21a2c263272a09b2175c0c120ee41f483c90871c46417c7bb82b1069a07a409d934e85a315ec1e680510baa089c44d819b018600ca110ce131fc23f940f4801c815b337405680f381e605dc0b98f9881e73fec0bd8f5a815b2a14825902f1c3a3db4827907703ca3302022c5d30d4a05ac00282b90c76135c34f869d1b3a19fc02286350137100c2098d9e80cf2b4c8268f6d030a3a52022c2b909ae18ec33f817100c60b5c2758061014e1b4c6ca809b0a1d00160b58d9d078e02b402284ab07da059c1ac8c951a2a001451489991ace0b4418b841923e636ba002cd15000a24c46548d5303da03ca022c0ad07f23674444816b0d4a0f1c1b98359192a3454022814f02be36c43568d5f00ce0884168902302e63f4a168c3451a9a007470881731c3508862eb8c8501821aec363898901fb05ec0b9900e8183013c0258fc480cf345464a82d1196a335c67490ec808b36740b580ad06e60d6468a8c9511121a941e38171018200144cc8d15192a019c20c822d262e03a4022896a81d30e24b69400583d6175c17589791a1a32fc4fd8257040e001429e8cc88183345464a89311452354c0f68d28815b05ac6ce83c707e20fa4369806701d21a940b5831d1b3a0fa41f881710d3a0fbc33f82c10012018c34f80ad014e365423380810da61ab406083c718ae345464a83e30c3e03f42eb82d3044103a60b58d9d0d3a0fbc1f483f10da603041e38c571a2a32540b8867f0582002403183e30c3e0c743528a2901d2045c1698958815b174c33f831d02d61a7c2bd80c10b5a0b4c1e38d9d07e2315c64a83e902e21a741f782c10012018c1f1861f0d4a1b4c074853f06a612bcb928d1304c602b21a9c6ad045a119c040931729320d4c6c988cd12690d4e62b89990d5a345464a94991b2623346628353008a0e4c664453f81d21ab462b8d15192a1ebc0b880fd0bae12bcb92853f12f103a662b8d15192a28a407481168da70fbc18e83e907e2267a074cc5702e203f436984af2e4a03a2056c0ad133212fc459c9471df102b60f585d7015a25e40dd8257193205ec7c240c187de0c741f483f102d6267c16b83c71b3a0fc462b8d15192a0fa40b8816b0d3a0fbc33f82c10012018c1f1861f0f5e0c74352806701fa11542578d951a265c9400f826301d2021c0ec86d3022e03044bc40fd845a119c03688b280cf315c68a87af1452266403381e91a69019e07e86d7187612fc0338fda945343f40bd8fa2916722cc0f681eb03ce426a459cc571a2a32543d781710da6045c4bc84b3262e202c0cd826d018302b467181bb0dae095c06090b8822f3cbc882909f022e43b2369c5d7262e2b4a15cc3250abe56540408db0813722cc04d42218f5e0b0400482df057236142c7839f0162088451489990a7f14fc642882919963e9c3698ce29b2b12bc0ad4d619dde05f48a64d0581c247c468289c49abf174c2aa8d6099d3345464a8ce91abd16b61608009057216b26b0cd670a7e356c8794d159a2a36526afd0eb003a38ba6adcd671ab5345609c81451f2e175c7d54ce9992a0b4466b450d869a1432671c0672b2e3e1264ac0dd1509038654280e101b2388a62bcc9523f6271411d85d71c46417c7bb80d91a2a14f4414496b99c625ac6748e6a92eb14fc64286ba82d736cc6c181670ba636740b58db31b06057c4ba84650d4215cc2c08371073525d62e986a502d60c841f18c2d29651ebe01c803b006e37d211dd03b20ce416478f825704750d661e391f112ea357c2eb90791c463ddc06c8d6082d71a946d98d8302be1b346ce816b08ca0dcc9da932b1b321b620b5c3c71b3a174c6d986a50d9a15546c1815f1b6a0f8c18e8c2d1b9a08b43d784670102379416f8359232a4c5c48b81d5126a05ac0be8c569bcb00acafc4de382f63f626c1cd9d0d4a174c6f484ab07d20e6c2e986cd0aaa378c367cd831aea1b3c6f24de98d9a367435285d302e20fc46f483210e0e196ca1586a125ae0e6c2b983709bd31b346ce817107e20dcc2e986a50aaa378c5e58de91b05357e8fd8a851abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c30c880083af075c15a485d81ba25ba414c16906e51ffe2b996d88feb01c403684668fe350d40b84733a0aa3dec74f904720c6085c0de421b83e64d92108c62b26b903de10880f7043643e2397c6cf0da51c6624a885c8db33dec0c28e9e87cb0f9480b81731f711b4e36986d5a0da3ddc0c08fe68da734cc36985d71b6e06047f746d3a09a06047ef4515800a145235ec95f1df51a6e95d83688c6b0dcc015833b26b1176623e84ac81530cec05443698aea16141b445ad8aea16141b8453f8ffe2414083421b8436432a29ec61b0c32361a28ac6a5077504be07d812e8a1f01c4036846089ff2f8c915423b809608ea274c9c507f21af41ea907b209e175c83c44d3809e012c7ba44cf809e013486f4475ab863792227c5350a562a82215cd5b1ace426c0f390f2884747ec68b8d3300964b021fccd2f210d0fce17694d30012481c37383f30e32366c6a88d8919f2095c99f4085810a13fa1f9c00919be33641f6c1450dcd0fae7bd907103023faa1f2c17702f63da2108c21101ed0f8e0a2920887c314cc2948bfe85e72f64179435f93123dda18bc31705f10d660ca81b485730ae4afe431b84fa208c169863485bf0b7c8a7430180520284a5642dfa26609a47e941c3912654d4425416b87c6361416f41178ba6134c2998b10820f00cc1dc82be815b04fc056401ba9b205dc2ce4005800a053400d841d0d4a08b4a9694c12a3e041c2598027094e21f405d817081df12542508bfa815b051468d401b8036001405686a5022e108c0a685d30d9a1a840778573263206d40db802d038604aa030c13f028a3cd200dc005015a1a9408b8423276a0ed433f85d305820fa41f7800900c254ac449936505b601f413c80c9003635842ea8bca80374224a4685d50035045e0a68467010a06bc016812c81df19ec0ea40cd82ea4082056c0ad0d4a174c36680cd16b61552066c0ad0d4a00142e983f9019a0fcc1f283ed022e114421186a10ae6160404d839b0602462c35085cf0cfe15f430f82410ba60e6c08780ef16e6358484440ef8ba60e6cb4e90891ac223440cb80ef02d50c0635085cf07f22564a4685d3111a0a8c8ad4117800a033408d95de81df2f2c728862f2ae21edc3858261040e1324b7284e322c503362e980cd09560e6c066800507d60534077860d0cb62dda077c0ad019a12ac35280050a2a4ed407780e907f20f1c0b78167022e453c84582eb82ee408a08bc04502d6045c658813f1e5d03be06680ad0d4a4ed4366843907f212ac24780ef25e655c2077d48d12b24464118838f142a20244fe40cd815a174c23286a10ae61604066832101360e6a066c0cd015a119435085cf0b0215cc1fc86a506d203a4077816b2315033605684650d42173c2c0857307f21a9400285d305d6114404d839b0602033489990c104ae3d3a180c5d30736256418042eb88ca1a842c08573029a119c116832106d2549c0b89729017508861108f1883773c44267904a815b174c00286a50d9a0b0400483ef063a0f8c1f483f1029a014c33f8b770842108c3fa969d08564c44350824104ea09349da8d7304c616042d780ad0a3e56542ae83d911a6470c0ec8595019a17643c891b70d6206ec0a882eb060322fc7a642eb81de229c11889cb234a26ea0ddc3c720420d4c4f581bb20be05dc88e40cd8baa2f2c82b40ad8ba61b3416083c709ee07d404380cd015a0d0416980b900660dbc0b8831b01120e040a8801305d60c041a9c59528ee55c2180c7af258e062c4ba86c7015e228a175c595155a05ac5198895099105ae0b58231099214cc4e5416b949614cc52740ad926a174c16f839b0056379406580ad13d622fc0b54221a0be095c81b4197a1ea41440bb8ffe82d703bc0dd912920be260c89940efa21a2e5482840ad92b21754802409b89560dc41b480b90745004e027804d00923ad2002c0050cfe004c34e809b07e60f9408d80a7aa56224c05884d71ad5026e00985d3013612ac1cd83e107d619fc6ce80050d3a02b434f83c702ce54ac44980450162135c30f819726ca0a84ae9807d03b207cc2bd8d05044e2f64062891d02d5026e33f86a51b3a0014009869d015a05c404d80a7036a12bc629409b8c6a1e8c33f863b013502b616083f107d20f8c1f7800902e2187c03195352a5602c2009c0ad0026057c6c14013815a053c1f98013000a174c35286cd03aa54ac8e685730af61a8432d822d08ce02140d78029044e057c077416b9aa624c2056c6cd000a1a9405680a708a2196ca1582f5006206d2053c0a7010a06da056c5d30d4a004c00286cd03aa02b40b3816a83ab0c94939416baa5618ec8e685730af61a84113865b045a03241e640ef818a0f32056c63b0d9a119420186a1076a15cc28791cc8027001435283e3063a30b400980a788ce02040db401387e2367400286a507d21b341f18c2d02e202b432e873305820024279867f0d36029c18e822d08ce020400981af032a089c06240138d4a0f8c616831d08ce020400285d300260b6c3f88db5122e1b6444580e185465232056c4f30d9a0b0400483ef0cfe1a8403080630b9e065c2748250813b4b54a214045992a038200ec17b02f23b52002c5d3000a027402285d30d4a05ac002839b23860ae400e86ad09560d04190869f0d3a36741e387af02e2566c056863504fa03bc6a48bd90716) (ReplayFast.packedGroup 6 0x7d40a88163262e030c19295ab2c0a02040a6855d00ce172c277859517c61bcc2ea892101d2222c1158629048a07dc1ab40c38cb6174c061841d0d421e1c0cd40c380ce094406e8be32c9e030a128c69f0b9e030c3ab41f5a70a07d4a1a80c702e2009caf141f58cb60f3420e814d0d4211a42b98581063a5c540cdcbe30ead0406411827c81bb15dc379409da70a19fc5c2869f013a0f32053d02102ee4532031c00b0ba623648e5400b88a6002c33d86a501e2018c915869b011720e45f1406380161a9407886790cf6114c32a84570cce101c0458681077a583c420806307f214d44a0816302ae07d420e8419014e1ebc4ca80dd04c60d1412885d70336241206ec99500c20374080895f061e175c850910721de013c43945778dba175c033408b80161164229865508ae022a29ac17702e628cc20e8fb481b7036c48445138b661fa2274c61d04f50bde0ff883481b304fc17b40b581b202d20bfc15102fd113e0a0892e848722dc12143558b320d52211c5952de50f5634087e6878707a46a342d5866e0b5208cc0e502310d3e01d86ea853b197cb1840d780725b2a046c0d70119099e31788ba847716c444e42398d020f0a119c6811025070e32f882682030374092910c80c7195422b845308b2002c0458063286a058c080841d0799018e35286790caa002c22c84531452115c0458681077a2104b0780f10cce101c022817100c607d420c841d046613a426981c304c6108a119c23305e6011425f8345024b03044cc897903d604946d4911c846712fc87a817b1f3907d61de8681090a1224ae185810fbe066c4fd8610832701f40e9408b8d4a28a425b8a3314521a9433c84b701e22f8c0c994350172058c04580870d9e1f4c99c818f1261064e51a8635108257dc0b8400b88a6115c2e98193001506f66d28d1f02ee34fa0c9c39b083e07d20c7cda702ee3482045c0c3150a43ec15182af177a12645d340198c924dea005c4570ba60e6c4fe841f074609e4035801914ae106420e823b0d0219541de91c902be0ce4b4380cf0682116422984570cce101c514867905e6104c0318159014e1ebc0458cfb0dba15dc0c782630fbe20cc16a81bd0462132400585350472482c831418f99f61ebc179823b019e1954333819304a2070c0c7819b2c3a569407b8733089e26bc35c920b0e36099c44f828e81171ebc17980cf0682114c22b8667080e022c13187df10660b5403381bd046208cc00582af054627ca005c23b00160e2c14e817901da0d3c769429d9c0e3ebca6a8fb8837b1ebc179823b019e06f411c91fb1b5a0a744f581851bce081c749429d933e132211cc23b02fa05ec73c8ce11d060c1497541bd85e608ec0678239037a271c00541bd84721ebc11d838b037a0a740bc80ed0eea0d3e5258edc853b5cfc7034239a14a078c85a41bd84721c1438b86df051a3e92045c23b019e0d0432a8667032609440e1834f031e066cb0e842b2b4a06f4b31808b0a2622520dec1bd053a08c424f89c4837b245c17981bd0462229c264800b0a4221b20dec57f138a06f44e383d5071506f688d8fad037a43522bfc49f135115de3899662877f0abc153887e8033174c1cd827908ae0e8c20f89fd0031030ea1b82311509006622c845308ae28a433c86a5096e00642bb857f0b16185430b85890456030c90881711bca314c0d795a681871954229843704fa0efc90195a128b657a200cc6a5096e19e422c8453145219542e988410186105c21086732402569411285d102e24c4c2d580190eaf56b48494019844a12dca1b8a85285208c487d8019055e0a8cb1b40c38d4a12dc33c845908a628a432a845702e2018c6f28c5302b606bcad387ff01861d5c25b9437150a08c442e47138a263b1236ec8b31b591b3e3678910824b00e4905828d0e261b740928fd3060a3f12569c45915a5254e6d6894712a52b4e0299339082e20ca556c5d313f92a1624f84951519295e3ee839a81bb037406f910c838736140e145898aee16241b841f5a57616b20cac199032a07d2525c30526350efeaf69495077e10da519d187222e175c8c94a298cf656aa50ac6232e89022e8fd808a93fb03948d849fb8a2e0bd246cc5d3000a1aaa215cd4b08551e7e8a18f3d223a23648a7400b9c3e002c3cf49eb9bfe081c7b549c79c3e081c8194193844a4d9c999921303261ffc01895a684d338c4ab08ebe84cf09a41338f92938b295c54991d514c526be7d481791d9d267e11c8535266126267308ebd04ae3a924b8d6a1078515061878540919b18eca2246ed92e2461c72c834922d9018605680608abf35b437640c58abe155403e81f120d603121f0c3e1119925d6b648b609283250480f434b9c720d2c1a6912492e325c472583471ca125c61a5834d22c925be2bd822692d754ac9b2827a92cb377484b495f9e62175c7ab40d181be034477749598bae3f724a0d0030bae40aa3f7c7ef2a75108e8fd89c5123a00e41c98422926334e469585d71a89247683e905f138a422c18280392581245e2c985990991241687c8ca31f3d2346072933c919b53fc60148bf864a57542aa46bd8d7a425a42ec96520ad033e42e80ce914f042c4e392af135d228e471858e89df0dcc2d584ef2c8a4c4a279c8e309e6163a379d14b0de63bb244ac17b1ce521b64a38edc8387070cad342b58c0a)) (q (ReplayFast.packedGroup 6 0x10ec58248b395ea110457d487f90fe3fa483781811ef1153e302860d0cf915362a7854d010d1fde0f181e90fee54ac853487b90f641bc43d8fe903063a72453c5790b0217aa413c893104d1bae37591508e271c4c9e4489d913a05dcba8489da02a05f47474893912635d47b34895888210ec5f5489382ee05cc7db487fa73e331a43dc87b202205d476b487b82ee05f47464873877221ec01946d99db63edc0bc907287f30fe436c96528e1f0984387868690db18bc122835690bb3cfc89f484dacf2042a420c07b074520d63968c4c8fe71fcc77948279fda06047be48198a3e132a3f3c4a30fce12fc25d8e9d042e4112409c5d70e2d1fce77684c11d3d1f4e30783fa8ec318b436944a38946504c3e990508ebf1d7c3b047e986720e6a3f3c8c7094612f487082171dd51f4e25d90528f3f0edc1b244cb89964dd23c3c07f26751dd64ef829f13e51d869d4829a8ebf0ab414d47338a52042a397c62f0c5a2bf2367c1cd01611a6e367869b097612f48364091860a45ba047c091011e1d8238bc97f2116425425d90908e2705ec0be8e7c8de7297443f46eb9de605f484646df8292213236ec15d07f91b4e32084452dc506f62d181bc8d9f1a6c8a484bf20dd1b0e25c84148d3745448a584c120e119e631193da8b17519ca5d85ea8b07160c2c54673a0e6454c25e91568c6b06947c34617ae6a3114220843b18b5185631c936a8c2307fc5e445d5a36e1ac4476458b8b16424a1ccc399072e021a2e8c08328790f762f083dc8a87079c2a1458ba30e13048c64587876e121e25c84868b07160c361908e8b0712f425f918287bb179c07383dc8aff10ecab645779e86448412b90b28ae73a840c28f7c88c717842314535897e455a281c49f09422fa227fc0091a221b9c6a841f5854e07d2277c009069a0d1c65644cfa35e5a24130446f81ca140a231c5e70b1d11666298de50206353a22bc5a307e1105e19283210bd5104e2d1824507e307ec1ab43eb87e20faa1fcc3f902f605e476c43f99f6a05f473f43f187e205ec0b9901287e33d940bb8fb487d33f440bd914c87cb053c18e83f108d10ece190958c8757002418582ff1b850d8e0048cb31a7e339c68f8dcb069204421afc2a30e450d76029805107990d6e2d084a107061eca1a2c9c720990bce345846f0d110bae24a8250857319249a09282854312443af426d87564b2495c4251a492492c34441918d4a06420dfd2f323cd06f62cd84c8832319ec3548191037a06440df420d82a20d5a0dec00b08722c84607862f26ba30da0c8c00b08a606440de878915f2285c31791c111d2118c3d88a8f16aa466c0d59283236906f65d189ef0c5a479c2d187b1233606f45cb85bf26e64a0c32691b5166206ac0fac2af14d906f65d191e70f62466c24f87d5177250ec0a881bc837f114c00581bf17d2285c5d184a111e6305a0dfc00b0872479c3d8871523ce1eec359849f170e46b45cb419198b229040c8849f27ea05443d8926128765c6464040758f7201d4a1741bda3562e8c0d8cb9728e2479a0c8cb21179e316452081fb048a127c94893f4824b1254261410d98a605c2079c49f2cd502b66528c9b192e327c0c88ca081530e3c1c48bde813b165491c849c805b16542c1849c8017002c0b3802d013a174c30284d90aea002ca4580ad2446003ca788009007a18342be85850c32186c30984d70152107420c94d31a2a05bc21588930d761b1c1f280f3024a175c1af40ad8cf622fa054c6a12c761aac229894c813b002c0b380a9005a186c2e9800b0c3205b4086809c815300b420e81bc813b0c842c383a301520eca030d3930d1500b6005816700c223642e9806100161aac01682b9064a56ac05680810b56157404e86cc833712ac1cd4197902250aa0c9c71f05dd02d62e98278813705fc3f9891080c319ec016c02d0016018419085d30736472c1b1835b06ba026a030c02d11b200b403085d3001602b635584ad02ce3222030c02d0016174c355865b00c210740a686a10ae61604b8a83e92cb90186005816f005a002c2e986ab02da23640b38060811b079c0f689350362426a030c2f30e5e106425786d3095a03cc1f281250682175c0f58fc51ac63d84060808c805b002c0b3802d031e00b4005819b02de01140b3816d0cf2116422986550cce123c0c98053082e108499c86732402187c131820d054212b40308965126a02b405a84cf0726482c49540b58bae0c3c878920b009e01348644061926a116499c826308420114333819703ea0d0421084170caa018412881bf0d8e09b4aa080b511263fca150d68f103109b6210841706820b54057808915a506fe3cf81bf05d5094670c81771c8106fe0df917283eb24e448e4193805a002c0cd81670e5d00b6005819b02ce1074016893103ea049607983e502e605ec2eb900e805b002c0b6841d05e610640cd816f008a059c33c8667080e104c36983cd01e60f942eb812504c60d1413682a1005a073c063946b032507d66848cfd0bae33ca046c3050119066e00585d3070219e4247843907360d8c1ae91cd0335063e0c78d408337245c06ed2f30d15030e11889f280c70ef48e4400b8ba6002c03184d909ae16142aa86ab11b255d48e5869b09fd02a64fe841f01520e6a031c00b0ba6018cb4e86aa80c7002c46c93850ba61aac32d867f00c6) (q (ReplayFast.packedGroup 6 0x5bc0b384ab10020ecc09f86b70d8a02b4266828707e605dc300409980120b0426b84dd01ae05bc0b381a701b604544bd81b50856302c04c8341095202ccb8f84dd09ae06d4003801b02ee025c69140b380120b0466d8ca70b3a368c3774099885625ec5e5848f07361a9c04c819b000e006c0bb82a701662b5a0cdc0090582336c2ce8da30336332206dc16f02ce0024160857d0b0a135c2ba84dd0bd60db40da80db089d035e003840105fa0c245f1847d02de532402286c101ae036e06d9510815b2f7c05640d7a94a035a13cc4d71326132210bcd7b1ad2085c666419b89ae13644228685109104fe00482ff060e36e2003c13f00120b0413c828f027e09e40b480070322066c190814f08c2005e190800905821614a8b83b300d6005a147c1690b5909e6003813f03360c840c887a30a1e11840a6827900120b042d681630d6a14f213cc007032204fc3d1850f0116066c09f84d909b6001c0c88a6b0cce002401e8d3d1b7a35ec007804f05fe363c0a292eb04c64c7c680817302f23474acd8ccc8337066c09f800905820da40038279051e05a42778b7709b2136c0c88a6b09ae137415a83c709ca10ac0da96e51816261c1f6852689cb057c93f42b582be31a2147c00905820da40c887a30a1e022a0cdc27900122ddc09f84d909b6001c0c88a6b0cce00f426b84dd1a7a36f49158ddf009e363c0a28543036a356209fc16d0b0a18640cd966902de059c003813f032219ec19080090582135c26e86a9036a302c1cd84ab08c2053408c41d79bc234fc6be8dbf1306339a0cdc16f02ce001c09f819106420a3c35189fd0336075a147c16f02ce0c8414781d7094e12d2147d419076504fe00482c10b0a15d4b8a816f02ce2ddc13c84d909b6001c0c88a6b09ae137421581b5181604fc0278dc3271e324c46d413f827e002416094f10cce00f435c871b00360a3c29d8d8b1ade175c6cb413f827e051466c42798cf6001a0ebc60d0c261184287814d0569001e0eb815f000d075e2a781d709ca10042ec800683af09e4a5c400789ca001ca5c411983ae0464463400782da001a06bc4011a7633546858b9501ad001e272800681af20ec06b40078a9e05bca648006889f34dca5289c681b705dca864007910a00245bb86c117b2001c69b8b9501b5001e00482c1000e5394a868c0329b60d24a928d770dae1b2442740078d820c24333800929ca5434601800707a63634a9286f5089d2b4e0298ad2982734f468e81731a01300e6ab84c11aa92fee6ef84bd1bb122ee038806b073904460048ce71baa347c65983d302211766a7485d902ca22ea5f1c009058216142ba894c97bf0024a7b95011a312f66a898c9c96ef003c6768d3695a701440eb497b95a60022360c6c112f522165bb88851a750c260048307061237125e5d4fd2a092e5600482c1187d14ee004803d0d721c6c1478d6f130e48ca272c54f04f314ec13c84e496ef05240a38d2c92f725ec6b74b73809a012c6784b718c465af25adc501127d0d3e103834e892f15f42ba849696ab01c4037855a82772d54696813b19dd2d5609c814519e92cc625e912c8ab3466c8ef44d38c461562060c04f0096030426984c11f8d2c7e0f681df03ca426224bc41d092d22de334828e8e8722dc3a143b987720ffa588c68123d92bd62d395d2892f105c24b49479dba251c83a47e78fce03da569c2ff061236ea550c257069d2a165b8831f07f9268e187830d1345002e005851494bb198c13f4a5791c648bc0db40c3818629c210ec5c1043924164828a6094ab390c87b8207215d292e79590e904ae427251ac1e71a21100e1da8402917f0ed4219439f8cc60e7a303c6030c0e10c23c0cf550f024632288c03900763c3a1ecc0e523d1050e45f851107b1050684286692115036606c8143028124464888b9a832f197c0cb4a33937226fc4e58563136d05068308141028a3c6a4fdc5290a662a824f5c3b707fd271e07493bc914751a40f985ab114527164e28bd5071e307a4e2c38927f926be0fd960c93530e24428499fa2e210247e7466f888219ba45bc43b116d156629496b5246e108a1edc7c10ab21e942b283da9333147c17386ad02152656261866b0702147c5d0402d846200b24bfc6290cdd25e6320862303dd25d6262874b0fc1257e8e18bc48b7b13442de96569283067c804493d8c465ad249cc2e90e8a15c41bf969f244d104617487b908221eda498c5cd2c5524be2e6822a9257188c3178b228417166411881f904150ae626882b89243188c335491d8c5a188c5d248eda33223b49f5491792ea31d2488cc391836158c5a749098c82500a482ca8b15125b2452a42bb83960aea208c5710ea21042479c5ab11e51046208922682270b0408946d18c5e1b42479c2db11d123b6090940891d318ecae948d98a664de2117c33f067a08bc01942158b2e0852434c60d10d1224e95e86870b461322402c5290a111e76329863728c9194632882470f390f0e16d880483c70ce4a8a408d8786023485581e321e5209e413889320e5231e68f81731a051d0e6098445184104063a181008803181430c8401001122fe18c9523113502360f5808c91770024160893c90d3181430d861910d122de60c84411825225644a88b69083020c42046d5974a11045ce40fd81fa1b5245bcbe1088a2fca459c8b3088a) (ReplayFast.packedGroup 6 0x1c8f541e1800e567a0eec00707cd0766003842683af001c98841d3800e1de207fc00701fd06ce00392048353001c2c741a7800e187a0cdc5a30b42280a0c9c1dd29a105be916937482d7188c3168c5a829f0ca427a83850e761cfc1bd4145826604c4013807b018d04fe5298432825b040c9a89475025904ee0be8fa482730a9c1578a6e8233043c13341158b66560c24e40db8c86036a088cfe51fce0d2470940f99bfe3ddc1a48f7281db3d7c1a48dfc81b716c4b5440d790ee423a05bc1ab021502ce19489ae815f2ac41518bd081571a3c1df409986f25ad204bc581067e203428b408ba4be2d32044c089113a3fb40c18ea0811322748394065854e2e3a01ec49104d9006e30784e8802f0c740b54015a93225c2008c3012665003e1ac8878801b168c3c6400983ca0052003c00700120b0426b84d909ba0034037805500ae2d540078d0f1a8625b40d980b6801f003402982ed000e2d54036805700aa011c037807109ba004400784bd002e0d046ae81af003611a41e3818b09fd006e0038b5500ae015400484d709b2355ca0d84e312d9005e007800d002201ac038801b00120b042c280b3002e545c2774017801a01b4035806f00e232e2007c00d000e035c00784070fe90046003800d16aa014c0288d0702f23342007c00716aa015c1d5805305da0154023801b001200f46808d691b7a377c09c81e1056214040c986ae801b006c00380090582025c006836906421ad43fd800f029e557a007c01b001a002416086b5012e0da419085ad000e1e8c234814d02c614f2006c00f001a004404580970036005c3d1400d8022003428f857d0aea003c27785eb0155003e00d8011011605a43d1400d8022025c00d80070012137426d80ed078e1e8c06d83210e0e02646a1800f023600cc04494a9196e0d3405786c70e5201946f094bf083a36041d594d30a620032032c00900ca04e41658d0705621ba46e1409981b60264b5840db812e006c07687a3029e0f1c00880070012137426d80f91a8634dc04c832501b6226c183834716ee07640f98d271a5a3494026811b006602240b48c9d099a0034a068289140103e600d87a3078e002416084d909ba136c07c94f11b9e046c019808902d232dc33a82b105c6370a07cc00f00361e8c0a783c70012026419280db113607640b484bf1b9635946c58cad297e01340a2813f001903b60088097000e4e149cb80db1a8612fc37e8dce8023006c00887a302d2006c04b80110f46053c0768ddf09ae13740da801b00120b04648827881db006c69e800f000e002401e84d709b2155404c832501b635ec2e9889b03b207cc6c78d69028a01340769233264e264c10794eb042d03b600d800905fe0c1c6de81151b8d004600d8d3d001e025c003800907764e149cb840701b603b40438721064236f46e38ddb009e0ac45c28d01027203e402780090036377c185803d0706004438f86af03ce3574a958d5881f3006c6ef8d3d001e13740d780090616006c01e82c11922356416681e7269903b6004801b01b6377c185803d09b2137409a814f029a33946c78d0101da07b4292826304d6074c6b440db800e03e204bc097093e025c26c8613003621a426b80db022220e4a148523188d044600d8007092a20e4626409780120b0400d80970b5a0d0406d94b91a7a374c0078147022a36f408883d319ca528435a81a91825044600d80090dce07ac6bd40978c26006c43480970117006c045409781b6025c00d800709ae374c0048111088a0b243d0883918e90446004801b01b652e469e8dd3022a36f4158804f028e003c185803d1af607ac03487370e620b3c088840727de148c177411181b6002400d80070c2621a4a5c8d3d1ba604546de82b10616013c0078147007a35ec0f580690e620b3c2708c3d260220e441a40978036001c30988692972374c08a80090c1a186404b889507a610cc9088ce481b7036c00d8bfb1a85036e00382fd003652e206bcb5f000e2d5402b805500a6006c26c8ddf1ad236f465e8b5a8167001c26b84d911d6238429188dc8157001c26c84d707c230041638c06812f001c26b84d917c9006e00d800700da01ac038809708d212ac1ce85750afa001c00d8b55012e01b40388469095617ac003806d00e211a421c84d70d5600144b9890b0422239a04bc01b0156025c35380ad80d601c41d140978036025c5af80ad08fa12c2056cad3003502ae00d800716aa05b406d4097800e2d5402b80530c1a186426b84d9179a1fd4a51894b127624fc2918de0803705b4055809700120b042be84d70aea02b42f5816f02ce4eb460580b3078e045400d81d68167025c05693ad02de02ac00482c109ae302c0b385850c3259a42ba857d0bd6001c2568341072e0464088814d22f502b6003860d0afa1a8435540ab800e0bf404b85850c3259a40b7816717c60f1c1b14099800e02aa04bc16d09ae13740da80ad013205bc0b3800700120b04306857d0c32186c30984d70aea18146058097082e17ac24b8801076612a408c4097800e002416085850aea1aac04b97150956472a04bc00b02ce05bc21c8007001202cc253801b012e2b8c5858cb706921dc2059c0070afa0eeca3c84ac815b001c04c94bf001200f430686190c36184c26b84d90c0a0c942aa855b092e07649cb81f303e20bb409d8b73078e)))) (q (q (ReplayFast.packedGroup 6 0x1d943b3873d0f764e2c0bf83c7095623c42d093030706561c3d6875922e505fe203806d00ae014403884610afe24ca08fc093003201b402b805100e205fc4a8849507c2217c21c87ad11e212ac23489330c5a18c401e971312fa0b0408f417f812600640bf924f00ae01441d5849510be41fc2558943123213a42a4937b0c9224fa0bfc0930032493c036805700aa014c03883e101e2123c924817f08d228a432a95a5179a0e9c30e843f04fe1934324887482ff123c02880530b7e0cbc25587db11d605fc1d0426593da123c078409380ae014c0498265050624cc48d8793077a24b421b86630667225cb64886a85070f8421c80190fb60a0c4b1862326ba235c25580f084cb024c13242dd854e497a15cc32d0665099600c80f100a2015c029848f04ca0a0c2558969126e235c20b92e707061f248b986b3081246b2132c06d00ae014402980711236246423084a92ada105c46784092619024e00c806d00ae014403883c70c5a127c42f809312d213a4132893708c215fa132c06d00ae015402983e10caa28a45e695a509e60e9c30e895714ba0ae41ba887121ba09948954093878e01b4012807109520b7404983e102c31e4c234409380e201b41e3846100ae0144029816106cd011e2d596448033015c3e78915008e008400f802300a6024c2e9801911ea0a0c47f849509ea23dc3ed819707c250ac4878907087218fc311928326fa1f149188975024913d624a88a10d52243a141c4a701e10066036805100a601c41e3801908c223dc34c843b10ed00661e3806d00ae01c41f084690a921e4c483801911fd024e48a890b0d56024c14188f481271f6c41b88f70c5e521404988ff0942105446542838c5a127c04981ef11ee18fc3268bcd0506219a1bac05500a2140475d837521c913ce02b805122fe3bec1ba918a89df250c3eb895c89d3015c029806d00e211a421780512ada1396271892d08822462271c4450876252a270c943087624a21efc4af082a196c22981d307be58a452984a70c29052e8c0879f0c2a53049b0899e825b16d4b754097a61e570ca9b8415076e125c0818223131e052c2c18663025a0e6c2f48097241d088e2028b4107fa10b431d822289bb2994533930314bd136e22083ad12fe364435f44d987ce042a021c0430da9133618487ba858f0b1c8e144ada71a0a8c3a091b70f690e162da8329070a0dea10fc4a123461ee43d887bb0e8a466c3599220832702fc2e193a10326087a031cad700c62c3423b8b230492018c586844f892a0de624e814f8f6249848ec836280c70de425384cd00c62b942d084a115e2053c59184b90b7e2b5c15386970f8e1f248cd873d0d6612b4ac3844f2359053e0318ae515e20e0c1bc84a7099a128425784d90ee61ee426191a30872188435389eb26d6122c1cd94c105824d842da8fcf18d6053a26cc4cd095e2c1434f869d00c62b943a285571636135e10a824886f313340318ae509422bec1bc93d70f721ec43dd874523361acc578935d244222cc2578b22899b018c57284a1099a2c8c26b8afb27ae1ee43d887bb0e8a466c359922115e1135e2668b2300c62b9425084a715ae0a9c8ab44cd80c62b9425084cd094e2bc41c191870d4e0e6a266c06315ca2bec9eb87b90e8a1334582865b276a293c9c68af0899b4f5c3dd86b3239e0e3c124c6a70915018e2548ad700c6122c35596870a2a092420a8afb1166127c8c6424995ae018c24586ab099a05442549687160a1654124869d0d3e2bc4003831303ee2bec9af8b15139618ac8df973106620d5c3db82a3158617fc12085f90ea2293c4768411163513362549687160a49d426640638d4e2c8c153806328a249d2031c6a716460a9c25484d728a2018a26bcafb093e0eec4599150899b2bec1898af0895b18843d891a2892f10bc30383b52d9a4d5a00eccab003a33fa238c663133607c2237c0ab05c5118e25d80fc88b3413475f81751ff5113e1da96d4886712bc28a442ba50207348cc85cd23ee080417881c3104604a49f544278c7600cc16b8af484d7180c3e941df83be09ac292441d87ca064441f44178efa3a02207c4c12269100632696de86cf0d9c73483d32ad90fce0c8879487db188c97b43e78a5214845e142098b4646fcadc820887c3014c96841d783ae04ca1eec2db09564d5a16ac545255a54ac395411d876a18ec46682db0b564c24a47811d26ae0c94043841901720b542c48371067607c21dfc5b110090ece21d849106110eae5ea85bf16fe0a9c00689f686432b7c1908bf516fe0db615383698e2a0c543d891ba86430c8456f86a717e22dfc2f2957114ee1ee4352875d17e62f54211851f0a5206ac5f74363892a11c2190cb3b15be18bc5bf938113ed0c7632093f1281e48d2184c7670d661d54a6184c502e649c2180c38f07122f5a17fca4905fb470495188d882c3058404d42ef904e4d5404442ed8c4651ea171c8830de509ee304827a859f4b9c613408f811e1c0a166c64727c500d60aa862d048a1a3401a87b10ade59f2016c5b700590a360f4913705190b2e48b8bb4800f001c58842c9800e295a163c00711450ad600386108563001c5e4428f800e118a144c00707b90a1e003845884f3001c279426d800e182a114c0070451099e003846e842f001c2074211800e28fa0f8c0071065079e003960e83cb) (ReplayFast.packedGroup 6 0x35e1db8a610c721a941dc8a69094e065c06b848302b201c425c82f1057e114c3ca81610582147c47d8a5e87734c1c3ce8a5f075b10e49ae41ef94de0eac53685950d4a29c440388030c5a505424f87b90f6e1eec42381ef0eba1c2c35985f90c92042c53083892de604b4b8984c703d610e42238443031a482ca55879d148a0f2453443ab8d5229ba1d1c3a909a2193c3cd43a1888246421cec389166d045e08b80628733453429a907280ab0154832435d96fa0d9c2ca835d14ea59e456e435d86ba0e645f0435d86ba2fb43528beb06ce59945e983ed06190e661b38bd30b6a0d745f686a517d6188c20385150ba60e2444a839b22924d2c5f38b7d053e2ce40d5851f06a62b721bac2a700190d9e5f486a717da0d7656e836d16f90cce0fd820886372754b648a18861b2e7c1868c4f15ee1a9c62595710f62476418d946114250c6e57b8b9f061a313c3538c4b2ae20a8c546831b189e284c35287b123b21ee43ae8595189a3054b79833316a24e8c5cf43338a3e14a40d58c4886372e7c186c36d15ed0bde38a9722857318a43209756854313044b2426d861a0c448ba414d832205341364287892a188c1ed4147828e4fba04bc4af012d0016002842a823b001408e4281800a109a13fc005077108e600283c2846700142a641f1800a21ca0efc0050731076e0028286832f00143f74015800a00520bfc0050635041e002810682c3001429f413d800a0bda092c00503e1044e002883081eb001441640f1800a208a06bc005103902b600282388137001440b4093800a08ca043c005091101c6002880a80df00141e04033800a00ca036c005010d01ae25e84bb1d35015e29b910e80ab103c8984053a2a613048a6402587121eca011d47724d900862e381a88033164c8d4400580d6001403880190d520e8a00cc019015a1a3c0108113015a0064011894b0c82188c3478937092a4ebc0a884b10135008e0128023015a192c00c813d12c6520c028c62f00c500960108019015a1a3c0894023815a008400c868f02261104056864b000a0e0401184c303be1dbc2b485c1248a4a34049881480471254220801900da001437b806b00e20e8c00c80ad0d1e001402b84b122ee01540784021804202b434780190971008600c84e500da001437b805100a6035a00fc62d093e1b4a00cc05700a60064217806d00e2007c0bf8160803f00140358071074602b400f876f0eda49148cd928300421714140402192ae241c24a91c6803f01ac0028071073a015c0298019085e10e41c0806d0042007c011805100de130c09281db0fb6065c2f4896312ae1af4984852312a90066002806b00e20e8c354827f015a1a3c25b83bd08fa0a8424f8681003209fc07a80ad0d1e12dc0a882b9077a015c02987e502be502a00cc06d00ae007c012805300e211a449687e508e20062150c05100a60fe213fc0ad0d1e03d4a1d84b681370144029809a83bf474c348417f800a01ac0388415073902b60bf86a9015905fe0bf800500d601c40ef898d0746015602b80550bd214620efc17f134200141c0806b00e2077c13f8933073a00142f4817f00ae014c255930912fa166c1418439088225441da87e513360fec42d86630582221c14287aa8507148c321892112ee1e9213fc49f088a130c3b782658d624fda0efc6ab02ff1a9c056413d92c60eb44a5411f82be49d2089c00500d601c4361839c81eb22ec00240f192ae0ba447f40ad815a0012068c1f90b7900f625d8712800b001408980f5007a034435280f112c6243cb95806281e331fc4c2805700a2014c257890f12960e2417491431f8a061477140d181a2001201ec48b0d4a03c425b84a90079044e00280f500da01ac03780710cce1aac4d28c7f00ae0154010801f00460094089813d023e26045ba88e7070612848c491710a02438a08fc6670d56044c63f806d00d601bc03889a519a6047c257817f120e232c250823a82ff188c0bf88e12dfe24fa0bfc05100a614a48a78ef1030a3f4a09ec05100a600f4669801c807b008400f8023004a01440298b7511ce0e0c01e899c8227044c08fc4b30cce1aac010801f1b2a0d72089c35d00aa0144112806d0cce01c435584af08ce12a4035806f134a1a7c63f801f0046080c00385ab00aa01443f3871713f6206a07ac0050d4e0346078803d06b9024e02a8051044900f6010801f0e3900661998932800b0064002889100a6014436c829f0546219cafd880e800b00640028c7f00ae014401e8ee91dde0e2435384ef05d2260201ec05100ae014c20b81790d95001600c8c7f00da015c028809301a255b401e8389000a45cc1508a2912460dd4279403da00e01b402b805300e2250c32d942b08d228a4494862d0d2618c401e8591022625ca068c0190126014402b8053082e0cbc63f8055087204f421787d1127e1254268885f023e250c351894b09c6188c2258643123203d425583210a360e0c3b787a521ca45cc263837501a2077c336411f80ae014c21c842f092a006463f893f09a61a944a5409380a2015c0298417080e024c1c485150f7e45ca049c495075a101c63f805700a2217cb6e87630ea2024c4c0863305d2193c473840b09561382049cc7f00ae014435190072ada10ec220892d130a12ac31988ea80330064049811f04ca014402b8053082e0eb424a92db10be)) (q (ReplayFast.packedGroup 6 0x12ee031863b037a512a1eac1a3076a100c42994592aea0f5403192bd06da2f0a1eacc8d0b36512c031424da73a16846078239894a08e2108c4a70422093c12681968437470c984821b07a912c61c484ca868707e437c8343041512660d2877b0df24de403c851f035602aa01ec01d0d3600f41fc43eda386582c1f640b78a3e148c05b4491834a1c9c38584ce891311142489704830b0edc4f5815f022504ee09d8f6f1d2e061482d4473a0be2cc489740b1816257ea238c1ff2d1911ae18f959481cf01ec073846a86970d2c71e912683935b1ca3581c9102111ae9f38469a98205c2069d2b901a5119e0fd83290f721ec43a296ab23b20dec2b68183053101be5bc8a4327022f42019c03300de28e201fc6890d1617c42f98567007e0a62230c66303cd05060a0905e88bb025c05540238b2a008a22dc17d02ee3a1a226d0fb1d8e05f482b413b99c205e409d4223931e088c01744478916285c4f7856313b510fe26085d72321015e02b9056881f0ab41538b2887cf02fc5cb43a18a3e0f9c05b427b845e12320d9c27b03662dba13dc27b0d4e2daa13dc43f16de1a945b686230742145413d84af16924bdc5b0427b887e2dbc1d085150cb64ed452d84390d4a2db43118b49089a09ecb8943a1887e2dbc3528b6d0ba6111c52d840f276a1b3432d8b690aaa2d6429483a0881f10fc5b786a516da188c2ca8b4925ee2d842578b5906260ee45a98b3f24ea05442648b2f081e2afa223c43f16de1a945b68623041e111c5a492f7107a2d8459f84af16b211041898b5324ea4cacb408b2e888f10fc5b786a516da111c2228b531692113621f8b6f0d4a2db431192f7107a2d8420a8b3e888f083c5a48389017e460c97e8ef4887f16cc2648375165d06ce0d98b2e84f7127c5a941b386da2afa058c6590cfe46640e681ab016209ecb0381b32acd029e0539088828f177c2f181a8826f04dc02580390efd034e2ca832f0b6a108c1c4812d2dba0dec1bb84c3098e07ac0698305028d10c60af81a2885f1edc3e291a68857174c42041e1840208a40f0822a884f0934b4a441f92b23e82010c67f0041014e029907285a341a41688fac882f37ac70381791c3d104698482db0b56498c1b88323083d0d161a284bd14a901ae03587f287ab08e41ea440f83f621b21f6d52b07d90c263dd864508820c22205c1fb02aa47841b182990ece17cc3dd9324881305549fb83fba3c21ec4930836287df188c3e287c30e961ac48d287e084730ce411c845d26390fb628e95490a2d0c6e18d89e487c3429458f912284bb18a412e426d860609b213cc64f0821005e1f78016802b1a0400a41b784f206da1efc45b08ba01b2152c3db054a2b621edc2a7055e02aa1d5c2ad053e2b62154c29f055202aa13dc60304f502be09c80ae859b1b143c24223876a088a10bc27504ee085a10ac3b5086210dc22882f483a7085424c81d3059a05545cd42cd8c6208520e9c21503a64f0211dd2d303f202aa10ac4df00ed00d624c803483a71d9c3dd971680d701ac77584bf1d39025e35384a1012e173c0e9838f059a1a945d891a504761ee40858659042a2e3a166c65b2482074c35282cd06572e645dd83b325ed0b3632d93b506820e6c0e9838f0942173c8d2823b0f721edc3d887bb0216085438892610d662e44263832b08e605440bb8173159203f4166842923322c9a0e9c4a1012e0d041078baf116a22c43529665091622341cd8b971772188c8d287ad2e5e146c3d8844b089a1dbc3d29261098e5cec0c681772e6643d204bc1d30d4a1a9c24583db080e025c1d983aa87b72e941898b988787469425092f281af11048d284a101ad0f06291852917810ee631196fe876718bc311806287572ec49808bba805f530498f813302621fb41ff83fd005e020c5a542158b2e1d7410a87332c0107be2dd961103ee24e204bc1ef012e09ae3528b98812f025c25381ef094216842e786a500c618bc8d1935d0f7210e439e87452b0e155c160810b04d6135a04bc4a703de025c179c6a51761025e1ef80631732025c31783ac83df074c0f79665171d07be0e991a50f721d7439e84a10b42129cac382c103de10e49b5863b012e2eacb0186a7175d07be311935c83a746943dd86b309420d0422084c30d4e223206bc4d50f7502ae0e98a690156035c53881ef14ca11043228a612dee1a9c53641d38756299c0f780ab0cce074c24f84a105e5074e05580d714e207bc53281d30f761acc3538a6d135229821d5c0d714e229140f78a6501561104322846b092a0a1c26e851f075629a49848a6307661a9c3dd85f714d90eae24a84cd2e150bce531935f14bd0afe24a82f283df02ac0f78a6d057e298c24f84450c465c4c53042bf83de29b42ca80ab0c460afc53384950d1a1ee43d8875d23365a9c5388a61092a188c48084d31332108a15fc3b5015607bc5368623057e297c252968714e2298432096a70f8e1f143ae874b2c064db453442bf815607bc53691a509420e3c3dc87b10476466c085865f14c2368453885cb042907be06b86a714e1074e0558623264a269a06bc1d30f861ac406b41d38156368453040d7948a47044d340ab94de1a9453883ab14da07bc05593750f861ac4ab88a448157298c3528a710156195c31c85950b6629849508a670d02074c0d9824d148a18bc06b973d0215) (q (ReplayFast.packedGroup 6 0xf16253858680c316842508060868759fc8f342bf8ed21ef415f416f82de2efa00cc01902150c4e24f849506190c2eb9480c6859b00a40d742c786124fda157c67f01620b1c0d5421d841e5a043bb932b10fd082e0d287270e164de48d783c904c207b4185890c841306844d983c513e107e68198f8302f23aa20d0c313079616640d080632cf22f420d0c2af00c607e42db82310b32470431795bb0f7256dc10486f90e021d742fa86490342082c10e83550bba0d0c16643cb81560c4c1e58ab0862716642e983cf00c655c43dc87b10e8a49848ec80ab03f65184436815106c6060c0bb8a9d19122a2412485b507120efc1bd8313091e0c9ca9d8a90859b55841668540879f0f14118859900c655c43dc875d025a2e621e5c5b306e90926512824918de2ec41ba824918de16fc61043ab854e4a4a124ca250d4e122c2ca824902a22ec40fd886d00c509264a489450492317c24a86a709161654031944b0f721ec43dd87450eba498435980d3184109261d58a9704922ec41e2c5e500c50eae5d885cf18420f1493a809b01262894621848b0af616ac316849f0712318c1d596bd0f222d7400c928118cd0f1619086a709160e3c2508bb1184228942da8329280e119c3dc85fd2dad0efe24580258b2a00921d5c6b1248a479c95e82bf1886318c62f935f024e0c821a8d2450d620afa136cbb9048a2c2a048c9a3012209b48c2433f88b2116c7ef845908b6060c74a42f380fa587a16bc57b250106761de8087033a1212078c0cd1716036c59282d7170e1aa45c486230c8203c40858b7b0b7e0bcc9b985450b362e0a078c0cd171616e40668b8b05ae2e1c3548b890c46190407842f38cc206acb30956b2b0a02aa0cbc24f032d0b5e0668b8b158e18bc2d9859501b62c94ba993730a260c84324814b07b5036e5bd80db158d03c61a8937281b718bc0668b8b0c9a0d4445540cd8d4a2e241798321019a2e0435380db170d0336179832116f603341ae8313067d03365bd86a517120bcc19084410c4619fc1db83ab0cba1a9c5c3851504b65c4c0668b83091e54f431d815926d6069c16b80f087572dec3528b8905e60c842208623164a048c1d583bf005e123c3539713170d0efe353888d07363f321d5c2f30a2a0cfa179c2f30d4a2e221a8c5a313c10bce179833f8d4e2e1a179c62305e62e0497b8b7a85e71a9c5c380cd2aea123c253835d0c5a1a945c484452e262dea135c7b92ae1052e002810a819b0ce40a580cd06ba2e3422e883d0d4a2e92066c5d30fd20ce4446849f177e1ee43dd87450d66130c26391cf088a033425782f2819b0ce48c386a508fe2e645c480cd0709052e2e983390b02052c22e8b7b28f20d420a5c339067e052c5bd42238446125a0a5c5d30fd20ce4446833f094226445c7851504d611ec8c0814b08822e62135d183088209aa19fc33f041e032c2e987e9067222341a880bf095e3bba1a8c7e90672223419f83510642128404b845d017e032c777847b1dd90d4628a87e90672223419e832706a202ac22e86a517120f2c220810b2306570423d8b25005e048c7e643518fd20ce4446833f041e032c05f8eef09063a2c3848e9a866b22ac5cb431d9f9e1fe47df4311892a102a0f0c5c90b4e0782181c66704950ace74c8ed509823b5a13dcdad199e3dac51a8f72846b08d413d914107a23cea13dc3d3079e3d0211ac85d22a102461878311012104a609483bd091a067413d4021a5fa4b64aa9839b00420804340828e80434bf496c9553073612dc10085e7004107ae3bb932b104d062e0f580630c4608d4222849f0566062c56a42b3ae262b220f5c063046a11143118563093e07ac5609713156d07ae031818b83161a9c0f5423580c62ae45658623270228ca0c5c06303160d4455c418b80c608d4417882b1566190434786230756111424f93d52d5e4eec9be87eb284a1f1c3b088a9063a2b542c885a30e020c3c0c583ef132a064c055423580c6190431182a7093e4eec2d18a3283d72b64562856315f904762528415023a4d7a0a4d31707f1023e0a4808f0d4e276a0a4c9df136e0db44e740db892a188c3228441099a5ad2047c9d3071216d42ca85d302921ee439e87450eba04b421181eb136e5cac4ec80db095e0ef4b4b839b13a23724250938d011e47420a4c9b70c5e5cac2fb91a313b2123c4e8968701b7275c28a85d301b6275425389b713a618bc1c48149043606cc44987b90eba108c29986a513b905264e989d70736274425083b90296277206dc31313a5025624a96b50f721d743a28595071251fc3cc85fb2c4d01a63a5875d0ae2168c0fd83570b62190c29483bf2b024f3c06d961b0cd6218411a823705660254236830302920cd403443ad8c760fb2155c7e125f108be1558b8a81a3169406840ff81fe54d40d341a382a25afa09cc58d0b020cfc19e968d01e208bc1e281a680a30f540d1813900a2068c1d6969d18710eb68d187b90e7a12842d0958705820eb41fe43d58272068c25083d523461ee43d887bb0e8a466c3599221173212ee1b6806287ab068c028413987aa1ec48cd81a3076a12ec46692752d0e05443d891d923361ee43bd806309962e645e893d52506497c09c8b33021615440d544cb848a0a6499681fb054e290a25dcbdd17120b74b4e8c1087ab068c25d840307aa0b6c50091c100c5) (ReplayFast.packedGroup 6 0x59e202ec245009e129c02d86a50916188c2e7805d24ea0ce402c82af02a2224c0de845710da1ee451d8a0b0ade07ba02ec4410c464eaca2587b90f6e1d143a587c10a3e06ac02e8a3b1416155c4ff405da756512c3d891d9048a0edc00d845728c205440bb811300c218ec02e40938d4a122c3118c1f094e2ebc12280b906420e6c4e284a106b6452c0bb8092817349d40a8809388ae288a02dc04f00b62c841e287fd15a9016e02d8c6d06da2eba02dc62f009e0f140a8805b179e104c520405b8c5e0db4325833513dd013e00d8af9009e31641b68ba2809f006c57c862f0d4a31041dd8c1726ba0d9c5d18245043a2a3c2e78a172382115c02d81510b56024a00dc0fb009e127c05c8b2106be2abc01a8c81048a18b407f875f148207ec99287b70f62476414c815102ee0404607887d2876006c63681cd2c7246d2080c0b9093e18b499287b901f6013c1af8aaf0522322c080957f236a1344b818c368203122c222806081ff03ec027849f0172091431684ed148103ee3c480b9809e2f3c35580b9053603ec0fa89ef179e127c31693250f721ec43bd919b250646d4abf87d9035503ee0d88bce8173013c5e7806d975a4f52027c04f088a02e403680fb15de0d0c58540fb893e18b401a82450d121ec48ec8a2d03f60fb4a30406d80da02e42b1829b088a127c31683bd095e59c4644932b01f62a1c9ae969714f903ee1af82a324ba2bba05cc06d088a18b405c8b97095e0ef49ae969701e102e65dc8343172d01b61e3866707761114036829b0cba02e49da86cd22a603ec0558b9703d6595207dc445093e18b41e382a3152a2a1c553834d0752090413c8688817301b414d83c70cce0eec222849f01fe03ec05c876f098613142048c5d138a12a451191510b4607ec0bb886d160503ee32e849f01f503fe036829b0cba0f1c33383bb093e2ebc07dc0b901c71914222874f0ede117c26184c5024205e41c0817b10fe0acc8a8827d013e11f408440b9893e0992036c49f0ac62ebc9a982650e9d014eae09199039a57342e68052806b055401a82450ace159414c87252bb501764ff8c0111ca01d202dc92718a201d450b4059a612470c0f981af00da0b6c02c805b067212ac1fe81d507be02e4086405980b201b402e858100b5017616d805d075901b602c806d23864c240f980e30aba1aac32c85cb0759038e98482db064612ac414406da60e0164984851f00da042c56a8baf13de2e5c39a879680db08e4983810f00b24c2428f91c3033e01b42d181fb01c62c0c5858b1915de13442dd8797065e1e2a071c5a3021e470c0cf862f048a1c3a036c9c91476282c511862f048a0984386879680bb12ac2324059876a016202dc4ab0821016631d85ab23864c2416d84ab07ba07cc192840308a611540ea806d0cbe02e41b8858906760cdc09280fe80a74d84018860912de574a027c6a5091501360b286dc804f263c1e640098cc60e7c21b82f10201000e320864b0491000602680e30006073c0658029019201f40e886cd25fa4cac05382750eee000421c804f0982014c84082cd0815000e0ce80090002038c026800300b2031c07280272bf6073409480a700b61164153815512cd016e2608fec80b3000c02680e304ee002420380272bf607341318001087250d402f805d009e02f4015809f02520164aa78459054e244c4c58967065e16ec0aa837f201640b43a0874706c10166027842d1c9a44ac1da804f2212083c071952b242242ec2368f488013013400181cd038a038c13b8263009e530402c802b013e0bec4b5800880b3038c013804d0006073402780c700fe01ec17c93e7203a05dc8404027809a000c0e6804f228e098c0008439286a009c015954f09e254ac1464027800210e4aa980528007038c4c78001000604ac041808100f64c5c063802700b2063c13340598982029a013c20f286a0b341a7400381c6263c026820f000250d40138103018e039405384c12a560d3a000c04d01c6013c000826304ea016402d800308420c5cae687768007013c7a4912b009e0134001805d1a62095c233405b81f6085c0d68dc080b3038c026800104ee09d4a1a805900b6017c02e804f1bae45dc72b847b298248440ec83c703ba0fdc8b4850d231911ee0268001226a098c001805d1ea234c412b952b218511b602c805b00be081c5504001809a50d4071800100ba013c0e7820f08da303488a8e5708f6176c861447baa560132236d1091c9a1c0c1038467aa5642ea0ecc4211bae0762026c04d2092119c02790dd01c64bf43bb90e5084213048734467809a412486d8467033b038c98b972700f649f49f381670339119e0bb8ff6801340748958f49001242ea22dc15511710a3602c805b21f644848a98e452166456c6da82070cd20a32205c0e3084203ac2c1805503b20fdc2058505258e095c26090c288b30134027810b0a162302205c3db10b10d3e02c805b00be389482b92c7069e40e21f7c1bd0d190fb63d887bb23b21acc9bf829887ab188c9c043358b460cd211dc9f315b208ec5e243a3ac72042a1a3c49517790c761a3831c869b2a545538a8707462a3a1a3c7cb069a0d1c70543d18246279a1e7c0452b36033a1d7c15510d9093e1d7970904150806253836502be121a0e1d1f72b9a4a040e6824f0402070a1e5c9f106d2018a1e4c07110f9))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0a147c0ef061a189c22283f481df0cac227859512c230a42da8389051e127c077830d00c6512c1a9851f261231d403a8a2e851f1654345828f0f62476451781fb00c651840bb886c855f125415742f995624abc5e8414587661a22051c827028a0222050c0a32b2202840fa42f18c82191c59a42e587661a3216ac2630ea50b3e2bb92c702ee22e215bc40507fa22fc15b9298859b1c4c49242c7871636aa15ec4b5056b0ad436c42b380ae11f425140a3814656420a6c67b029a002c0c884b92a4e0acc5568db512ca0fa40bd841e856712e415982b58eb615ca0a6c00b032212e4413818f02990ace25c86d8856316c42948022855f0fec24e42a9a82a279214ec2c114110a6e3168bbf0e9a4f1a09cc63b027108a60e682d723321bc41788609045204920f0c8e32a5609e208ec5d3023900260f080088523563c004428f8ba60efa117c5d3045d0a362e9846a8163174c0584147828e0022144c5d308210a0e16a80088503139c004427b8502002213cd26b001109de2e9960684eb174c1ec426d8ba62712132cba10011095e4ca800883c7078c00441438ba6050a119c233001109364538008848f174c3f44239856a0022116c2b1001108762e98786843754540044217a44a00220fac28f001107ce2c5800883bf077c00441ef85120022062c5d3018907962e9959483bb174c1d241d98ba630d20eac29d00110746a088008839f57cc004409b813600220e2d641001106ee0f280088363174c9ad41af8ba615720d6c54500110676354800882ff17a400441658bc200220a7c5c9001105262e28008827f16a400441338b4e0022095c6a7001104a61cb8008824f17ac004411f892a1f5208ec4eb08d50466231887e82273bb494d9086821b127c186410992a6251a07fca4b037605f44c440db826204cc03d88d4819b0e241bd40b98c4e122202ec4950811016e31d83dc80b312ac10d404f8472047200dc28509b5005e00b82e48013016c004805900ba2f3c3d8815524c2006c24d973b186d006e02d8bcf132e006c0278a4100ea2c8202cc009092a006c0668ba3021203c402c80ff0172036c3dc877b001204343528b97091627bc3e685ef016e02aa086c01b019a2e8c08480ff0172036c3db870b05361a9424589ef00e62b52084c01b174602e406d87b90e8a11749c68b9681b7006c5d18009257a1a2c24d80fe819b002424a800902aa00fe0a7803e8173166c2d080db0199016e004805b021202e49508b968213002400d8477174503fe5e0805901e103ee9ab92cb091e046205cc0b90379036e02c8bc081ab1254163404f8036316460780591915002607f810901b649d40a8811301f6122c311804f001203545d78247053e4a4a06ac009024603ec245844101fe042406d84a504c6013c93a925b01aa3f54116814881ab03fc08480db082a047c02780fb0012098c93a925b09161104091869f0d3a016400d80d51f660a7c1548bc113de2b54007863481ab098c92d8341010a08b49ec91b1262e007425f8f711cde36b414f82a901aa0f040859367178e36c49b0813504f5036e07d848b0c46002408684a101b64e044ff410d81fe042407d839b009e002413184a7005e044c24586230d1a1eec359810d175e271414f914a821b110409184c3021a223208fc0fb0d55044e9d5810900b206f2086c29f1f69042607d801b0916188c004826317464e0422340fb8d4a03ec5e7800927aa1f0c3588ad5238227ba07dc1090012098c3af80fb009e0f140a8933701f60424086824d0f061ef4a258b20821b002408482630ebe03ec027945107890426004801b021903ee07d80090f62466c9ea86a51901013e07f8009009e006c084810d98b24f5415687c31746175450b410980120ef413181090caa18e4229867d021a129c1b28615131e04fa086c0090212114c1de84a5023e0d92084c6ab009f013c080c4a72d39013e00d8ba3095e196c9da8a8f0d4a013c0a895af15f2140c1af404f8916006c5d184af0cb64ed4547876b0f061ef48d2965b06cd002602780ff00120a6c253969d0d56129c1de821108a6057c1b2405b86da0a9c452805a80130a6c00d8af91746002400d84af06da3162004c01b17462be41de96972d1e0d9c2d080090202054409480cb011104062d082450c5e006c080801b2bf6305c2568a8e8013006c57c8663077a209ca138151021257ec352939700110426122862f003604061d58c5881ff2c2c5dc80fb0f624764136862f184e256c00d830d145a518403a845718e605dc02c835b17f1013e0278b6301fe2c2c62e8bb901f61ec48ec81012d4a2a6a080cb0b0c5e122c07d87b70e961f0428f87b90e8a110400d830d035631e41418c7300b22fe42ab8c2681ff31743528c8101f61ec48cd82ce81f7006c18692bd024e31cc02c8bf8809f013c14d40b980b24eaa049d19903562edc367831929820af202ecb212382290202dc00d1391013e02d86a50916013c02e8b0315de11041dc8ad515c649d402c815116262724312973116320a8c0588a4c80bb016c027809300b61a9424584410cba013c253805d172e0ee45c39275082a01640ac8bc10c4a042c2e580b101564cac1f389ef178e0694757815f2a5a05fa02ec05b0d4a122c311804f00ba02e407d93ab2cf103ee54383b914f902e6122927500b2054422b89b1037a) (ReplayFast.packedGroup 6 0x3bc02e8595064a1edc3d8874b24c247640818a1d06c6279a081c441043221ec26480d702ce00343759309286d017608185990d4a0c943d891d901de029408e81090306017457f410982061a941d980a517524bdc5c741038b321a9419287b70e961d441d980ef023a1914220821910f60b3406b815102ce048400686eb24e2103418983a70bfe4db422b8bb4814b1a9408e968301de042408b8067067e1134214816702be040c34f86ad02b602944478111168218ec0cb850882131a94b4180ef0212188c4f492f713c50426352968301de042402e89c30bca26b2084c6a52d060bec077865b0cfe173c9da9499044a54acb8684c90a66042421481db0d5a07c40aa8a0714560e2415841f1a02e3a440be8fee822f16640f885cf293208ac11281f72a56045c10483af0d4a5a0c07782090c52047417e819b25ee5c345c942098d4a0ecc10492f715910826352968300ba03ba08bd52b0b321a94b4180ef04122bb456783b3066216d41c482fb157a008cb8681cd022d0826352968301de04741048097001a066c17e805b17690826352968301de04740c187830f7a28520c1d3ff03063a8c74b86691d3907c611885992d061a9408e820901560c943d891d900ba0bec5418a4903e24ffc02d835b0019060ea30818326dd07c617f8a9883cb0ff44f59361035f0c7c31d81e48107020c04081ae833703bc17d8a150c460c4c3d8926102824bdc5c684452782054443d4197822e13642f289fa8303187413e41418626188c1868b91088a5c4a088c6a501de044417d84450156188c0a0411181de0bec085831310110266077831305f602645c78309172100f600686232eaa1eec35987b124c21ee4380849b071e124c97b96db098e05dc0ba845d26e2278a00ec01d007a0e3c08040f9829a145412540ed81da04440cb818101f103b607e819b03e205dc07641f185a20d24703419b82f605cc4574197a0d2387c1a4906c830b18dc3ca411b83e2046c13f40578702015a0a0c30d012a2e3209cc49f1435048e2ca923d2ade0922080c4ab001900fe0aa8495007d03c623b854a819711843ef819681630ed431d868102ae05643ef827a80a7014c05840a982f64212017c51f05210036078800d005e032c09c86810152304457395710bca1ec454091d914064e8c9b782fd168a0544602812302020a2a054c0f1019600345018ae703f604e42ca800d0c5e55c443693810f621eec0a88b4523b21acc1089461051605dc05484c6827300345fe8c7d06f1032e0ce800d01962ff434088ef01e230443118139093e0a2c0a08ae7048a280c0cd91c108ae01d4b3c8151180a2a04080d53d02020f120a0c00d1822188c0a080f082730034608862301962ff4078813902832d149c08a02827300346088ae71406048e00686230d121eec35987b123b20d7c54082450d0223bc0fd936f09da05440bb83ed044e11041ae8075064254f460281018cc604e2065c00d01e20c44501409383da5472017c0f1005e0554157812a805f00bc078809302562b840658b3d0c5e4e044fc40cb8d4a0c0414780ef15c217941588a79027a2fda049c02f064212cc09585152aae0c048c186a5088203ba017c0f102560384065835d094e555c08083210a2a00bc091844122920a8c0498a7304b629ec31d818481270404190812b0a2a129c070809305622f6c0c2825b0c762ffa091c6a507660c845ee80630b6a0914ab885e50f721ec453f874523b2024c5008c0908ae5184174818306f900be28a8321005e1a940918b43156a2cdc22085b522923f341a9817b0a3e0502091c29f02463ec2065c62d01c204ac24f8bbf0f761acc8e783210cb60ef435284af276a5a3c15097132aae032c2228eef017e29fa150c0e102562efc3dd86b3239e0c8432d84af276a16540788adb2cf229ca0f4c5950729003607882a703d203c41b4819d0b6600344dd41e981e20da403193f10f8617544dd403b827e0dba01bc037012207a201bc03b006e38aa0f4c1e90d7247bca55871b05be22dc14dce4f040e42f2123c583048e1212136c03900761444791817d1cbd0476005824a81d34a0c08582a705ba4fc461840e38bae0e04150843f21210386070965b01d20edc0718479090204ac28a83890d4a1d0c43f887b29821fc2074c6a507020384254887d02c60dcc9b0833906de04ac28a811d10260aca071c0e1070204ac28a84a90b050386095838f01c2123c352891f05360e74074865d02560e3c1c4893d0f6e1d2c35886db17b6172c36694790866038c136429b81c204ac352891f1116158c074c4a70469038609580e90c5e5a74095838f0712165446488c501c208d444582452ae259e43dc87b70f62523414d829f073a1a94049891f13ea01a45ed429b8256222cab887b123b2518450f4235871e0d72070c3c72d3a04ac4458515071e09b41ae843b07522efc24f862d1ba21edc14d87490ca2043c1eb82c1046a0e3c1ce865d177e1ac424f888b01c257ec35280e3123d0cae3a5866e864b0ecc3434319aba22e9a113c445093e1312086ca37021a1eca09ec5cb039a02c409e822685f70c5c077862305f60c3418c872d07e90c6617d8317061a03bc60e843d0966127c366880918490c5e14782fb81de05542ca862325ee0c441ca8a04851f03bc1868563051e2d1c222849f1012309457685e5000a)) (q (ReplayFast.packedGroup 6 0x479c00c803f1436013c51840a3801609141b680970122512c3dc87b101461d7404c80bd03ee5264112892f042e54ac51e842307121484158851f0992568452140a380161ee43d8874524c2476404c836303ee15ac2b78a31019a08b204cc00b24c247641b18299034628c204bc00b012218bc00684a10b42087c4f9868d0f721d1404b8099259e15ac2dd974d147a07343ba4099813205f41ad4099894218bc2d0868d0f624764996817506b5025e0058091001a18bc10f89f3001a128431785a10d1a1ee43a28383044a02f4967856b2e9a21b40bb87b280e3461c0b380a68033002c3178683003227cc3ba932314625afc0a89363052a06f43c180590f7a479c50d4019801601f4047809106da4ecc3e387c30eba1ac417589e92d7e05640ab80710b2a0e2421182a90a3e016436181c900321322038c00b2d7e055c0ac84a9047201c404384b9266a127c4f2816105a6106402681e28123002c507836d13c5020e0058a0e80fb01f4041800b0c5e0b8c048800d0942468c39187b923fa2e6a048c00b141e002c17180bf012212dc76d932b019201ec1774091801602fcb5f84a902a24cac76c89f3017e170c18a92af0dc61d042b284bf06f5020e005807d136901fe14982950ad60544a1d800d06b605d4967407d86da02ac03e808f001618bc9ea87c30d62468c00687c90dca1f143a582ad06da27a44f196bf095202fc0a8932b1db6061c76c84b9097a127c4bf914513ca114c4f8407d811e4f54034c3510f8501760d281fb0b3e09143dc87b70df2093c39c4045807a021a015c00b005500f600584b8806f47043dc877b09322194085402f8016092a015c3b701f20802004c63b0d0204cc004802b0b1a07fca9e973900e100ae005814f076e1a040d48279067a071c0928071078900a69f4921925d9008e0cf802e803b12849d391a48017002c095401589420bb2008d45d0019002e35280150cfe0074005842b25fa566c13380e504ea555c05a85cf06460c2c06386ad104e00ac01480110d3a12cc0c083c8801700740118015286a002c01e84b300ba01a4995800b003a008c01e84b300ba1a6c00a943500d2120c98b807b2aee02640af80d900fa01fc240809f02a211cc25187f70d3a1a7c022867f041e025c1fe83ff26c206dc31d80c1010606c43d78717012200dc26c866904420a7c3d4409981523f3204bc20f01b211cc3fb80bd0b2a0c943dc87b10e8a476404b800d06e61b8402382c906d60b8431e80c50f5e03046c28717012200dca55936f0741025e25083850e864602034c46901f9017600a848f02ce129c25480fd001a16543bb8097064a1ecc06e87b1058622cc029d1d927fd00f600a858303d6059cafd80a28047002c1c080e107120e3c259800d0b0612ac04c401d8016005405e968301de165419283b30f721d143ae801d004616d497b8389259e108cb01837d0562003428f82e700b61ab463840238b2a0c943d891d90f6e1ee41d980ef00462bb45c888fd11f2281c9d196a5048a2d1c5418069027a3092011c03f007a278c564805b05fa2e4a00ec00b2d06165419287bb0d661ec493087b70e920ecc077831702820c4c01e92f713c62b245c682fd088a4be494b93c10172467c5c9838102ee0b0419385ab129a454200ac6a5002a147c029968301de008c0a88595064a1ee43ae8423003a0c5c0a081e91719007602996830046314c6f2815f02ce0054352811d076a020c1fe8a8511e6050c901821d2b52234c00e4023802a014c352811d01125a0c0cd83cd084a10a402e800d071e03bc01e851f0b2a0c943dc875d0846008c576405d8d4a0474255805d02d2020a011c0150a3e165435283250f721d7421187b123b204740299683033603bc01185b7014a123c25587b3001a555c01e870908ba4dbc50340a58112014c1e68429084a1a9408e968303360054041816900ba0034aab84a102250176352811d00b6087414688d306e5014e00a851f0d4a047402980ad01c2017443d88b30e8616d41a9405d80ba02b402980150d4a04740a8816702be058c24180a501ae55dc166813b058e010c16188b304aa09642ca83f081af040c13b405380a602b6259805d80ba0222052c015001a0e3c250811307f2039c0ee408387fa06bc1ff405d802a1a9436682b501064f9a029c0150d4a0474b4184a700a6057c0f24053876e129c1e6953b24ea530419e8a84802b00542cc805d01c2029435283250f621eec8ec86b300a6473c06b81a100c6173ca4c822b044a16340cc80ad174a025c25383b72a7a00341e4816305a60dc2056d3ff26de131c0a8848f0159035e052805d002a014c35280e1023a110443d82cd02c6496c9f3865d010210ac4b5829b0565014e2cc86a5064a1ee43a280e104920ac40298acd02160bf435695ef17560b9c9b0952b09f22e3c10985ab0019014e07086a504920ac42cc83250f6247643dc8701076604740c1938116022aec0298aeb2cea291a00ac05d01c2029435285950766005412489e713820ac42f28a21135606ac497808f03ee0cc200ac0a500ba165435283250f761acc1d980e1023a473c06b8063143227c412284a7076e179412389b30d3e08ac00a81f70419035e2ca86a5064a1eec35987b70e96038408e84410432214406b887b059a1324247800d02c64f9c081c42b008d017605286a5023a) (q (ReplayFast.packedGroup 6 0xf6a030c02f022a01840b741158b66092c08a821f049e0db41ba89be849f16cc1258115043e093c91e87c30d62165415491c11595093e5ce837514210456006802f022a018603083da822b128408a424b84861654017819107b60454289848f0c421a6c1f983811031091e2ca92a1048e4f443e186b108ee55c45644247848611dc055424380c200ba11dc109035e4e040814237821206bc9d18102845f4c24060422d8b2a59e4151810327c2044201ac035233a04f2063c0c7018259e406b422b834a21340874189809601240c4422780ea0312112c49f01510886250800c823718e4255811a8017002c3974139801604e210fc00b0d85087600582f08433002c18c421380160be2106c00b0579076600581d88413002c1174205801608ea100c00b078901be005806e83e3002c15241d38016074a0f5c00b08dd07a600596be83cb002c17140af801602ba0f1c00b125505ae005816a83bb002c48840c38016030a0edc00b1209073600586168393002c3ba41c7801631f20e2c00b048501de00580768373002c4b341b7801627ca0d9c00b16ad06c60058664835f002c56241a580162aaa0d1c00b1049068600588208337002c5d941978016308a0c3c00b160d060e005894e8303002c619417980162a2a0bac00b173505a60058ab082b7002c646414d801630e20a5c00b17a1050e0058c828283002c25a413d8016294209dc00b166904ae0058bbc824f002c4604125801622f2091c00b161d04860058a9e823b002c630411780162d9a089c00b185504460058af2821f002c58e410980162b62081c00b139903f60058a4281f7002c4da40ef801628c2072c00b144d03860058a3c81af002c5e240cd80163192064c00b185d031e0058aa4818b002c63b40c180162c5a05ec00b190d02e60058c5a816b002c57e40ad8016286a054c00b174d029e0058c1a8147002c62a409780162a4a045d3d50115024625088810cf20a9c5644061833a01842ca80370122025c1538477138626f44df802b096218e432a845310ad025e01b8061137102460b782a7137101862d983750b2a00dc030810b250619243e387c511be1d143ae87110c4217cc5648423025a147c11b882b01222acc0a6920c8123002c085852d0a560e2432484590b66199c1568091238a0f8c13782710a025c72048c00b0a3e1164085843901221404174826f0dbe1e5444c40918216142c1be81b9017a0892030c5b306ea173432980610f8e1f143e187c90e8a1d7438886b10d6646fc56486210bda17cc1c484230a3e06acaf3936703720b9c1be8ab3055a09cc0bc97070cf901862d9837527aa48f45598005159900de31780910b4601841b695bf23821edc3d8919b2506042c04b848f093e128424a800d0132067446f923d0bf200dc5948b2d00b20edc31c8491036502668e087b123364a0c08587b90ef6029405185b3000a048a04bc36d23821ec48cd928302161ee43bd862f0b4656fc04b8099014602965938da11665028e0d581c50a3e4de42a98da117250266941810b12f216cc09180051665025e1b691c10f62466c941810b0f721d743a2862f0b4656fc0ce8843022a16cc04b8037806e0014abf8baa812f2c9c59580250712108c0be837d0a3e0b9ca354061801602442d1862f23821ec48ec80971736244c1889381048a115c9ff8c2b169e0544b5f800d094201843d9838f033a30e42228075183600246174097801602448e087b123b218bc04b800d01320c449c0824503f6115c9ff946102a25afc5b3896701460fb40128439033a320c220844518c201d4186805b18ed028e0058967091e127c189807518ee0b6c47984712bae50d43ff40998016025c006809123821edc3a587b90ef6168c31780a3091e127c1a38ba72d7e0edc361805902b2055c5e293790a3e072408580992c9a124431c8bd08147002c04b800d012247043dd86b30f721dec2d180a3004a1ecc262813f070210e4132819d0a3e2f449bc8441088a2f145d9805b174d028e0058097001a02448e087b90b461eec35987b70e961dec31780a301ba5c4c1c0814f033a04fc0938bd10a3e25fc12b9379166a190c5e281c50215028e0058097001a02448e087b90f761acc3bd84390982028c8d78bc5014a2e9c22291cf17a22ecc0ce86550c6e16d442b8352814b002c25582db00b212dc8b640a3801610e48e087b124c21edc3a5870b0f721dec2d1862f0582028c0528ba709560ff40878261033e06944af40a580160b048e087b70e1618bc22283d317a209840ce819f034a16d41a982c51789028e00584390bfe4b6c5de96bf0952028c25c86c302be1e045d340a3801612a434082430482198c1de87dd0de2042c04c8bc5109601645e88445174d0266005825310ca06745e84097801602448e087b90b461ec48ec92610f6e1d2c39e877b0c5e12841c191d126ba0d6cac3843927fe0b0404b8bd1077211145d98303174e028c04c85ff0bf2090c977866d177a02dc0048bc48147002c0a782850cd22cd49bc8bc508e204cc47440998016168c3f180fb0c762f1204bc32923821ee42d1875d0e8a1ec40ce82130b6a0d4c93382e70a3e0814498960d021502460058097012202644f982eb003227a405187b123364b9c941814b13cd028e317889323ce01644f240998016025c1b682450146159c0de80990f62) (ReplayFast.packedGroup 6 0x11c01586230052002c2b0805b1b422b22005c001005618a402380290ac21904005937b00ae279402d93d101e20154055405b8f8648c4358800d005e0fba02bc047005600a432095bd086a02ac2dc810b0002002c02ac14f0385011e24a804700521284189800d005e2b3c17b8b08808f011c2508313005e0032023c02b0c5200a4320836d037a22ac5c84029805204ac0dc8123008e071c24f831301de00bc11391c0808f00a4095812306be00dc0904029800200ac3118495007e0494093802901521e8442a8445252e1dbc3d284c30702074c06b81d10216190c1a187e08053000401f84950056002c0ce8109036e05143dc877b0052003401780d726f202dc05585ef02e900a6000819d092a002c0a287b90ef61edc01f81b702120f1c093802b0cc61b440a9802901ae18ec141810b01a200dc0554029892a00a42ff862326f21f8c105866907221dc2015c001033a018c011802b06da2eea015c001033a018c011836d000212540ce82511731008e000819d028600fc0a5400b805600d40058022806b00040ce81170256050c1ea80ee804700fc0008495001a06740a5813b024a049c0db821d0c46168c34687b70f621eec385874b24c21acc01180a9005e035c039810880470004311849525d211141559296801700040ce802b094200d4023814b234a1ec493092ef076217fc09d851b0f4a002c01187a10151008e000819d029646943db8023036d002e000819d031a0e4400540478002067418896db2e5a03f201ac1170256050c5b880ee804700043858623024e0f1c084820b04ba56d401180d6805700040ce83b3005600d4016802f001a468c3d8919b27aa1c54052402d837a011c23b92a1005a0ab45934047800206f40ce83b3059656fc17b8b2c808b468c0068039805e224a01ac001033a0c342078477123a2ca420085a3063500ae000819d00560a9c15688ad2cbe2cb2015c001005618b41e38313033a00d40368b650c82111433c942526fa164412b402b975a0f6c9ea802a806b21543e1811e805f0004255805b26120b6c22a817f2bea08ca016c069023d00ae000819d023e2d944848a58804b00f4b4b401d80b228ba005c26309420074263814b0eda22b42ac40058cc2129c04382bb261d00060308005001600440008025012a0322012c061000200140058011012a0094add8082804b0014030800b0022000404a8110802318ac31780c080030184000800b2922068c0d0802f000a199c24a83ef0f721ec43dd87450eba498435980d302f1002e002800100c2002c07d81030c5e0254041400b805e018401280050002165400585470f3a10e424a868b057e03743dc86fb071e1cf40068035260e067c03c8096801700e4012800100c2002c09e8097034a00ac135400b8072018401280050b6e08c4008800b092a011411a802c808b00bc31b8005092a07044a08332802308c42db8005092a00b404e838f002100e6030800500020424055862f012a05d2015c1fb000a165426885b10056595c080402b8b621344002859503f65b5cb2b832705120032012c3c700c200ac0124035805e18dc002955d09f60a74006402b80c22efc3d891d9000a000401a4025807206da002c061005600940028102804b0004030800b2e8a1ee43808039004a08b409e403980c2002cba287b90eba1be4000802f018608940558205005a01e41aa863712820822012c06100165d143d891d9000216549ff96a5012e127c012816e805700e400080610056048409585e5024500ae0178211094e10c40154039800201840f280390212040c09e85d50dfe08b201cc00100c207942ca862f2e8a1ee43d8875d23b20014a3080c3025a05ba002c00100c203ec2f281b6800300040308037021200fc0914001805e00040c880610b2a011434580390f721d7401b81110846001428f810f030a1484060404580020184017848f094200340f48431048500e603085950d161ec48ec8236800301842ca804500e20e3c006809f0d161edc3d8874923b2039c005800103d212a40a8816304960dcc02382c107ae01da000c39301f200bc333814101d6015c053816702da038c28286710cee00e4413808900aa03640eb800105a9039e07c802f005612ac053409f80e20e2402280f900c200bc247809f0056029e0a08582813f127c0534071808a03e4038848f007a160a038c04500c2165401780e7013e00ac0a08070808b01842ca802f0702011400684a10d161ec4930919b23b2039c38c809f0f6600ac0ec824f0245039e34587b123b203940cd818727fe1eca04fc68b0f761acc3d891d9239e091c3d94045870203e40308595005e0114073814102aa08344138673013e314c08d83131bc60432073c38101f20184017802b0952002cba287b10f764764359803d2d2e56bc043860f02a2109c1258673239e0862022c02f01ce12a4b238657084e0112073d4c1070203e4030859502820554073867302ee0b643c74177862604343ab81772051055624784ab0d161ecc3d887bb23b21acc12391cf033604740aa824a849f4ffc077424b81ca066c9b78186846f00dc11b4247815a02a49ff80b48487127c01b80b482df04440ba967902f1045605a80a906be025a030c061048e16cc08a93750f861ac40b7957106ea270a0b7c11526ea1f0c358824700c255c456741158486)))) (q (q (ReplayFast.packedGroup 6 0x4de4b2691af0a3e08ac16080330396073a00bc1fd027a4dbc07d4013800206741d991a3107a0d6c3d880ab027a014c07d40118026188c0088017003e02d41538aca803f00040f8849f088a0064153811102064d748f381fb001a1edc3dd83ed027e1d2c35985f904ad00665648109120626e200bc0010022004c311800b077a067401b83db002a127c222801702ea02ac9ae80bf001a21f4254969726563bcc5c283f8802f127c01b83db054609148f383ed03f603ea00ac097054602a2008c011002a00dc00b80970152045495785a30271005e00a80370022002c24f8017048a0c5439191e70e8205e43d891d900fd005e0098445093e005401b80110c46002c1de817501564d7405f800d10fa12a49958ed8802b0044009862300160ef405a8109022211149ae800d10fa054407981028023004c311800700160ef49f886410f8a1f0c3e4874b0d621acc37291a3001a21f40a88189002a46ac131801110562b2c24f805a802b004c9f887c90dca002c1de86230f861ac48d1800d10fa05440c48011006e0db48e080ab13ca00049f887c30d6247048d187c50e961d243e387010c82127c00f8041088a22a422487eb03261f82009c001033a018c01b80af002602ac1b68168802700040ce8063002a4f4400987c2802b00040ce814b0172127c1af40138002067403186b1062a47041e5814a800f000400580130032129c013800d002e001c23a8087242a088c0ff84392a32085c8fb959b042a0934010863f0a3e168400a8050804300040ce815d07ca1bb200bc00100160064a9e833d0af2004c013814f002e07cc2c6800d094e0ef410b9435004205c44c780ec802f000400c800b2a7a16342bc8013004e129c1de863b042e09e4a1a80212a5605c427e898f07d6107408c400780020064009814f001605640ab8017026609ec0ff8006802f000400584830d02004c0ac8019033a00c422a8db102ae106c0138017020e07fc0fa81472a32114400684a7029e083c008821705e6003ca1a8cbb1112023412f834b063a057c461804b264d00c6000800b0906004c0a78681007207fc0d48133001e00c201cc0010032002c0ac815704f606d4018c15f0002006400584a70026009c0ac8031041e004415b87af24fa01ec09a85d1079e4c5c03584a30d360124993817d0abd00c605d815d00f649f415b40278002129c1de887d06725a5c11c815902ae0f240b082d30832013410d4019800206740c580370027000400583bd0d02067401d816502fe0284013818b007221f42549697025206ec0ac81eb2e42080c0cc8031039e0bd40098019008e019c0fc820702c6105a023c001002206749088b8507c203fc437889f01b209b40b1834529a100e601c80278002002c340803b0142129c02381ef009e009c0b8404f800200ec0058681008e174400684a7014249f425083f8808f00040058681007602841de887d02b205940dd8203033205fc0e7803109e2004c0178359068207ac2538011126a06540b1815f03be033c136813508aa1adc35d86c50e0a09a411e823f068a03da01dc00100160ef402384a703d6013c006803b10f9013e000819d09421684172914b0f620e0c8cd81db27a205ba023c04f007300341108001033a062c0f58039008e01f43e185a50d620b92027c00100160ef443e84a900770ce40b1803a80434b64010848c808f00040ce93f1011500e6000819d02d600e403781dd088a4d7201cc0a9015a4e040d94029800206740b591e7237e02b2008c0290022112c02a80470f4a1ac48db800b077a013c43e81510072015c28391e7015900e6008844b00aa011c3d286b1009e188c01c405580aa013c01480110c46017c0858059014600bc07080bd021e01d48df4059805201540c083870022112c24f81be80ab000400583bd009e21f40ab8159029206ec02a81ad01ea06640e740558002002c027865f005200442258623077a015402b8149037607dc43e8151033a18f40de81e704820d5a02bc225015205d41c381be80ab0004027800b029206ec0fb83bd10fa0544b4b80290022188c01781bd0d0e1ee43d8877b23b2015406b81b7021214e49bc4055a3420a5c14c886d035e07c412086f0809f0044225800d071a0f0a023c6430a5e2482008c001033a00a40a68387008e003400880b9093e110c0df401180020674014814b00be0f1c01780fd0022056c0de806300ea1a1a023c001005206742d08063006e02bc10940298002011c014819d06da00dc05595bd13e1011e0008641089600a41b680372b6602ac1ed869105721f143a589210a3e14bc08581d513c500ae2d0809080530004005802b005206740318623008e1f0c35891a5001a016444940478002067403193d51b422ada015c001005206740c54029800206740058063089600a401584a1001a49d40278151008e0cb456440478c461904b458c8f0f8614e48db86b10992141c568402b800200a40ce80630c82112c311802b2d1616fc64783870f8e0c143a283770aca22aa015c49f15d100a6000819d00c61904225862300520c3c335874b085d00a6000819d00c61904b71400b80ae00ac01480550016011c32082a70d2a1f0c3588623264a270a02dc445246a218c04984c480af00a41b6805580162b3c02b89e88017011c0148561005619049bd800b13ca168c9508b8c8017) (ReplayFast.packedGroup 5 0x3a415380051721003e0008007033a000c004800f0f8636840328694801f004400380090d624694006821f06a2001c5d4836d15fd00260008019001e00540ce83b3000e0924a42800326e6002400b8001002a001c0ce801107660064001806326e6170419283c7136602ac40f80751545005e0008015001606741d980070032000c03188ab04c6005c04c8a0c8013000400a85b90b82002c008819d02665c340d68aa9001231ea00cc001002a00440ce83b3000e0924a4285a10b46003400e81bc801f000400a800b002206741d980070492521400193730b5e170400b80ab1776002400740178002067425d8015800200440ce8063029609140f18007004608040a8845701f9004600080110626128424f800d002e089409c80b5005207ec2d1886d0f6205448ec809b002a518200bc001033a001c008849f0766000c00b91bf0b461ec4455919b0d2a0a9c5c640178022127c4df836d13c90046000819d028a00040ce83b30022002c00387b90f6e1ec43dd877b0e96466c35984c30702005c001869525060f6c153810b03a206ac16b851f04ae154a00bc00100221eec35984c50986037c3d891d90f6e1d2c3a88749033a0ecc0058247002e00649e395e507ae1e9c9d88281060e07b40bd8173026e4cb412a83a2803300040ce806302964ffc07e4017800e066c0c393ff01c900460008007033a00444594013800206740318623000e2b34a428ace80230004003819d0021002e003803d001500460e6836d0085002e0008011038a06740f1800b02be059c0a8800700de08ec92d82b5002607248df84570f6e04ec195819a80270004003819d0ce60e642bb808503c22342008c00b02a20cb4000819d0766002c003925b0006004404785a311562c9a008c0072b7e0ab42d183d11f6d002e0008007104e04bc00596e102621fb40828089031e020406d81e1002200b40008007033a04cc31d84f7034e06b40d84011800206740f1823b006a116c0008007033a052c09d819b003604aa005c001033a062c0038827025e022409880db01020784167400780020674003801300c600dc05780110016007c00b81bd0f62084c8cd871524be2e62009c001033a0ecc0058011094e001c1de8681003e06f4009814f08e200dc0138087001a08a425091a3005600643d88111021e02cc08140138016001c008801f037a004c00b87b1233605bc1ed93f0803f000425383bd0d0218ec05880ca802f00040ce83b30089004e000819d0766004c4408da1001a1f0c01786b11125004e000819d0766002c1de8013001a21f419c802f02a205640ab81bd1126031c3dc87b10ef6476400b8109036e)) (q (ReplayFast.packedGroup 3 0xb049b5863b001d002e00180070016066c01f811c801f033403a80e4801700140018009001600341dc93030225002e00080090c8a1104008819d0006078c1e3800b037204ac07791c10f6e01743a580c528ba2482005c0d5001100160008011033a000c0f18009000e061c08883b9001a087c09182872902147c2cd822e80070004008819d0766003ca428009000e000c3e287c30e961ac43e091a50a3e0034984821f000a002c1b685d51385002e0008007002200240ce83b3001e521400187c30d624694006821f002647044f440058012002c15383db016e2ed2001c001000e00f4008819d000600240058da10d2a) (q (ReplayFast.packedGroup 1 0x16840028001077200dc0b740018002000c00480070022002c1db8025001a46943dc873d0b4212842538005033a078c1e381830336065c9ae95870872) (ReplayFast.packedGroup 0 0xc00480070022002c1db8025001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33799 : (runProg 6 (evenMask 217) (s33799,get4 s33799 0) p33799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h47 h48 h62 h64 h78 h94 h96 h103 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s33799 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4190 u90 90),(R Z7338 u88 88),(R u1 Z8 1)⟩,⟨(R u117 Z1065 117),(R Z5135 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2186,Z5694,Z2186,Z2186⟩,⟨(R (R u57 Z2929 57) u61 61),Z6750,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z171 68),Z4365,(R (R Z7471 u47 47) u80 80),(R u68 Z171 68)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5257,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2334,Z5834,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6914 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4530 u103 103),(R Z7663 u88 88),(R u65 Z422 65)⟩,⟨(R u4 Z1825 4),(R Z5385 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,Z6218,Z2623,Z2623⟩,⟨Z3540,(R Z7042 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z717 15),Z4696,Z7833,(R u15 Z717 15)⟩,⟨Z2030,(R Z5524 u93 93),Z2030,Z2030⟩,⟨(R u117 Z2744 117),(R Z6486 u88 88),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3787,(R Z7204 u92 92),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4249,(R Z7385 u47 47),(R u65 Z25 65)⟩,⟨Z1167,(R Z5160 u86 86),Z1167,Z1167⟩,⟨Z2224,(R Z5722 u103 103),Z2224,Z2224⟩,⟨Z2946,(R Z6785 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z213 65),(R Z4392 u93 93),(R Z7508 u88 88),(R u65 Z213 65)⟩,⟨Z1566,Z5298,Z1566,Z1566⟩,⟨(R u62 (R u48 Z2362 48) 62),Z5978,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨(R Z3263 u95 95),(R (R Z6943 u47 47) u80 80),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z493,Z4570,(R (R (R Z7702 u47 47) u92 92) u95 95),Z493⟩,⟨(R u68 Z1862 68),(R Z5414 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2667,(R Z6284 u47 47),Z2667,Z2667⟩,⟨Z3593,(R Z7084 u92 92),Z3593,Z3593⟩⟩,⟨⟨Z875,Z4728,Z875,Z875⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5546 u93 93),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6581 u95 95),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3854,(R (R Z7235 u47 47) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4282 u90 90),(R Z7416 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1235,(R Z5189 u86 86),Z1235,Z1235⟩,⟨(R u48 Z2248 48),Z5757,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3000 57),(R Z6850 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z304,(R Z4419 u93 93),Z7555,Z304⟩,⟨Z1712,(R Z5323 u90 90),Z1712,Z1712⟩,⟨(R u48 Z2472 48),(R Z6054 u88 88),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3359,(R Z6975 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z560 4),Z4606,(R Z7772 u95 95),(R u4 Z560 4)⟩,⟨Z1924,Z5450,Z1924,Z1924⟩,⟨Z2690,(R (R Z6340 u47 47) u80 80),Z2690,Z2690⟩,⟨Z3682,(R Z7141 u95 95),Z3682,Z3682⟩⟩,⟨⟨Z941,(R (R Z5079 u86 86) u90 90),Z941,Z941⟩,⟨(R u121 Z2125 121),(R Z5573 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2821 53),(R Z6644 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3881,(R Z7269 u47 47),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4322,(R (R Z7439 u80 80) u92 92),(R u4 Z151 4)⟩,⟨(R Z1313 u30 30),(R (R Z5224 u93 93) u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2290 u112 112),Z5795,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u121 Z3040 121),(R Z6889 u88 88),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4496,Z7618,(R u4 Z353 4)⟩,⟨Z1762,(R Z5355 u90 90),Z1762,Z1762⟩,⟨Z2574,Z6146,Z2574,Z2574⟩,⟨Z3428,(R Z7013 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z685 78),Z4639,Z7803,(R u78 Z685 78)⟩,⟨Z1963,Z5482,Z1963,Z1963⟩,⟨(R u53 Z2721 53),(R Z6414 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3735,Z7182,Z3735,Z3735⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5103 u86 86) u93 93),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2163,Z5663,Z2163,Z2163⟩,⟨(R u128 Z2893 128),(R Z6702 u47 47),(R u128 Z2893 128),(R u128 Z2893 128)⟩,⟨(R Z4143 u86 86),(R (R Z7296 u80 80) u92 92),(R Z4143 u86 86),(R Z4143 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4200 u93 93),(R Z7348 u92 92),(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),(R (R Z5142 u86 86) u103 103),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2198,Z5699,Z2198,Z2198⟩,⟨(R u121 Z2934 121),Z6756,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z175,(R Z4373 u93 93),(R (R Z7476 u47 47) u80 80),Z175⟩,⟨Z1410,(R Z5265 u103 103),Z1410,Z1410⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R Z6923 u95 95),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4538 u103 103),(R (R Z7670 u47 47) u88 88),(R u65 Z430 65)⟩,⟨(R u4 Z1833 4),(R Z5391 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2637,Z6228,Z2637,Z2637⟩,⟨Z3550,Z7051,Z3550,Z3550⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4706,Z7838,(R (R u15 Z731 15) u47 47)⟩,⟨(R u48 Z2038 48),(R Z5529 u93 93),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2749 117),(R Z6506 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3801,Z7211,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4254 u90 90),(R Z7392 u47 47),(R u65 Z29 65)⟩,⟨(R Z1178 u88 88),(R Z5166 u86 86),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2233,(R Z5729 u103 103),Z2233,Z2233⟩,⟨(R u57 Z2950 57),Z6798,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z225,(R Z4401 u93 93),(R Z7518 u92 92),Z225⟩,⟨(R u15 Z1570 15),Z5304,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u78 Z2383 78),Z5998,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z6950 u95 95),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨Z535,Z4576,(R Z7712 u92 92),Z535⟩,⟨(R u53 Z1874 53),(R Z5421 u93 93),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2671,(R (R Z6302 u80 80) u88 88),Z2671,Z2671⟩,⟨Z3620,(R (R Z7107 u88 88) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z887,(R Z5063 u86 86),Z887,Z887⟩,⟨(R u57 Z2086 57),(R Z5551 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2782 117),(R Z6594 u95 95),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3861,(R Z7244 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4295 u90 90),(R (R Z7420 u47 47) u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1253 57),(R Z5200 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2258,Z5763,Z2258,Z2258⟩,⟨(R u57 Z3010 57),Z6859,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4471 u103 103),(R Z7571 u88 88),(R (R Z332 u79 79) u103 103)⟩,⟨Z1729,(R (R (R Z5329 u90 90) u93 93) u103 103),Z1729,Z1729⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),Z6078,(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3376,(R Z6980 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z566 4),Z4611,(R Z7782 u95 95),(R u4 Z566 4)⟩,⟨Z1937,(R Z5458 u103 103),Z1937,Z1937⟩,⟨Z2697,(R Z6354 u88 88),Z2697,Z2697⟩,⟨Z3703,(R Z7155 u47 47),Z3703,Z3703⟩⟩,⟨⟨Z956,(R (R Z5084 u86 86) u90 90),Z956,Z956⟩,⟨Z2138,(R Z5578 u93 93),Z2138,Z2138⟩,⟨(R u117 Z2836 117),(R Z6661 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3885,Z7274,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4330,(R (R Z7453 u80 80) u95 95),(R u4 Z158 4)⟩,⟨Z1347,(R Z5229 u93 93),Z1347,Z1347⟩,⟨(R Z2294 u112 112),Z5810,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3072,(R Z6898 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z4502,(R (R (R Z7634 u88 88) u92 92) u95 95),(R (R Z384 u80 80) u88 88)⟩,⟨Z1782,(R (R Z5363 u90 90) u103 103),Z1782,Z1782⟩,⟨Z2585,(R Z6160 u47 47),Z2585,Z2585⟩,⟨Z3489,(R Z7019 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4648,(R Z7809 u47 47),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1971,Z5494,Z1971,Z1971⟩,⟨(R u53 Z2728 53),Z6434,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3741,Z7186,Z3741,Z3741⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5107 u86 86) u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2173,Z5668,Z2173,Z2173⟩,⟨(R u128 Z2902 128),(R Z6719 u88 88),(R u128 Z2902 128),(R u128 Z2902 128)⟩,⟨(R Z4152 u86 86),(R Z7302 u80 80),(R Z4152 u86 86),(R Z4152 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4214,(R Z7365 u95 95),(R u1 Z16 1)⟩,⟨Z1130,(R Z5148 u86 86),Z1130,Z1130⟩,⟨(R Z2215 u47 47),Z5706,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2938 121),Z6762,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4380 u93 93) u103 103),(R Z7481 u80 80),(R u1 Z182 1)⟩,⟨Z1459,Z5274,Z1459,Z1459⟩,⟨(R u48 Z2349 48),Z5865,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6930,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4550 u103 103),(R Z7676 u88 88),(R Z461 u14 14)⟩,⟨(R u4 Z1838 4),(R Z5403 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2649,(R Z6250 u92 92),Z2649,Z2649⟩,⟨Z3575,(R (R Z7070 u80 80) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),Z4711,(R Z7846 u47 47),(R u1 Z814 1)⟩,⟨(R u48 Z2045 48),(R (R Z5534 u93 93) u103 103),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2753,(R (R Z6521 u47 47) u92 92),Z2753,Z2753⟩,⟨Z3827,Z7221,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4266 u90 90),(R (R Z7400 u80 80) u92 92),(R u65 Z33 65)⟩,⟨Z1186,(R Z5171 u86 86),Z1186,Z1186⟩,⟨Z2238,(R Z5744 u103 103),Z2238,Z2238⟩,⟨(R u57 Z2954 57),(R (R Z6820 u88 88) u95 95),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z251,(R Z4405 u93 93),(R Z7535 u95 95),Z251⟩,⟨(R u1 Z1663 1),Z5311,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6014,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3331,Z6955,Z3331,Z3331⟩⟩,⟨⟨(R Z544 u79 79),Z4587,(R (R Z7720 u47 47) u92 92),(R Z544 u79 79)⟩,⟨(R u53 Z1887 53),(R Z5427 u93 93),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2675,(R (R Z6316 u80 80) u95 95),Z2675,Z2675⟩,⟨Z3641,(R Z7114 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R Z913 u86 86),(R Z5069 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u57 Z2102 57),(R Z5556 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),Z6614,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3873,(R Z7259 u95 95),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4301 u90 90),(R (R Z7428 u80 80) u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5207 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2270,Z5775,Z2270,Z2270⟩,⟨(R u57 Z3015 57),(R Z6871 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4478,(R Z7584 u92 92),(R u4 Z339 4)⟩,⟨Z1738,(R (R Z5334 u90 90) u93 93),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6094,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,(R Z6990 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z599,Z4620,(R Z7787 u95 95),Z599⟩,⟨Z1946,Z5465,Z1946,Z1946⟩,⟨Z2706,Z6374,Z2706,Z2706⟩,⟨Z3719,(R Z7164 u47 47),Z3719,Z3719⟩⟩,⟨⟨Z966,(R Z5090 u86 86),Z966,Z966⟩,⟨Z2149,(R Z5585 u93 93),Z2149,Z2149⟩,⟨(R Z2857 u103 103),Z6673,(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3938,(R Z7280 u47 47),Z3938,Z3938⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4340,(R (R Z7457 u80 80) u95 95),(R u68 Z163 68)⟩,⟨Z1364,(R Z5234 u93 93),Z1364,Z1364⟩,⟨(R (R Z2318 u47 47) u61 61),Z5823,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R u128 Z3083 128),Z6903,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u1 Z395 1),Z4512,(R (R (R Z7640 u47 47) u88 88) u92 92),(R u1 Z395 1)⟩,⟨Z1805,(R (R Z5370 u90 90) u103 103),Z1805,Z1805⟩,⟨Z2602,Z6182,Z2602,Z2602⟩,⟨Z3498,Z7025,Z3498,Z3498⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4679,Z7819,(R (R u78 Z700 78) u80 80)⟩,⟨Z1975,Z5499,Z1975,Z1975⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6458 u88 88) u95 95),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3760,(R (R Z7193 u80 80) u95 95),Z3760,Z3760⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5112 u86 86) u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2177,Z5676,Z2177,Z2177⟩,⟨(R u57 Z2917 57),Z6731,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z4166 u86 86),(R Z7311 u95 95),(R Z4166 u86 86),(R Z4166 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4238,Z7375,(R u65 Z21 65)⟩,⟨Z1137,(R Z5154 u86 86),Z1137,Z1137⟩,⟨Z2220,(R Z5714 u103 103),Z2220,Z2220⟩,⟨(R u121 Z2942 121),Z6773,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4385 u93 93),Z7499,(R u65 Z206 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5286,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 Z2354 62),Z5962,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z6937 u80 80) u95 95),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z470,Z4556,(R (R Z7685 u47 47) u88 88),Z470⟩,⟨(R u68 Z1854 68),(R Z5408 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2662,Z6270,Z2662,Z2662⟩,⟨Z3585,(R Z7076 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z849 65),Z4720,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2072,(R (R Z5539 u93 93) u103 103),Z2072,Z2072⟩,⟨(R u53 Z2757 53),(R Z6570 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3833,(R (R Z7229 u88 88) u95 95),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4274 u90 90),(R (R Z7408 u47 47) u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1203 u32 32),(R Z5182 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,(R Z5751 u103 103),Z2242,Z2242⟩,⟨(R u121 Z2975 121),(R Z6831 u92 92),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4410 u93 93),Z7546,(R u78 Z269 78)⟩,⟨(R u65 Z1692 65),(R Z5317 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6030,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3352,Z6967,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z551 4),Z4598,(R Z7728 u92 92),(R u4 Z551 4)⟩,⟨(R u117 Z1905 117),Z5444,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2680,(R Z6328 u80 80),Z2680,Z2680⟩,⟨Z3670,(R Z7126 u92 92),Z3670,Z3670⟩⟩,⟨⟨Z917,(R (R (R Z5074 u86 86) u90 90) u93 93),Z917,Z917⟩,⟨(R u121 Z2117 121),(R Z5562 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2817 53),Z6630,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3877,(R Z7263 u95 95),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4311 u90 90),(R (R Z7432 u80 80) u88 88),(R u4 Z144 4)⟩,⟨Z1304,Z5214,Z1304,Z1304⟩,⟨Z2278,Z5785,Z2278,Z2278⟩,⟨(R u121 Z3036 121),(R Z6878 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4490,(R Z7601 u95 95),(R u4 Z346 4)⟩,⟨Z1749,(R (R Z5339 u90 90) u93 93),Z1749,Z1749⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6126 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,(R Z7005 u95 95),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z634 78),Z4634,(R Z7792 u95 95),(R u78 Z634 78)⟩,⟨Z1951,Z5475,Z1951,Z1951⟩,⟨Z2715,Z6386,Z2715,Z2715⟩,⟨Z3729,(R Z7173 u80 80),Z3729,Z3729⟩⟩,⟨⟨Z970,(R Z5094 u86 86),Z970,Z970⟩,⟨Z2158,(R Z5657 u103 103),Z2158,Z2158⟩,⟨(R Z2880 u64 64),Z6682,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨(R (R Z4133 u86 86) u93 93),(R Z7287 u47 47),(R (R Z4133 u86 86) u93 93),(R (R Z4133 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4354,(R Z7462 u80 80),(R u68 Z167 68)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5250,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2322,Z5828,Z2322,Z2322⟩,⟨(R u128 Z3090 128),Z6910,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4521 u103 103),(R (R Z7656 u88 88) u95 95),(R u1 Z405 1)⟩,⟨(R Z1816 u103 103),(R Z5378 u90 90),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2609,Z6206,Z2609,Z2609⟩,⟨Z3531,Z7032,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z710 15),Z4690,Z7825,(R u15 Z710 15)⟩,⟨Z2000,Z5507,Z2000,Z2000⟩,⟨(R u117 Z2740 117),(R Z6474 u88 88),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3778,(R Z7197 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5130 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2182,Z5683,Z2182,Z2182⟩,⟨(R u57 Z2922 57),Z6744,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4175 u86 86),(R (R Z7332 u88 88) u92 92),(R Z4175 u86 86),(R Z4175 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4197 u93 93),(R Z7339 u88 88),(R u1 Z9 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5137 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2187,Z5695,Z2187,Z2187⟩,⟨(R u121 Z2930 121),(R Z6752 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z172 68),Z4366,(R Z7472 u80 80),(R u68 Z172 68)⟩,⟨(R Z1393 u95 95),(R Z5260 u103 103),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2336,Z5836,Z2336,Z2336⟩,⟨(R u62 Z3175 62),Z6915,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4532 u103 103),(R Z7665 u88 88),(R u65 Z424 65)⟩,⟨(R u4 Z1827 4),(R Z5386 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,(R Z6222 u47 47),Z2634,Z2634⟩,⟨Z3546,(R Z7044 u95 95),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z719 15),Z4698,(R Z7834 u47 47),(R u15 Z719 15)⟩,⟨(R u48 Z2032 48),(R Z5526 u93 93),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2745 117),(R (R Z6498 u92 92) u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3789,(R Z7206 u95 95),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4250,Z7386,(R u65 Z26 65)⟩,⟨Z1174,(R Z5161 u86 86),Z1174,Z1174⟩,⟨Z2225,(R Z5724 u103 103),Z2225,Z2225⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6787 u80 80),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4397 u93 93),(R Z7510 u88 88),(R u65 Z214 65)⟩,⟨(R u15 Z1567 15),Z5300,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u62 Z2365 62),(R Z5982 u88 88),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u128 Z3295 128),(R Z6944 u80 80),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4572,(R (R Z7703 u92 92) u95 95),(R u15 Z512 15)⟩,⟨(R u68 Z1863 68),(R Z5416 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2668,Z6286,Z2668,Z2668⟩,⟨Z3595,(R Z7086 u95 95),Z3595,Z3595⟩⟩,⟨⟨Z879,(R (R Z5057 u86 86) u90 90),Z879,Z879⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5547 u93 93),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6582 u95 95),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3858,(R Z7236 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4290 u90 90),(R Z7417 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1239 57),(R Z5191 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2253 48),Z5758,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u57 Z3001 57),(R Z6851 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z310,(R Z4420 u93 93),(R Z7558 u47 47),Z310⟩,⟨Z1715,(R Z5324 u90 90),Z1715,Z1715⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6070,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3372,(R Z6976 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z561 4),Z4608,(R Z7776 u95 95),(R u4 Z561 4)⟩,⟨Z1928,Z5451,Z1928,Z1928⟩,⟨Z2692,(R Z6342 u80 80),Z2692,Z2692⟩,⟨Z3683,(R (R Z7142 u47 47) u95 95),Z3683,Z3683⟩⟩,⟨⟨Z945,(R (R Z5080 u86 86) u90 90),Z945,Z945⟩,⟨(R u121 Z2126 121),(R Z5574 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2822 53),Z6646,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3882,Z7270,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4324,(R (R Z7440 u80 80) u92 92),(R u4 Z154 4)⟩,⟨Z1341,(R Z5225 u93 93),Z1341,Z1341⟩,⟨(R Z2291 u112 112),Z5804,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨(R u121 Z3041 121),(R Z6892 u95 95),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4498,Z7619,(R u68 Z361 68)⟩,⟨Z1763,(R Z5359 u90 90),Z1763,Z1763⟩,⟨Z2576,Z6150,Z2576,Z2576⟩,⟨Z3462,Z7016,Z3462,Z3462⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4640,Z7804,(R u94 (R u78 Z686 78) 94)⟩,⟨Z1964,Z5484,Z1964,Z1964⟩,⟨(R u53 Z2722 53),Z6418,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3737,Z7183,Z3737,Z3737⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5104 u86 86) u93 93) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2164,Z5664,Z2164,Z2164⟩,⟨(R u128 Z2896 128),(R Z6704 u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩,⟨(R (R Z4146 u86 86) u103 103),(R (R Z7298 u80 80) u95 95),(R (R Z4146 u86 86) u103 103),(R (R Z4146 u86 86) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4206,(R (R Z7350 u47 47) u92 92),(R u1 Z13 1)⟩,⟨(R Z1100 u30 30),(R (R Z5144 u86 86) u103 103),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2210 u47 47),Z5701,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2935 121),Z6758,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4374 u93 93),(R Z7477 u80 80),(R u1 Z176 1)⟩,⟨(R Z1415 u32 32),(R Z5267 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2346,Z5859,Z2346,Z2346⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z6926,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4540 u103 103),(R Z7673 u88 88),(R u65 Z431 65)⟩,⟨(R u4 Z1834 4),(R Z5393 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,(R Z6234 u80 80),Z2639,Z2639⟩,⟨Z3566,Z7062,Z3566,Z3566⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4707,(R Z7840 u47 47),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u48 Z2039 48),(R Z5531 u93 93),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u117 Z2750 117),(R Z6510 u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3803,(R Z7212 u47 47),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4257 u90 90) u93 93),Z7393,(R u65 Z30 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5167 u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2235,(R Z5731 u103 103),Z2235,Z2235⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6800,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z228,(R Z4402 u93 93),(R Z7520 u92 92),Z228⟩,⟨Z1571,Z5306,Z1571,Z1571⟩,⟨(R u78 Z2392 78),Z6002,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨(R u128 (R (R Z3311 u112 112) u126 126) 128),Z6952,(R u128 (R (R Z3311 u112 112) u126 126) 128),(R u128 (R (R Z3311 u112 112) u126 126) 128)⟩⟩,⟨⟨(R Z540 u79 79),Z4578,(R (R Z7715 u47 47) u92 92),(R Z540 u79 79)⟩,⟨(R u53 Z1879 53),(R Z5422 u93 93),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2672,(R (R Z6304 u80 80) u88 88),Z2672,Z2672⟩,⟨Z3633,(R (R Z7109 u88 88) u95 95),Z3633,Z3633⟩⟩,⟨⟨Z888,(R Z5064 u86 86),Z888,Z888⟩,⟨(R u57 Z2089 57),(R Z5553 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2785 117),Z6602,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3862,(R Z7246 u92 92),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4296 u90 90),(R (R (R Z7423 u80 80) u88 88) u92 92),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1254 57),(R Z5202 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2259 48),Z5764,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3011 57),(R Z6860 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4472 u103 103),(R Z7574 u88 88),(R (R Z333 u79 79) u103 103)⟩,⟨Z1734,(R (R Z5330 u90 90) u93 93),Z1734,Z1734⟩,⟨(R (R u48 Z2480 48) u64 64),Z6082,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3378,(R (R Z6983 u92 92) u95 95),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z574 68),Z4612,(R Z7783 u95 95),(R u68 Z574 68)⟩,⟨Z1939,(R Z5460 u103 103),Z1939,Z1939⟩,⟨Z2703,(R Z6358 u92 92),Z2703,Z2703⟩,⟨Z3710,Z7159,Z3710,Z3710⟩⟩,⟨⟨Z958,(R (R Z5085 u86 86) u90 90),Z958,Z958⟩,⟨Z2140,(R Z5580 u93 93),Z2140,Z2140⟩,⟨(R u117 Z2843 117),(R Z6662 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3907,(R Z7275 u47 47),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4332,(R (R Z7454 u80 80) u95 95),(R u68 Z160 68)⟩,⟨Z1349,(R Z5230 u93 93),Z1349,Z1349⟩,⟨Z2295,Z5811,Z2295,Z2295⟩,⟨(R Z3073 u64 64),Z6899,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z387,Z4504,(R (R Z7635 u88 88) u92 92),Z387⟩,⟨Z1787,(R (R Z5364 u90 90) u103 103),Z1787,Z1787⟩,⟨Z2598,Z6162,Z2598,Z2598⟩,⟨Z3491,Z7022,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z696 78),Z4674,Z7810,(R u78 Z696 78)⟩,⟨Z1972,Z5495,Z1972,Z1972⟩,⟨(R u53 Z2729 53),(R Z6440 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3756,(R Z7188 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5109 u86 86) u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2174,Z5669,Z2174,Z2174⟩,⟨(R Z2908 u88 88),(R Z6722 u95 95),(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨(R Z4154 u86 86),(R Z7303 u80 80),(R Z4154 u86 86),(R Z4154 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4218,(R Z7366 u95 95),(R u1 Z17 1)⟩,⟨Z1132,(R Z5149 u86 86),Z1132,Z1132⟩,⟨Z2216,(R Z5708 u103 103),Z2216,Z2216⟩,⟨(R u121 Z2939 121),(R Z6764 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4381 u93 93),(R (R Z7483 u47 47) u80 80),(R u1 Z186 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5276,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u48 Z2350 48),Z5867,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6932 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4551 u103 103),(R Z7678 u88 88),(R Z462 u14 14)⟩,⟨(R u68 Z1848 68),(R Z5404 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2658,(R Z6258 u95 95),Z2658,Z2658⟩,⟨Z3581,(R (R Z7071 u80 80) u92 92),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z840 65),Z4717,(R Z7849 u47 47),(R u65 Z840 65)⟩,⟨(R u48 Z2047 48),(R (R Z5536 u93 93) u103 103),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u53 Z2754 53),(R (R Z6522 u47 47) u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3828,Z7223,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4268 u90 90),(R (R Z7402 u80 80) u95 95),(R u65 Z34 65)⟩,⟨Z1189,(R Z5178 u86 86),Z1189,Z1189⟩,⟨Z2239,(R Z5746 u103 103),Z2239,Z2239⟩,⟨(R u57 Z2955 57),(R Z6821 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4406 u93 93),(R (R Z7536 u47 47) u95 95),(R Z253 u14 14)⟩,⟨(R u1 Z1672 1),(R (R Z5313 u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6018 u47 47),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3337,Z6957,Z3337,Z3337⟩⟩,⟨⟨(R Z545 u79 79),Z4588,(R Z7721 u92 92),(R Z545 u79 79)⟩,⟨(R u53 Z1888 53),(R Z5428 u93 93),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2677,(R Z6318 u80 80),Z2677,Z2677⟩,⟨Z3642,(R Z7116 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R Z914 u90 90),(R Z5070 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2105,(R Z5558 u93 93),Z2105,Z2105⟩,⟨(R u53 Z2808 53),(R Z6618 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3874,(R Z7260 u95 95),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4302 u90 90),(R (R Z7429 u80 80) u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1290,(R Z5208 u93 93),Z1290,Z1290⟩,⟨Z2271,Z5778,Z2271,Z2271⟩,⟨(R u121 Z3027 121),Z6872,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4480,(R Z7586 u92 92),(R u4 Z340 4)⟩,⟨Z1743,(R (R Z5335 u90 90) u93 93),Z1743,Z1743⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6106,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3413,(R Z7002 u95 95),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z612 15),Z4626,(R (R Z7788 u47 47) u95 95),(R u15 Z612 15)⟩,⟨Z1948,Z5467,Z1948,Z1948⟩,⟨Z2707,Z6377,Z2707,Z2707⟩,⟨Z3721,Z7165,Z3721,Z3721⟩⟩,⟨⟨Z967,(R (R Z5091 u86 86) u103 103),Z967,Z967⟩,⟨Z2151,(R Z5653 u103 103),Z2151,Z2151⟩,⟨Z2859,Z6674,Z2859,Z2859⟩,⟨(R Z4122 u86 86),Z7281,(R Z4122 u86 86),(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4346,(R (R (R Z7458 u47 47) u80 80) u95 95),(R u68 Z164 68)⟩,⟨Z1367,(R Z5247 u103 103),Z1367,Z1367⟩,⟨(R (R Z2319 u47 47) u61 61),Z5824,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R u128 Z3084 128),(R Z6905 u88 88),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4514 u103 103),(R (R Z7641 u88 88) u92 92),(R u1 Z396 1)⟩,⟨(R Z1813 u103 103),(R (R Z5372 u90 90) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2605,(R Z6188 u88 88),Z2605,Z2605⟩,⟨Z3500,Z7027,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z706 15),Z4680,(R Z7820 u47 47),(R u15 Z706 15)⟩,⟨Z1976,Z5502,Z1976,Z1976⟩,⟨(R u117 Z2737 117),(R Z6462 u88 88),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3761,(R Z7194 u80 80),Z3761,Z3761⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5114 u86 86) u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2178,Z5677,Z2178,Z2178⟩,⟨(R u57 Z2918 57),(R Z6733 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z4167 u86 86),Z7314,(R Z4167 u86 86),(R Z4167 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4240,Z7377,(R u65 Z22 65)⟩,⟨Z1146,(R Z5156 u86 86),Z1146,Z1146⟩,⟨Z2221,(R Z5716 u103 103),Z2221,Z2221⟩,⟨(R u121 Z2943 121),Z6777,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4386 u93 93),(R (R Z7501 u88 88) u92 92),(R u65 Z207 65)⟩,⟨(R Z1473 u61 61),Z5288,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2356 62),Z5966,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u128 Z3242 128),(R Z6940 u80 80),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u78 Z473 78),Z4560,(R (R Z7697 u92 92) u95 95),(R u78 Z473 78)⟩,⟨(R u68 Z1857 68),(R Z5409 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2663,Z6274,Z2663,Z2663⟩,⟨Z3586,(R Z7077 u80 80),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z851 65),Z4725,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R Z5541 u93 93) u103 103),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6574 u95 95),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3835,(R Z7230 u88 88),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4275 u90 90),(R Z7409 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1205,(R Z5183 u86 86),Z1205,Z1205⟩,⟨(R u48 Z2243 48),Z5753,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 Z2980 121),(R Z6833 u92 92),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4412 u93 93),(R Z7549 u47 47),(R Z277 u86 86)⟩,⟨(R u65 Z1698 65),(R Z5318 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2465 48),Z6034,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3353,(R Z6968 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z554 4),Z4600,(R (R Z7730 u47 47) u92 92),(R u4 Z554 4)⟩,⟨(R u117 Z1907 117),Z5445,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2681,(R Z6330 u80 80),Z2681,Z2681⟩,⟨Z3671,(R Z7137 u95 95),Z3671,Z3671⟩⟩,⟨⟨Z935,(R (R Z5076 u86 86) u90 90),Z935,Z935⟩,⟨(R u121 Z2119 121),(R Z5563 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2818 53),Z6634,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3878,Z7265,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4312 u90 90),(R (R (R Z7435 u80 80) u92 92) u95 95),(R u4 Z145 4)⟩,⟨Z1308,Z5216,Z1308,Z1308⟩,⟨Z2282,Z5787,Z2282,Z2282⟩,⟨(R u121 Z3037 121),Z6884,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4491,(R (R Z7602 u47 47) u95 95),(R u4 Z347 4)⟩,⟨Z1755,(R (R Z5352 u90 90) u103 103),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6134 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,(R (R Z7006 u47 47) u95 95),Z3420,Z3420⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4635,(R (R Z7794 u47 47) u95 95),(R (R Z651 u79 79) u93 93)⟩,⟨Z1952,Z5477,Z1952,Z1952⟩,⟨Z2716,Z6394,Z2716,Z2716⟩,⟨Z3730,(R Z7176 u88 88),Z3730,Z3730⟩⟩,⟨⟨(R u4 Z973 4),(R Z5098 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2159,(R Z5658 u103 103),Z2159,Z2159⟩,⟨(R Z2881 u64 64),(R Z6690 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨(R (R Z4134 u86 86) u93 93),Z7288,(R (R Z4134 u86 86) u93 93),(R (R Z4134 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4355,(R Z7466 u80 80),(R u68 Z168 68)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5252,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2323,Z5829,Z2323,Z2323⟩,⟨(R u128 Z3095 128),Z6911,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4522 u103 103),(R (R (R Z7657 u47 47) u88 88) u95 95),(R u65 Z415 65)⟩,⟨(R Z1817 u103 103),(R Z5379 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2610,Z6210,Z2610,Z2610⟩,⟨Z3534,(R Z7034 u47 47),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z711 15),Z4691,(R Z7827 u47 47),(R u15 Z711 15)⟩,⟨(R Z2001 u47 47),(R (R Z5521 u93 93) u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2741 117),(R Z6478 u88 88),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3780,(R Z7198 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5132 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2183,Z5684,Z2183,Z2183⟩,⟨(R u57 Z2926 57),(R Z6745 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z4178 u86 86),(R (R Z7334 u88 88) u95 95),(R Z4178 u86 86),(R Z4178 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4198 u93 93),(R Z7341 u88 88),(R u1 Z10 1)⟩,⟨Z1079,(R (R Z5138 u86 86) u103 103),Z1079,Z1079⟩,⟨Z2188,Z5697,Z2188,Z2188⟩,⟨(R u121 Z2932 121),(R Z6753 u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z173 68),Z4367,(R Z7474 u80 80),(R u68 Z173 68)⟩,⟨Z1398,(R Z5263 u103 103),Z1398,Z1398⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6917 u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4534 u103 103),(R Z7667 u88 88),(R u65 Z427 65)⟩,⟨(R u4 Z1828 4),(R Z5387 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,(R Z6224 u47 47),Z2635,Z2635⟩,⟨Z3547,Z7047,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z722 15),Z4700,Z7835,(R u15 Z722 15)⟩,⟨Z2033,(R Z5527 u93 93),Z2033,Z2033⟩,⟨(R u117 Z2747 117),(R Z6501 u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3794,Z7209,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4251,(R Z7389 u47 47),(R u65 Z27 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5162 u86 86),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2228,(R Z5727 u103 103),Z2228,Z2228⟩,⟨(R u57 Z2948 57),(R (R Z6790 u47 47) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4398 u93 93),(R (R Z7513 u92 92) u95 95),(R u65 Z218 65)⟩,⟨Z1568,Z5302,Z1568,Z1568⟩,⟨Z2379,(R Z5986 u92 92),Z2379,Z2379⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z6947 u88 88),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨Z517,Z4574,(R Z7706 u92 92),Z517⟩,⟨(R u68 Z1864 68),(R Z5419 u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2669,(R Z6294 u80 80),Z2669,Z2669⟩,⟨Z3596,Z7089,Z3596,Z3596⟩⟩,⟨⟨Z882,(R Z5058 u86 86),Z882,Z882⟩,⟨(R Z2082 u112 112),(R Z5548 u93 93),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u53 Z2763 53),(R (R Z6590 u47 47) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3859,(R (R Z7239 u92 92) u95 95),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4291 u90 90),(R Z7418 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1242 57),(R (R Z5194 u90 90) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2254 48),Z5760,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3002 57),(R (R Z6853 u47 47) u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4469 u103 103),Z7562,(R Z328 u79 79)⟩,⟨Z1724,(R Z5326 u90 90),Z1724,Z1724⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6074,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3373,(R Z6978 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z563 4),Z4609,(R Z7777 u95 95),(R u4 Z563 4)⟩,⟨Z1931,Z5453,Z1931,Z1931⟩,⟨Z2693,(R Z6344 u80 80),Z2693,Z2693⟩,⟨Z3684,(R Z7143 u95 95),Z3684,Z3684⟩⟩,⟨⟨Z948,(R (R Z5082 u86 86) u90 90),Z948,Z948⟩,⟨(R u121 Z2128 121),(R Z5576 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2833 117),Z6654,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3883,Z7272,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4326 u103 103),(R (R (R Z7441 u47 47) u80 80) u92 92),(R u4 Z156 4)⟩,⟨Z1343,(R Z5226 u93 93),Z1343,Z1343⟩,⟨Z2292,Z5806,Z2292,Z2292⟩,⟨Z3050,Z6895,Z3050,Z3050⟩⟩,⟨⟨(R u68 Z367 68),Z4499,(R Z7620 u47 47),(R u68 Z367 68)⟩,⟨Z1764,(R Z5360 u90 90),Z1764,Z1764⟩,⟨Z2581,Z6154,Z2581,Z2581⟩,⟨Z3465,Z7017,Z3465,Z3465⟩⟩,⟨⟨(R u78 Z687 78),Z4646,(R Z7805 u47 47),(R u78 Z687 78)⟩,⟨Z1966,Z5485,Z1966,Z1966⟩,⟨(R u53 Z2724 53),Z6426,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3738,Z7184,Z3738,Z3738⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5105 u86 86) u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2166,Z5666,Z2166,Z2166⟩,⟨Z2897,Z6714,Z2897,Z2897⟩,⟨(R (R Z4148 u86 86) u103 103),(R Z7299 u80 80),(R (R Z4148 u86 86) u103 103),(R (R Z4148 u86 86) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4210 u103 103),(R Z7362 u95 95),(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),(R (R Z5145 u86 86) u103 103),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2212 u47 47),Z5702,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2936 121),Z6760,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4376 u93 93),(R Z7479 u80 80),(R u1 Z180 1)⟩,⟨(R Z1419 u32 32),Z5269,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2347,Z5861,Z2347,Z2347⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),Z6927,(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨Z436,(R Z4542 u103 103),(R Z7674 u88 88),Z436⟩,⟨(R u4 Z1836 4),(R Z5394 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2645,Z6238,Z2645,Z2645⟩,⟨Z3568,(R Z7065 u47 47),Z3568,Z3568⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4708,(R Z7843 u47 47),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u48 Z2041 48),(R (R Z5532 u93 93) u103 103),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u117 Z2751 117),(R Z6514 u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3806,Z7213,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4258 u90 90) u93 93),(R Z7395 u47 47),(R u65 Z31 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5168 u86 86),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2236,(R Z5740 u103 103),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z6803 u47 47),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4403 u93 93),(R Z7533 u95 95),(R Z249 u14 14)⟩,⟨(R u15 Z1572 15),Z5307,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2395 u112 112) u126 126),Z6006,(R (R Z2395 u112 112) u126 126),(R (R Z2395 u112 112) u126 126)⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩,⟨⟨(R Z541 u79 79),Z4580,(R Z7718 u92 92),(R Z541 u79 79)⟩,⟨(R u53 Z1883 53),(R Z5423 u93 93),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2673,(R (R Z6306 u80 80) u92 92),Z2673,Z2673⟩,⟨Z3635,(R Z7110 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z890,(R Z5065 u86 86),Z890,Z890⟩,⟨(R u57 Z2095 57),(R Z5554 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2805 u86 86) u126 126),Z6606,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3866,(R Z7257 u95 95),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4298 u90 90),(R (R (R Z7425 u80 80) u88 88) u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1276 121),(R Z5204 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2261 48),Z5765,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 Z3012 57),(R Z6866 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z334,Z4474,(R Z7576 u88 88),Z334⟩,⟨Z1735,(R (R Z5331 u90 90) u93 93),Z1735,Z1735⟩,⟨Z2507,Z6086,Z2507,Z2507⟩,⟨Z3380,(R Z6986 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z581 68),Z4618,(R (R Z7784 u47 47) u95 95),(R u68 Z581 68)⟩,⟨Z1942,(R Z5461 u103 103),Z1942,Z1942⟩,⟨Z2704,(R Z6366 u95 95),Z2704,Z2704⟩,⟨Z3713,(R Z7160 u47 47),Z3713,Z3713⟩⟩,⟨⟨Z961,(R (R Z5087 u86 86) u90 90),Z961,Z961⟩,⟨Z2145,(R Z5581 u93 93),Z2145,Z2145⟩,⟨(R u117 Z2845 117),(R Z6664 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z3918 u93 93),Z7278,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4334,(R (R Z7455 u80 80) u95 95),(R u68 Z161 68)⟩,⟨Z1358,(R Z5231 u93 93),Z1358,Z1358⟩,⟨Z2313,Z5813,Z2313,Z2313⟩,⟨(R Z3074 u64 64),Z6901,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4510,(R (R Z7637 u88 88) u92 92),(R u1 Z389 1)⟩,⟨Z1788,(R (R Z5365 u90 90) u103 103),Z1788,Z1788⟩,⟨Z2599,Z6170,Z2599,Z2599⟩,⟨Z3493,Z7023,Z3493,Z3493⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4676,(R Z7812 u47 47),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1973,Z5496,Z1973,Z1973⟩,⟨(R u53 Z2732 53),Z6442,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3758,(R (R Z7190 u80 80) u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5110 u86 86) u93 93),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2175,Z5671,Z2175,Z2175⟩,⟨(R u57 Z2914 57),Z6724,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z4158 u86 86),(R (R Z7304 u47 47) u80 80),(R Z4158 u86 86),(R Z4158 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4224,(R (R Z7367 u47 47) u95 95),(R u1 Z18 1)⟩,⟨Z1134,(R Z5151 u86 86),Z1134,Z1134⟩,⟨Z2217,(R Z5709 u103 103),Z2217,Z2217⟩,⟨(R u121 Z2940 121),(R Z6767 u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4382 u93 93),(R Z7484 u80 80),(R u1 Z193 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5281,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z5954,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z6934 u80 80) u88 88),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z464,(R Z4552 u103 103),(R (R Z7679 u47 47) u88 88),Z464⟩,⟨(R u68 Z1851 68),(R Z5405 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2660,Z6262,Z2660,Z2660⟩,⟨Z3582,(R (R Z7073 u80 80) u95 95),Z3582,Z3582⟩⟩,⟨⟨(R u65 Z843 65),Z4718,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2053,(R (R Z5537 u93 93) u103 103),Z2053,Z2053⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6524 u47 47) u92 92),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3829,(R Z7224 u47 47),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4270 u90 90) u103 103),(R Z7404 u80 80),Z35⟩,⟨Z1195,(R Z5179 u86 86),Z1195,Z1195⟩,⟨Z2240,(R Z5747 u103 103),Z2240,Z2240⟩,⟨(R u57 Z2956 57),(R Z6823 u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4407 u93 93),(R Z7537 u95 95),(R Z254 u14 14)⟩,⟨(R u1 Z1674 1),(R Z5315 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6020 u47 47),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3341,Z6964,Z3341,Z3341⟩⟩,⟨⟨Z546,Z4590,(R (R Z7724 u47 47) u92 92),Z546⟩,⟨Z1893,(R Z5430 u93 93),Z1893,Z1893⟩,⟨Z2678,(R Z6322 u80 80),Z2678,Z2678⟩,⟨Z3647,(R Z7122 u92 92),Z3647,Z3647⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5072 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u121 Z2112 121),(R Z5560 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2809 53),(R Z6620 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3875,(R Z7261 u95 95),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4303 u90 90),(R (R Z7430 u80 80) u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1291,(R Z5211 u103 103),Z1291,Z1291⟩,⟨Z2272,Z5782,Z2272,Z2272⟩,⟨(R u121 Z3028 121),Z6874,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4482,(R Z7597 u95 95),(R u4 Z341 4)⟩,⟨Z1744,(R (R Z5336 u90 90) u93 93),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6110 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3415,(R Z7003 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z615 15),Z4628,(R Z7789 u95 95),(R u15 Z615 15)⟩,⟨Z1949,Z5469,Z1949,Z1949⟩,⟨Z2713,Z6378,Z2713,Z2713⟩,⟨Z3722,(R Z7167 u47 47),Z3722,Z3722⟩⟩,⟨⟨Z968,(R Z5092 u86 86),Z968,Z968⟩,⟨Z2154,(R Z5654 u103 103),Z2154,Z2154⟩,⟨Z2875,(R Z6678 u47 47),Z2875,Z2875⟩,⟨(R (R Z4125 u86 86) u90 90),Z7283,(R (R Z4125 u86 86) u90 90),(R (R Z4125 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4352,(R (R Z7459 u80 80) u95 95),(R u68 Z165 68)⟩,⟨Z1381,Z5248,Z1381,Z1381⟩,⟨(R Z2320 u61 61),Z5825,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3086,(R Z6906 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z398 1),(R Z4516 u103 103),(R (R Z7654 u88 88) u95 95),(R u1 Z398 1)⟩,⟨(R Z1814 u103 103),(R Z5373 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2607,(R Z6190 u92 92),Z2607,Z2607⟩,⟨Z3501,(R Z7028 u47 47),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z707 15),Z4682,Z7821,(R u15 Z707 15)⟩,⟨Z1984,Z5503,Z1984,Z1984⟩,⟨(R u117 Z2738 117),(R Z6469 u88 88),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3762,(R Z7195 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R (R Z5127 u86 86) u103 103),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2180,Z5679,Z2180,Z2180⟩,⟨(R u57 Z2920 57),Z6734,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z4170 u86 86),(R Z7317 u47 47),(R Z4170 u86 86),(R Z4170 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4242,(R Z7380 u47 47),(R u65 Z23 65)⟩,⟨Z1153,(R Z5157 u86 86),Z1153,Z1153⟩,⟨Z2222,(R Z5717 u103 103),Z2222,Z2222⟩,⟨(R u121 Z2944 121),(R (R Z6781 u80 80) u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4388 u93 93),(R (R Z7503 u88 88) u95 95),(R u65 Z208 65)⟩,⟨Z1564,Z5289,Z1564,Z1564⟩,⟨(R u48 Z2359 48),(R Z5970 u80 80),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u128 Z3243 128),(R Z6941 u80 80),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u78 Z479 78),Z4566,(R (R Z7699 u92 92) u95 95),(R u78 Z479 78)⟩,⟨(R u68 Z1859 68),(R Z5411 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2665,Z6278,Z2665,Z2665⟩,⟨Z3589,(R (R Z7079 u47 47) u80 80),Z3589,Z3589⟩⟩,⟨⟨Z859,Z4726,Z859,Z859⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5542 u93 93),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u53 Z2759 53),(R Z6577 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3837,(R Z7232 u88 88),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4276 u90 90),(R (R Z7411 u80 80) u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1207 u32 32),(R Z5186 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2245,Z5755,Z2245,Z2245⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z6835 u92 92),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z281,(R Z4417 u93 93),Z7552,Z281⟩,⟨(R u65 Z1700 65),(R Z5319 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2467 48),Z6038,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3355,(R (R Z6971 u88 88) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z555 4),Z4602,(R Z7770 u95 95),(R u4 Z555 4)⟩,⟨(R u117 Z1914 117),Z5446,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2683,(R Z6334 u80 80),Z2683,Z2683⟩,⟨Z3675,(R Z7139 u95 95),Z3675,Z3675⟩⟩,⟨⟨Z938,(R (R (R Z5077 u86 86) u90 90) u103 103),Z938,Z938⟩,⟨(R u121 Z2121 121),(R Z5565 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2819 53),Z6638,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3879,Z7266,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4314 u93 93),(R (R Z7436 u80 80) u92 92),(R u4 Z146 4)⟩,⟨(R Z1310 u30 30),Z5221,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2284,Z5792,Z2284,Z2284⟩,⟨(R u121 Z3038 121),(R Z6886 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4492,(R Z7615 u47 47),(R u4 Z351 4)⟩,⟨Z1760,(R Z5353 u90 90),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6138,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,(R Z7007 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z683 78),Z4636,(R Z7800 u47 47),(R u78 Z683 78)⟩,⟨Z1961,Z5478,Z1961,Z1961⟩,⟨Z2717,(R Z6402 u88 88),Z2717,Z2717⟩,⟨Z3732,(R Z7179 u95 95),Z3732,Z3732⟩⟩,⟨⟨(R u4 Z976 4),(R Z5099 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2161,(R Z5660 u103 103),Z2161,Z2161⟩,⟨(R Z2883 u64 64),(R Z6692 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨(R (R Z4136 u86 86) u93 93),(R Z7290 u47 47),(R (R Z4136 u86 86) u93 93),(R (R Z4136 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4356,(R Z7468 u80 80),(R u68 Z169 68)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5254,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2325,Z5831,Z2325,Z2325⟩,⟨(R Z3102 u92 92),Z6912,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4523 u103 103),(R (R Z7658 u88 88) u95 95),(R u65 Z418 65)⟩,⟨Z1818,(R Z5381 u90 90),Z1818,Z1818⟩,⟨Z2611,Z6212,Z2611,Z2611⟩,⟨Z3536,Z7037,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z713 15),Z4692,Z7828,(R u15 Z713 15)⟩,⟨(R Z2002 u47 47),(R Z5522 u93 93),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2742 117),(R (R Z6482 u47 47) u88 88),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3784,(R (R Z7199 u47 47) u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5133 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2184,Z5686,Z2184,Z2184⟩,⟨(R u57 Z2927 57),Z6748,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z4186 u86 86),(R Z7335 u88 88),(R Z4186 u86 86),(R Z4186 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4199 u93 93),(R Z7347 u92 92),(R u1 Z11 1)⟩,⟨Z1088,(R (R Z5140 u86 86) u103 103),Z1088,Z1088⟩,⟨Z2189,Z5698,Z2189,Z2189⟩,⟨(R u121 Z2933 121),(R Z6755 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z174 68),Z4368,(R Z7475 u80 80),(R u68 Z174 68)⟩,⟨Z1404,(R Z5264 u103 103),Z1404,Z1404⟩,⟨Z2344,Z5856,Z2344,Z2344⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z6920 u88 88),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4536 u103 103),(R Z7669 u88 88),(R u65 Z428 65)⟩,⟨(R u4 Z1831 4),(R Z5389 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2636,Z6226,Z2636,Z2636⟩,⟨Z3548,Z7049,Z3548,Z3548⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4705,(R Z7837 u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u48 Z2035 48),(R Z5528 u93 93),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u117 Z2748 117),(R Z6502 u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3799,Z7210,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4252,Z7390,(R u65 Z28 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5164 u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2230,(R Z5728 u103 103),Z2230,Z2230⟩,⟨(R u57 Z2949 57),(R Z6791 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4400 u93 93),(R Z7516 u92 92),(R u65 Z219 65)⟩,⟨(R u15 Z1569 15),Z5303,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u78 Z2381 78),(R Z5994 u95 95),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6948 u92 92),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z529,Z4575,(R Z7708 u92 92),Z529⟩,⟨Z1871,(R (R Z5420 u93 93) u103 103),Z1871,Z1871⟩,⟨Z2670,(R Z6298 u80 80),Z2670,Z2670⟩,⟨Z3613,Z7093,Z3613,Z3613⟩⟩,⟨⟨Z885,(R (R Z5059 u86 86) u93 93),Z885,Z885⟩,⟨Z2083,(R Z5550 u93 93),Z2083,Z2083⟩,⟨(R u117 Z2780 117),(R (R Z6592 u47 47) u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3860,(R Z7242 u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,(R Z4294 u90 90),(R Z7419 u80 80),Z88⟩,⟨(R u57 Z1248 57),(R Z5199 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2255 48),Z5762,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u57 Z3003 57),Z6857,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4470 u103 103),(R (R Z7567 u88 88) u92 92),(R (R Z329 u79 79) u103 103)⟩,⟨Z1726,(R (R Z5328 u90 90) u93 93),Z1726,Z1726⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z6077,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3375,(R (R Z6979 u47 47) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z564 4),Z4610,(R (R Z7779 u47 47) u95 95),(R u4 Z564 4)⟩,⟨Z1935,(R Z5456 u103 103),Z1935,Z1935⟩,⟨Z2694,Z6350,Z2694,Z2694⟩,⟨Z3691,Z7148,Z3691,Z3691⟩⟩,⟨⟨Z954,(R (R Z5083 u86 86) u90 90),Z954,Z954⟩,⟨Z2136,(R Z5577 u93 93),Z2136,Z2136⟩,⟨(R u117 Z2834 117),Z6658,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3884,Z7273,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4328 u103 103),(R (R Z7442 u80 80) u92 92),(R u4 Z157 4)⟩,⟨Z1346,(R Z5227 u93 93),Z1346,Z1346⟩,⟨(R Z2293 u112 112),Z5808,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3052,Z6897,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z373 68),Z4500,(R Z7624 u47 47),(R u68 Z373 68)⟩,⟨Z1765,(R Z5362 u90 90),Z1765,Z1765⟩,⟨Z2582,(R Z6158 u47 47),Z2582,Z2582⟩,⟨Z3488,Z7018,Z3488,Z3488⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4647,Z7808,(R u94 (R u78 Z688 78) 94)⟩,⟨Z1968,Z5487,Z1968,Z1968⟩,⟨(R u53 Z2725 53),Z6430,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3739,(R Z7185 u47 47),Z3739,Z3739⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5106 u86 86) u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2171,Z5667,Z2171,Z2171⟩,⟨(R u128 Z2899 128),(R Z6716 u80 80),(R u128 Z2899 128),(R u128 Z2899 128)⟩,⟨(R Z4150 u86 86),(R Z7301 u80 80),(R Z4150 u86 86),(R Z4150 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4212 u103 103),(R Z7364 u95 95),(R u1 Z15 1)⟩,⟨Z1129,(R (R Z5147 u86 86) u103 103),Z1129,Z1129⟩,⟨(R Z2214 u47 47),Z5704,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2937 121),(R Z6761 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4378 u93 93) u103 103),(R (R Z7480 u47 47) u80 80),(R u1 Z181 1)⟩,⟨(R Z1420 u32 32),Z5273,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2348,Z5863,Z2348,Z2348⟩,⟨Z3211,(R Z6929 u47 47),Z3211,Z3211⟩⟩,⟨⟨Z440,(R Z4544 u103 103),(R (R Z7675 u47 47) u88 88),Z440⟩,⟨(R u4 Z1837 4),(R Z5396 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2647,(R Z6246 u88 88),Z2647,Z2647⟩,⟨Z3570,(R Z7068 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z811,Z4709,Z7844,Z811⟩,⟨(R u48 Z2044 48),(R (R Z5533 u93 93) u103 103),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u117 Z2752 117),(R Z6518 u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3823,Z7220,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4259 u90 90) u93 93),(R (R Z7399 u80 80) u88 88),(R u65 Z32 65)⟩,⟨(R Z1181 u95 95),(R Z5169 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2237,(R Z5742 u103 103),Z2237,Z2237⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z6818 u88 88) u92 92),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4404 u93 93),(R Z7534 u95 95),(R Z250 u14 14)⟩,⟨(R u15 Z1573 15),Z5309,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2439,Z6010,Z2439,Z2439⟩,⟨Z3321,Z6954,Z3321,Z3321⟩⟩,⟨⟨Z543,Z4586,(R Z7719 u92 92),Z543⟩,⟨(R u53 Z1885 53),(R Z5425 u93 93),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2674,(R (R Z6314 u80 80) u95 95),Z2674,Z2674⟩,⟨Z3637,(R Z7112 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5068 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u57 Z2099 57),(R Z5555 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2806,Z6610,Z2806,Z2806⟩,⟨Z3868,(R Z7258 u95 95),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4300 u90 90),(R (R Z7426 u80 80) u88 88),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1277 121),(R Z5205 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2266,Z5767,Z2266,Z2266⟩,⟨(R u57 Z3013 57),Z6869,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4476,(R Z7582 u92 92),(R u4 Z335 4)⟩,⟨Z1736,(R (R Z5332 u90 90) u93 93),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6090 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,(R Z6988 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z587 68),Z4619,(R Z7785 u95 95),(R u68 Z587 68)⟩,⟨Z1945,(R Z5463 u103 103),Z1945,Z1945⟩,⟨Z2705,Z6370,Z2705,Z2705⟩,⟨Z3718,Z7161,Z3718,Z3718⟩⟩,⟨⟨Z964,(R (R Z5088 u86 86) u93 93),Z964,Z964⟩,⟨Z2147,(R Z5583 u93 93),Z2147,Z2147⟩,⟨(R u117 Z2847 117),Z6666,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨(R Z3930 u103 103),Z7279,(R Z3930 u103 103),(R Z3930 u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4338,(R (R Z7456 u80 80) u95 95),(R u68 Z162 68)⟩,⟨Z1363,(R Z5232 u93 93),Z1363,Z1363⟩,⟨(R (R Z2316 u47 47) u61 61),Z5815,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R Z3075 u64 64),(R Z6902 u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4511,(R (R Z7639 u88 88) u92 92),(R u1 Z392 1)⟩,⟨Z1789,(R (R Z5369 u90 90) u103 103),Z1789,Z1789⟩,⟨Z2600,(R Z6174 u80 80),Z2600,Z2600⟩,⟨Z3495,(R Z7024 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4678,Z7818,(R u94 (R u78 Z698 78) 94)⟩,⟨Z1974,Z5498,Z1974,Z1974⟩,⟨(R u53 Z2735 53),(R (R Z6450 u88 88) u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3759,(R (R Z7191 u80 80) u92 92),Z3759,Z3759⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5111 u86 86) u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2176,Z5675,Z2176,Z2176⟩,⟨(R u57 Z2916 57),Z6725,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z4165 u86 86),(R Z7305 u80 80),(R Z4165 u86 86),(R Z4165 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4230,(R Z7368 u95 95),(R u65 Z20 65)⟩,⟨Z1135,(R Z5153 u86 86),Z1135,Z1135⟩,⟨Z2219,(R Z5713 u103 103),Z2219,Z2219⟩,⟨(R u121 Z2941 121),(R Z6770 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4384 u93 93),(R (R Z7486 u47 47) u80 80),(R u65 Z202 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5282,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2353,Z5958,Z2353,Z2353⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6935 u80 80) u92 92),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z466 u14 14),Z4554,(R (R Z7682 u47 47) u88 88),(R Z466 u14 14)⟩,⟨(R u68 Z1853 68),(R Z5407 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2661,Z6266,Z2661,Z2661⟩,⟨Z3583,(R Z7075 u80 80),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z845 65),Z4719,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2068,(R (R Z5538 u93 93) u103 103),Z2068,Z2068⟩,⟨(R u53 Z2756 53),(R Z6526 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3830,(R (R Z7227 u88 88) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4272 u90 90) u103 103),(R Z7405 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1198,(R Z5180 u86 86),Z1198,Z1198⟩,⟨Z2241,(R Z5749 u103 103),Z2241,Z2241⟩,⟨(R u121 Z2974 121),(R Z6825 u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4408 u93 93),Z7540,(R u78 Z263 78)⟩,⟨(R u65 Z1689 65),(R (R Z5316 u90 90) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6022,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3351,Z6965,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z548 4),Z4592,(R (R Z7727 u47 47) u92 92),(R u4 Z548 4)⟩,⟨(R u117 Z1903 117),(R Z5443 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2679,(R Z6326 u80 80),Z2679,Z2679⟩,⟨Z3651,(R Z7123 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R Z5073 u86 86) u90 90),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u121 Z2115 121),(R Z5561 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2810 53),Z6622,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3876,(R (R Z7262 u47 47) u95 95),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4310 u90 90),(R (R (R Z7431 u47 47) u80 80) u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1302,Z5212,Z1302,Z1302⟩,⟨Z2276,Z5783,Z2276,Z2276⟩,⟨(R u121 Z3029 121),(R Z6875 u47 47),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4484,(R Z7599 u95 95),(R u4 Z345 4)⟩,⟨Z1746,(R (R Z5337 u90 90) u93 93),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6122 u88 88),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,(R Z7004 u95 95),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z632 78),Z4632,(R (R Z7791 u47 47) u95 95),(R u78 Z632 78)⟩,⟨Z1950,Z5472,Z1950,Z1950⟩,⟨Z2714,Z6382,Z2714,Z2714⟩,⟨Z3727,Z7168,Z3727,Z3727⟩⟩,⟨⟨Z969,(R Z5093 u86 86),Z969,Z969⟩,⟨Z2157,(R Z5655 u103 103),Z2157,Z2157⟩,⟨Z2878,(R Z6680 u47 47),Z2878,Z2878⟩,⟨(R (R Z4128 u86 86) u90 90),(R Z7284 u47 47),(R (R Z4128 u86 86) u90 90),(R (R Z4128 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4353,(R Z7461 u80 80),(R u68 Z166 68)⟩,⟨Z1387,Z5249,Z1387,Z1387⟩,⟨(R (R Z2321 u47 47) u61 61),Z5827,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u128 Z3089 128),(R Z6908 u95 95),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4520 u103 103),(R (R Z7655 u88 88) u95 95),(R u1 Z401 1)⟩,⟨Z1815,(R Z5374 u90 90),Z1815,Z1815⟩,⟨Z2608,Z6202,Z2608,Z2608⟩,⟨Z3503,(R Z7031 u47 47),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z708 15),Z4689,(R Z7824 u47 47),(R u15 Z708 15)⟩,⟨(R Z1998 u47 47),Z5505,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2739 117),(R Z6470 u88 88),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3763,(R Z7196 u80 80),Z3763,Z3763⟩⟩,⟨⟨Z1023,(R Z5129 u86 86),Z1023,Z1023⟩,⟨Z2181,Z5682,Z2181,Z2181⟩,⟨(R u57 Z2921 57),(R Z6736 u88 88),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z4174 u86 86),(R Z7329 u47 47),(R Z4174 u86 86),(R Z4174 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4243,Z7384,(R u65 Z24 65)⟩,⟨Z1155,(R Z5159 u86 86),Z1155,Z1155⟩,⟨Z2223,(R Z5721 u103 103),Z2223,Z2223⟩,⟨(R u121 Z2945 121),(R (R Z6784 u80 80) u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4390 u93 93),(R Z7506 u88 88),(R u65 Z212 65)⟩,⟨(R u15 Z1565 15),Z5291,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z5974,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨(R u128 Z3245 128),(R Z6942 u80 80),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z490 u90 90),Z4568,(R (R Z7701 u92 92) u95 95),(R Z490 u90 90)⟩,⟨(R u68 Z1860 68),(R Z5412 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2666,(R Z6282 u47 47),Z2666,Z2666⟩,⟨Z3591,(R Z7080 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z864,Z4727,Z864,Z864⟩,⟨(R Z2079 u103 103),(R Z5543 u93 93),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2760 53),(R Z6578 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3840,(R Z7234 u88 88),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4278 u90 90),(R (R Z7414 u80 80) u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1208 u32 32),(R Z5187 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2247 48),Z5756,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2999,(R (R Z6836 u47 47) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z301 15),(R Z4418 u93 93),(R Z7554 u47 47),(R u15 Z301 15)⟩,⟨Z1706,(R Z5321 u90 90),Z1706,Z1706⟩,⟨(R u48 Z2469 48),(R Z6042 u80 80),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3357,(R (R Z6973 u88 88) u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z557 4),Z4604,(R Z7771 u95 95),(R u4 Z557 4)⟩,⟨(R u117 Z1917 117),Z5448,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2684,(R (R Z6338 u47 47) u80 80),Z2684,Z2684⟩,⟨Z3680,(R Z7140 u95 95),Z3680,Z3680⟩⟩,⟨⟨Z940,(R (R Z5078 u86 86) u90 90),Z940,Z940⟩,⟨(R u121 Z2123 121),(R Z5572 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2820 53),(R Z6642 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3880,Z7268,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4316 u93 93),(R (R Z7438 u80 80) u92 92),(R u4 Z147 4)⟩,⟨(R Z1311 u30 30),(R Z5223 u93 93),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2289 u112 112),Z5793,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u121 Z3039 121),Z6887,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4494,Z7616,(R u4 Z352 4)⟩,⟨Z1761,(R Z5354 u90 90),Z1761,Z1761⟩,⟨Z2560,Z6142,Z2560,Z2560⟩,⟨Z3425,Z7010,Z3425,Z3425⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4638,Z7801,(R u94 (R u78 Z684 78) 94)⟩,⟨Z1962,Z5480,Z1962,Z1962⟩,⟨Z2718,(R Z6406 u92 92),Z2718,Z2718⟩,⟨Z3733,Z7180,Z3733,Z3733⟩⟩,⟨⟨(R u4 Z978 4),(R Z5101 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2162,(R Z5662 u103 103),Z2162,Z2162⟩,⟨(R u128 Z2890 128),Z6694,(R u128 Z2890 128),(R u128 Z2890 128)⟩,⟨(R Z4142 u86 86),(R (R Z7295 u80 80) u88 88),(R Z4142 u86 86),(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4358,(R Z7470 u80 80),(R u68 Z170 68)⟩,⟨(R Z1391 u92 92),Z5255,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2330,Z5832,Z2330,Z2330⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6913,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4524 u103 103),(R Z7661 u88 88),(R u65 Z421 65)⟩,⟨(R u4 Z1822 4),(R Z5382 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z6214,Z2613,Z2613⟩,⟨Z3538,(R Z7038 u80 80),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z716 15),Z4694,(R Z7830 u47 47),(R u15 Z716 15)⟩,⟨(R Z2003 u47 47),(R Z5523 u93 93),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2743 117),(R (R Z6484 u47 47) u88 88),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3786,(R Z7200 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5134 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2185,Z5693,Z2185,Z2185⟩,⟨(R u57 Z2928 57),(R Z6749 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z4188 u86 86),(R Z7337 u88 88),(R Z4188 u86 86),(R Z4188 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33799 ok33799)
