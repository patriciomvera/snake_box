import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s16565 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9298185936127558189114) (lf 155659) (lf 155659)) (lf 103916399648923) (lf 132506789404901) (lf 3441023)) (node (node (lf 3288473613) (lf 1130506870629826582) (lf 3288473613) (lf 3288473613)) (lf 1035937878814244998) (lf 7449927759) (lf 927843786880041018)) (node (node (lf 11476967587) (lf 7674512145478718750734) (lf 11476967587) (lf 11476967587)) (lf 62127843434573) (lf 16376463544) (lf 1135026961187028997)) (node (node (lf 16040583345) (lf 8117414159328276348964) (lf 16040583345) (lf 16040583345)) (lf 14832853197) (lf 3457357) (lf 8855392013067104190508))) (node (node (node (lf 7158066364012550996100) (lf 1080980466318344256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 68723570810925) (lf 892971) (lf 113258623778846)) (node (node (lf 10182836929063844724740) (lf 1022438072698765348) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 15638077641) (lf 1085498367919587536) (lf 119855693643840)) (node (node (lf 12282290339) (lf 7010501419716539875348) (lf 12282290339) (lf 12282290339)) (lf 14295916739) (lf 1024113) (lf 94562295316510)) (node (node (lf 3959857203) (lf 8117423179721670639676) (lf 3959857203) (lf 3959857203)) (lf 16980353229) (lf 3490135) (lf 116553870213172))) (node (node (node (lf 1368199) (lf 9298194953222417596492) (lf 1368199) (lf 1368199)) (lf 12819316918) (lf 1958059) (lf 94567060209708)) (node (node (lf 12550627475) (lf 124807723810884) (lf 12550627475) (lf 12550627475)) (lf 51132727140421) (lf 2056439) (lf 927853682484691020)) (node (node (lf 15637815465) (lf 6125057705276382412822) (lf 15637815465) (lf 15637815465)) (lf 1098999269653364884) (lf 3195173) (lf 116553870213150)) (node (node (lf 1499191) (lf 8191246185913173721150) (lf 1499191) (lf 1499191)) (lf 1810641) (lf 3539301) (lf 837769590544482358))) (node (node (node (lf 13624270987) (lf 9298240003512342544486) (lf 13624270987) (lf 13624270987)) (lf 117111747322053) (lf 8389500973) (lf 131950321729588)) (node (node (lf 1810573) (lf 7674521151578461880332) (lf 1810573) (lf 1810573)) (lf 100949364644900102929465414) (lf 7852433461) (lf 1035941173053407310)) (node (node (lf 90673421238059478307651620) (lf 8117459187627968741398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12765561280206010400794) (lf 3424567) (lf 1135033558256893982)) (node (lf 1515577) (lf 9003074085041039229124) (lf 3424627) (lf 9298239977124063477814)))) (node (node (node (node (lf 1204357) (lf 927853678659469376) (lf 1204357) (lf 1204357)) (lf 9224218816401005428890) (lf 132506789404841) (lf 9060220933)) (node (node (lf 1543675923) (lf 124804636803094) (lf 1543675923) (lf 1543675923)) (lf 5436416071) (lf 1974511) (lf 1135009369000722437)) (node (node (lf 55528894341157) (lf 8117261024846317568014) (lf 55528894341157) (lf 55528894341157)) (lf 132505178595533) (lf 2072701) (lf 1080989262411497477)) (node (node (lf 1071961176731369614) (lf 8117423166527531106340) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 139103053766869) (lf 3440975) (lf 8855464070661142249516))) (node (node (node (lf 303109) (lf 1135026961187029056) (lf 303109) (lf 303109)) (lf 138551150198956) (lf 811083) (lf 119855827861534)) (node (node (lf 84022336846697872777953286) (lf 1022424879901212728) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6107537483) (lf 1085497268139327664) (lf 125353386082368)) (node (node (lf 3288670247) (lf 7231970434992514236436) (lf 3288670247) (lf 3288670247)) (lf 981901281160872082) (lf 3514795) (lf 4295393310)) (node (node (lf 12282388627) (lf 8191237177614407335996) (lf 12282388627) (lf 12282388627)) (lf 6376087583) (lf 3391835) (lf 131948912050228))) (node (node (node (lf 1384583) (lf 9298239990318203011150) (lf 1384583) (lf 1384583)) (lf 4362575921) (lf 2056363) (lf 1080958476085460997)) (node (node (lf 14698373275) (lf 1130517868967493702) (lf 14698373275) (lf 14698373275)) (lf 100344827939109294114947140) (lf 2056419) (lf 981896877879017548)) (node (node (lf 1417387) (lf 7010609507207108591638) (lf 1417387) (lf 1417387)) (lf 6376071239) (lf 3375405) (lf 131948912050206)) (node (node (lf 11437260579666835947542) (lf 999903577189843006) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1876195) (lf 3457383) (lf 954863182198341686))) (node (node (node (lf 9887652990688889487364) (lf 1022431474018287628) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 7822338331541218279556) (lf 16175177933) (lf 100059853537285)) (node (node (lf 990895282450497676) (lf 7674638245168773726220) (lf 990895282450497676) (lf 990895282450497676)) (lf 114912858300559) (lf 16980549861) (lf 981901275925528660)) (node (node (lf 103915728511141) (lf 8191345243114743496726) (lf 103915728511141) (lf 103915728511141)) (lf 120410684874907) (lf 3391803) (lf 1080958476085526572)) (node (lf 11511056563710617518104) (lf 1892455) (lf 3449251) (lf 981886979388473402)))) (node (node (node (node (lf 1204359) (lf 1080976068271767616) (lf 1204359) (lf 1204359)) (lf 35738222026797) (lf 15638241481) (lf 8925904926)) (node (node (lf 14161191059) (lf 1022424877887946778) (lf 14161191059) (lf 14161191059)) (lf 5973286981) (lf 1974385) (lf 112159112134720)) (node (node (lf 8412490009117514285188) (lf 8191201123528620867598) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16174948557) (lf 14020088509751603462204) (lf 1135032459483644004)) (node (node (lf 62126769446957) (lf 8117414160427787976742) (lf 62126769446957) (lf 62126769446957)) (lf 14832804045) (lf 3244369) (lf 918834384642424884))) (node (node (node (lf 1351813) (lf 1135033558256894016) (lf 1351813) (lf 1351813)) (lf 35738356211743) (lf 1958125) (lf 131950455947294)) (node (node (lf 1677910037) (lf 1022431477239513148) (lf 1677910037) (lf 1677910037)) (lf 14698520779) (lf 811059) (lf 131948912050181)) (node (node (lf 7046832169) (lf 8117414150532183326740) (lf 7046832169) (lf 7046832169)) (lf 48933972254741) (lf 3260681) (lf 100059853537310)) (node (node (lf 64325524332597) (lf 8117504244514963456060) (lf 64325524332597) (lf 64325524332597)) (lf 778319) (lf 3539291) (lf 1080977167783411764))) (node (node (node (lf 1646761) (lf 9298185950421209350228) (lf 1646761) (lf 1646761)) (lf 13624713411) (lf 7584194661) (lf 1135001673158066220)) (node (node (lf 1548443) (lf 1022439174492110918) (lf 1548443) (lf 1548443)) (lf 8707854109071898132676) (lf 1728691) (lf 1080976068271767557)) (node (node (lf 1532075) (lf 7305766419586253045782) (lf 1532075) (lf 1532075)) (lf 1540282755513466902) (lf 3522861) (lf 1135019264605519902)) (node (node (lf 105015777091735) (lf 8560181070686570725444) (lf 105015777091735) (lf 105015777091735)) (lf 57731139018789) (lf 3359083) (lf 9298077847537477845046))) (node (node (node (lf 13758734477) (lf 1022420479438716948) (lf 13758734477) (lf 13758734477)) (lf 8412670172896167501956) (lf 15906676909) (lf 1080963975187660854)) (node (node (lf 34636696870927) (lf 7305793435686459179020) (lf 34636696870927) (lf 34636696870927)) (lf 122609439662223) (lf 2023607) (lf 1080980467727859796)) (node (node (lf 8707709976289488486564) (lf 7305766421785276301338) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9224362949183415074970) (lf 3522875) (lf 918828887084367916)) (node (lf 32439015923739) (lf 13208364209366475784230) (lf 3391869) (lf 1135009369000771642)))) (node (node (node (node (lf 1597579) (lf 1135020364117164096) (lf 1597579) (lf 1597579)) (lf 68723570860077) (lf 8855486620552901755048) (lf 4295213061)) (node (node (lf 12013756563) (lf 1022420480512458788) (lf 12013756563) (lf 12013756563)) (lf 14027399367) (lf 7583965233) (lf 116553870213125)) (node (node (lf 10846928731713944436742) (lf 8191237152325639897102) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 696403) (lf 1139548160517701820) (lf 1135039055815114757)) (node (node (lf 132503030833321) (lf 8117459206319666413624) (lf 132503030833321) (lf 132503030833321)) (lf 1810637) (lf 3490133) (lf 1080966172666970164))) (node (node (node (lf 319495) (lf 8855419052257054507084) (lf 319495) (lf 319495)) (lf 4228341815) (lf 1941675) (lf 94566925893676)) (node (node (lf 5972893717) (lf 1022424880303865918) (lf 5972893717) (lf 5972893717)) (lf 14698504331) (lf 2056437) (lf 138547391594560)) (node (node (lf 11879653541) (lf 7674728321559367811092) (lf 11879653541) (lf 11879653541)) (lf 117112149942421) (lf 3260687) (lf 1080966172666970142)) (node (node (lf 93091568025198314593337380) (lf 8191345264005464424508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14967070927) (lf 3391845) (lf 1080983764853276724))) (node (node (node (lf 1812045835) (lf 9298185953719744233562) (lf 1812045835) (lf 1812045835)) (lf 14161633475) (lf 8389501029) (lf 9060220980)) (node (node (lf 1220749) (lf 124809468690520) (lf 1220749) (lf 1220749)) (lf 8707854107422429315212) (lf 8389566549) (lf 1135019265344110668)) (node (node (lf 26941055082509) (lf 7674728322658879438870) (lf 26941055082509) (lf 26941055082509)) (lf 52233044189211) (lf 3473717) (lf 1135023662652096542)) (node (node (lf 9076653869361651925158) (lf 8191345269503022563398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 107598678058756990325784612) (lf 3285391) (lf 8855419040162426601526))) (node (node (node (lf 9961593097067841052678) (lf 124804502585364) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 113812943986883) (lf 1957999) (lf 102258876825605)) (node (node (lf 52231030431767) (lf 8117459182130410602508) (lf 52231030431767) (lf 52231030431767)) (lf 8781650092566125297806) (lf 135256306679992) (lf 1135023663390621780)) (node (node (lf 12819243179) (lf 8191345245313766752282) (lf 12819243179) (lf 12819243179)) (lf 68725718605909) (lf 3342661) (lf 1080958476085624876)) (node (lf 11584825526706189451290) (lf 1908841) (lf 3506557) (lf 8855392020763685584954))))) (node (node (node (node (node (lf 548883) (lf 8855473085556978401338) (lf 548883) (lf 548883)) (lf 9224227824150620029098) (lf 15638257893) (lf 3473791)) (node (node (lf 5435957261) (lf 855766399216762902) (lf 5435957261) (lf 5435957261)) (lf 1035941177416278150) (lf 909391) (lf 954865384510095418)) (node (node (lf 12013854883) (lf 6124994650483552600078) (lf 12013854883) (lf 12013854883)) (lf 12396576851988690042896) (lf 2072827) (lf 1135026961791287386)) (node (node (lf 855780697633505422) (lf 8560136017098110894116) (lf 855780697633505422) (lf 855780697633505422)) (lf 16980353243) (lf 3490125) (lf 9298113870836938735660))) (node (node (node (lf 1089541) (lf 1135023662652096576) (lf 1089541) (lf 1089541)) (lf 12685107373) (lf 909411) (lf 113258757996574)) (node (node (lf 10182981044251920580612) (lf 1130506871703568422) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1044949476249747652) (lf 1085498367919587504) (lf 119855827861568)) (node (node (lf 15503646887) (lf 7231862348601457147924) (lf 15503646887) (lf 15503646887)) (lf 14295916691) (lf 1024065) (lf 1080958476085461022)) (node (node (lf 3959873587) (lf 8191210156016643063868) (lf 3959873587) (lf 3959873587)) (lf 1826911) (lf 3211609) (lf 119852807749684))) (node (node (node (lf 1630343) (lf 9298239989218691383372) (lf 1630343) (lf 1630343)) (lf 4362592317) (lf 1859787) (lf 918828890909671468)) (node (node (lf 14698111123) (lf 1022438074846249028) (lf 14698111123) (lf 14698111123)) (lf 44535388872717) (lf 2023651) (lf 954875276826345477)) (node (node (lf 15637881001) (lf 7010501420816051503126) (lf 15637881001) (lf 15637881001)) (lf 1098995421161226388) (lf 3162407) (lf 119852807749662)) (node (node (lf 34638441930775) (lf 8560181067388035842110) (lf 34638441930775) (lf 34638441930775)) (lf 14899970256) (lf 3359079) (lf 7822257256844736544822))) (node (node (node (lf 7453250302387237781643) (lf 1022420478901846028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 125907840344261) (lf 7315497005) (lf 138546787024901)) (node (node (lf 1810621) (lf 8117243009348296425484) (lf 1810621) (lf 1810621)) (lf 100949364644900102929465358) (lf 2072821) (lf 1135020364117164037)) (node (node (lf 90673421238057828838834188) (lf 8191246163922941165590) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12765570287405265141786) (lf 3506487) (lf 1135039055815114782)) (node (lf 35737953558581) (lf 9003074085041039229092) (lf 3506547) (lf 918836583665762362)))) (node (node (node (node (lf 1335429) (lf 954875276826345536) (lf 1335429) (lf 1335429)) (lf 9224227823600260169882) (lf 15638257865) (lf 112159246352389)) (node (node (lf 1812111379) (lf 1022438071759241238) (lf 1812111379) (lf 1812111379)) (lf 5973286983) (lf 16040911055) (lf 1135009369605242938)) (node (node (lf 88253503491431971867082756) (lf 7010609502809062080526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14027448521) (lf 8389566557) (lf 1080989263820882020)) (node (node (lf 1071961176731336846) (lf 882795692824231972) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 14832853205) (lf 3457359) (lf 9298185928430976794668))) (node (node (node (lf 565253) (lf 1080989262411497536) (lf 565253) (lf 565253)) (lf 1564735) (lf 811051) (lf 125353251864606)) (node (node (lf 100065692762246) (lf 1022424880169648188) (lf 100065692762246) (lf 100065692762246)) (lf 6107553867) (lf 958547) (lf 126450682822661)) (node (node (lf 7046766631) (lf 7305757411287486660628) (lf 7046766631) (lf 7046766631)) (lf 1744981) (lf 3383707) (lf 131948911951902)) (node (node (lf 12550824099) (lf 891816086218522684) (lf 12550824099) (lf 12550824099)) (lf 6376087631) (lf 3440987) (lf 138546787123252))) (node (node (node (lf 1646727) (lf 8855419056655101018196) (lf 1646727) (lf 1646727)) (lf 4362543153) (lf 1663147) (lf 1080958477495304236)) (node (node (lf 120409073868939) (lf 124807858028614) (lf 120409073868939) (lf 120409073868939)) (lf 100344827885064449117683724) (lf 2056403) (lf 1026932871938015237)) (node (node (lf 11611234467) (lf 846759199223808022) (lf 11611234467) (lf 11611234467)) (lf 6376071191) (lf 3440941) (lf 138546787123230)) (node (node (lf 11437260579116744491030) (lf 1044939574134636606) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1892579) (lf 3506535) (lf 1080963973643763766))) (node (node (node (lf 9887797105876965343236) (lf 1022438071088152588) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 8412634141899923931268) (lf 16175177901) (lf 100064484130870)) (node (node (lf 17044242358287) (lf 8117360102938608271372) (lf 17044242358287) (lf 17044242358287)) (lf 114912858267791) (lf 16980549845) (lf 1035944469373550597)) (node (node (lf 97318390243469) (lf 8560289131788860375062) (lf 97318390243469) (lf 97318390243469)) (lf 9224371956933029675210) (lf 3440955) (lf 1135001672419278892)) (node (lf 12416639145) (lf 57731273252903) (lf 3187075) (lf 1026922976333267002)))) (node (node (node (node (lf 1597575) (lf 1135019264605519936) (lf 1597575) (lf 1597575)) (lf 68723839311931) (lf 15638241449) (lf 100064618266654)) (node (node (lf 10403111059) (lf 1130525562596212762) (lf 10403111059) (lf 10403111059)) (lf 7047028805) (lf 62129856913457) (lf 112159246352448)) (node (node (lf 1026913085091496068) (lf 7305766415188206534670) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 16174948553) (lf 1139548161054703836) (lf 1135033558256893957)) (node (node (lf 62125695672337) (lf 7674728336952530599984) (lf 62125695672337) (lf 62125695672337)) (lf 16980353237) (lf 3375445) (lf 1080963973643681844))) (node (node (node (lf 1613957) (lf 1135039055815114816) (lf 1613957) (lf 1613957)) (lf 4362592311) (lf 1941731) (lf 138546786844677)) (node (node (lf 3825410071) (lf 124807186939964) (lf 3825410071) (lf 3825410071)) (lf 13758980235) (lf 679987) (lf 131950321729600)) (node (node (lf 11342766245) (lf 8191201126827155750932) (lf 11342766245) (lf 11342766245)) (lf 51132995510293) (lf 3293449) (lf 918834384642424862)) (node (node (lf 64325255864357) (lf 990895278289256508) (lf 64325255864357) (lf 64325255864357)) (lf 6375989279) (lf 3318163) (lf 1135020364117164084))) (node (node (node (lf 109962438164612) (lf 9298194957620464107604) (lf 109962438164612) (lf 109962438164612)) (lf 14161584323) (lf 8389533805) (lf 102263641554996)) (node (node (lf 1810587) (lf 124808529117264) (lf 1810587) (lf 1810587)) (lf 8117504253868195217548) (lf 9224480056518695862450) (lf 1080976069681348684)) (node (node (lf 12550758563) (lf 855766398478565398) (lf 12550758563) (lf 12550758563)) (lf 1540282755110715414) (lf 3244337) (lf 981897974504865822)) (node (node (lf 135802505339063) (lf 936856480538820676) (lf 135802505339063) (lf 135802505339063)) (lf 107598678076773038304280644) (lf 3391851) (lf 8855364996966898057270))) (node (node (node (lf 918828891447050372) (lf 1022421578950361108) (lf 918828891447050372) (lf 918828891447050372)) (lf 1630279) (lf 16980484301) (lf 1135007169977434117)) (node (node (lf 52231030431771) (lf 882782498684698636) (lf 52231030431771) (lf 52231030431771)) (lf 8781650092566125297862) (lf 16577781943) (lf 1135023662652096517)) (node (node (lf 8707655931444491223180) (lf 8117423161029972967450) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9224371956382669815962) (lf 3350935) (lf 954857684640202796)) (node (lf 11584834534455804051498) (lf 9076870068535266394310) (lf 3416479) (lf 8855355991966666555450)))) (node (node (node (node (lf 1335443) (lf 981901273039798336) (lf 1335443) (lf 1335443)) (lf 35738221977645) (lf 909421) (lf 8926003230)) (node (node (lf 14161240211) (lf 1022421580024102948) (lf 14161240211) (lf 14161240211)) (lf 15638012103) (lf 132507191877809) (lf 116557158711360)) (node (node (lf 88859811120682653817520134) (lf 999877188910776334) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 6107603027) (lf 9335178535360133824700) (lf 1135039056419192944)) (node (node (lf 131953275011240) (lf 7231979464182001549372) (lf 131953275011240) (lf 131953275011240)) (lf 2072797) (lf 3539285) (lf 1135009369000722484))) (node (node (node (lf 581639) (lf 9298140910026889052236) (lf 581639) (lf 581639)) (lf 4228341791) (lf 1958115) (lf 94567060111404)) (node (node (lf 5973155865) (lf 124807321157694) (lf 5973155865) (lf 5973155865)) (lf 8043708269824413548682) (lf 2007267) (lf 138546787123207)) (node (node (lf 12416524453) (lf 8117450179329202356244) (lf 12416524453) (lf 12416524453)) (lf 134704470204565) (lf 3195157) (lf 1135009369000722462)) (node (node (lf 93091568007182266614972436) (lf 8560280145480326545468) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14967062734) (lf 3424613) (lf 1080989262411497524))) (node (node (node (lf 9597722763) (lf 9298194960918998990938) (lf 9597722763) (lf 9597722763)) (lf 1613893) (lf 7315693645) (lf 125351036878853)) (node (node (lf 1548437) (lf 6936642381429482881036) (lf 1548437) (lf 1548437)) (lf 8707854109071898083468) (lf 8389566517) (lf 954876379760590926)) (node (node (lf 33538393350157) (lf 8117450180428713984022) (lf 33538393350157) (lf 33538393350157)) (lf 12765570287955625001034) (lf 3506485) (lf 1135026961187029022)) (node (node (lf 9076626847213796245654) (lf 990906273405534288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 107598678076771388835266596) (lf 3482023) (lf 9298140897932261146678))) (node (node (node (lf 113259295359110) (lf 1022438071625023508) (lf 113259295359110) (lf 113259295359110)) (lf 127007486189767) (lf 925807) (lf 102263507386426)) (node (node (lf 52231030431759) (lf 936825694213242892) (lf 52231030431759) (lf 52231030431759)) (lf 8781650092566125265038) (lf 16510779576) (lf 1026940568519524357)) (node (node (lf 12819243175) (lf 7010591500505180471332) (lf 12819243175) (lf 12819243175)) (lf 68725718605901) (lf 3162439) (lf 1135001672419377196)) (node (lf 11584834533905444192282) (lf 62129454243941) (lf 3359103) (lf 9298113878533520130106))))) (node (node (node (node (node (lf 548899) (lf 9298194943326812946490) (lf 548899) (lf 548899)) (lf 9224227824150620029082) (lf 16175145191) (lf 3506559)) (node (node (lf 5436219409) (lf 1022424877619511318) (lf 5436219409) (lf 5436219409)) (lf 1035941177349128326) (lf 16175194343) (lf 1080966172666970117)) (node (node (lf 8338730055520019054755) (lf 6936651389728249266190) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12396716465226540187664) (lf 2056411) (lf 1135026961925505114)) (node (node (lf 1071961176731369638) (lf 7231979450987862016036) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1810651) (lf 3539277) (lf 8855419034664868462636))) (node (node (node (lf 106501) (lf 1026940568519524416) (lf 106501) (lf 106501)) (lf 16980091067) (lf 909387) (lf 116557158711326)) (node (node (lf 116558232961156) (lf 1022424878693253158) (lf 116558232961156) (lf 116558232961156)) (lf 1663051) (lf 1085498367919390896) (lf 125351036977157)) (node (node (lf 8486322021408760414342) (lf 6936723450620822208532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14698569923) (lf 925761) (lf 1135001672419213342)) (node (node (lf 12550856883) (lf 882808886963765308) (lf 12550856883) (lf 12550856883)) (lf 6376087631) (lf 3277145) (lf 125351036977204))) (node (node (node (lf 79791760605869320014184452) (lf 8855392031758801862734) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 35738356228145) (lf 1859755) (lf 954857687928700972)) (node (node (lf 12550627467) (lf 1022439174357893188) (lf 12550627467) (lf 12550627467)) (lf 51132727140365) (lf 2023635) (lf 954875280114745420)) (node (node (lf 1400875) (lf 7305649325995941199894) (lf 1400875) (lf 1400875)) (lf 1098999269653250196) (lf 3211559) (lf 125351036977182)) (node (node (lf 31339772698647) (lf 8117504245614475083838) (lf 31339772698647) (lf 31339772698647)) (lf 827491) (lf 3408231) (lf 8855274924974350483510))) (node (node (node (lf 1155085) (lf 1022424876948422668) (lf 1155085) (lf 1155085)) (lf 125908377215173) (lf 16175177957) (lf 138547391594548)) (node (node (lf 12684796045) (lf 8117306059743079727116) (lf 12684796045) (lf 12684796045)) (lf 100949364644899552838074382) (lf 2007269) (lf 1135020364721520718)) (node (node (lf 90673421238059478307602444) (lf 8117504223624242528278) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 122610379350227) (lf 3277113) (lf 837764092583641132)) (node (lf 31339772813353) (lf 9003056068993060733092) (lf 3539315) (lf 927843783054721082)))) (node (node (node (node (lf 1597573) (lf 981896874993221696) (lf 1597573) (lf 1597573)) (lf 1548349) (lf 15638257833) (lf 126452897726469)) (node (node (lf 10134659219) (lf 1022439171270885398) (lf 10134659219) (lf 10134659219)) (lf 7047028807) (lf 1958119) (lf 1135009369739460666)) (node (node (lf 125905692598437) (lf 846754801177296910) (lf 125905692598437) (lf 125905692598437)) (lf 16174948559) (lf 8389566525) (lf 1135032458745249797)) (node (node (lf 1071961176328683662) (lf 8117450188125295378468) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 14832853197) (lf 3490127) (lf 9298239971626505338924))) (node (node (node (lf 1155205) (lf 1135032458745249856) (lf 1155205) (lf 1155205)) (lf 35738356244511) (lf 614443) (lf 126452763508766)) (node (node (lf 10134634630) (lf 1022425979681292348) (lf 10134634630) (lf 10134634630)) (lf 13893214411) (lf 958515) (lf 126452763508800)) (node (node (lf 3288670245) (lf 7674692292762348781588) (lf 3288670245) (lf 3288670245)) (lf 51133264076869) (lf 3211529) (lf 138546787024926)) (node (node (lf 12550824083) (lf 8117459208518689669180) (lf 12550824083) (lf 12550824083)) (lf 52232909873183) (lf 3473755) (lf 1080976068271767604))) (node (node (node (lf 1384581) (lf 9298140914424935563348) (lf 1384581) (lf 1384581)) (lf 11806208975238779568176) (lf 9224444023323630321834) (lf 1135001672419213317)) (node (node (lf 1269909) (lf 138001997561926) (lf 1269909) (lf 1269909)) (lf 100344827939107644646129676) (lf 1859795) (lf 1035940071326973957)) (node (node (lf 12550774955) (lf 8117414151631694954518) (lf 12550774955) (lf 12550774955)) (lf 5973270551) (lf 3457325) (lf 954875276826345502)) (node (node (lf 101717107957927) (lf 7674737355146901635140) (lf 101717107957927) (lf 101717107957927)) (lf 1859779) (lf 3178857) (lf 1135007169977516086))) (node (node (node (lf 9887797121270329483268) (lf 1022420479036063758) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8412670170696942895236) (lf 16980484325) (lf 100064618348598)) (node (node (lf 34636696870935) (lf 7010609501709550452748) (lf 34636696870935) (lf 34636696870935)) (lf 122609573945487) (lf 16443547861) (lf 1035944471454072916)) (node (node (lf 130304007577765) (lf 7010609509406131847194) (lf 130304007577765) (lf 130304007577765)) (lf 9224371956933029675162) (lf 3473723) (lf 837764092986343468)) (node (lf 12416630952) (lf 13208364209916567371846) (lf 3219847) (lf 1035930175722225722)))) (node (node (node (node (lf 1204363) (lf 954876376337989696) (lf 1204363) (lf 1204363)) (lf 33539064504365) (lf 16175145161) (lf 102263507337246)) (node (node (lf 12013723795) (lf 1022408385884373028) (lf 12013723795) (lf 12013723795)) (lf 5973352521) (lf 7584161873) (lf 113254932676613)) (node (node (lf 1026915284316102788) (lf 8117423154432903200782) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1080978823360118984) (lf 1139548161054703804) (lf 1135033558861054054)) (node (node (lf 11216124835161333628944) (lf 8117450194722365145136) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 1810645) (lf 3424597) (lf 102258876825652))) (node (node (node (lf 122887) (lf 8855392030659290234956) (lf 122887) (lf 122887)) (lf 4362592287) (lf 2056429) (lf 138547391594526)) (node (node (lf 5972893719) (lf 138001326473276) (lf 5972893719) (lf 5972893719)) (lf 14698537163) (lf 1666395640378834994) (lf 131950455947328)) (node (node (lf 12416524455) (lf 8560136008302017871892) (lf 12416524455) (lf 12416524455)) (lf 102762974708232082422267924) (lf 3195149) (lf 1080963973643681822)) (node (node (lf 33538661720085) (lf 999902477678215228) (lf 33538661720085) (lf 33538661720085)) (lf 778271) (lf 3514795) (lf 1080980466318344244))) (node (node (node (lf 1138699) (lf 9298239993616737894484) (lf 1138699) (lf 1138699)) (lf 13624729795) (lf 7584194637) (lf 4295393285)) (node (node (lf 12684845205) (lf 1022438075651555408) (lf 12684845205) (lf 12684845205)) (lf 8707800064226900869260) (lf 2007157) (lf 1135019264605519877)) (node (node (lf 12550758539) (lf 8117423158830949711894) (lf 12550758539) (lf 12550758539)) (lf 1549287205720621080) (lf 3375413) (lf 981901273039798302)) (node (node (lf 101717107859607) (lf 990899676335767620) (lf 101717107859607) (lf 101717107859607)) (lf 107598678076773038304280612) (lf 3441003) (lf 8855392018564662329398))) (node (node (node (lf 1171471) (lf 1022424877485293588) (lf 1171471) (lf 1171471)) (lf 6912860231) (lf 16980484269) (lf 1135007170581987382)) (node (node (lf 34636696838159) (lf 8117450174931155845132) (lf 34636696838159) (lf 34636696838159)) (lf 8191291231262545068174) (lf 16443580601) (lf 1135023663256404052)) (node (node (lf 8707709976289488486540) (lf 8191237158922709663770) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1810525) (lf 3375425) (lf 981879282807078956)) (node (lf 11584834534455804051482) (lf 9076870068535266394278) (lf 3441021) (lf 9298077849736501100602)))) (node (node (node (node (lf 1597587) (lf 1026937269984591936) (lf 1597587) (lf 1597587)) (lf 68723839311925) (lf 893027) (lf 9060220958)) (node (node (lf 7748434236364146507923) (lf 1022424878559035428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14027399365) (lf 132507057660081) (lf 116557292929088)) (node (node (lf 15503532199) (lf 8191345238716696985614) (lf 15503532199) (lf 15503532199)) (lf 745555) (lf 778303) (lf 1135039056553410672)) (node (node (lf 1466419) (lf 7674701321951836094524) (lf 1466419) (lf 1466419)) (lf 139103053717709) (lf 3408215) (lf 112155286831156))) (node (node (node (lf 1171591) (lf 8855464088253328293964) (lf 1171591) (lf 1171591)) (lf 4228309023) (lf 2056431) (lf 94562295316485)) (node (node (lf 1269787) (lf 1022425980218163268) (lf 1269787) (lf 1269787)) (lf 42336231399437) (lf 2007251) (lf 138547525812288)) (node (node (lf 15637749925) (lf 6936669408524805292054) (lf 15637749925) (lf 15637749925)) (lf 1098999269653364932) (lf 3211543) (lf 112155286831134)) (node (node (lf 93091568025196665124454420) (lf 8191237178713918963774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1827037) (lf 3457381) (lf 1135032458745249844))) (node (node (node (lf 10403029131) (lf 9298239996915272777818) (lf 10403029131) (lf 10403029131)) (lf 55531042086981) (lf 7315693613) (lf 126450682724357)) (node (node (lf 1810581) (lf 8117234002149041668108) (lf 1810581) (lf 1810581)) (lf 1695823) (lf 7852564565) (lf 981897977524863054)) (node (node (lf 33538124849165) (lf 8191237156723686408214) (lf 33538124849165) (lf 33538124849165)) (lf 12765570287955625000986) (lf 3522869) (lf 1080989262411497502)) (node (node (lf 9076653869361651826838) (lf 999920069864292440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 134705812644005) (lf 3359091) (lf 8855464076158700388406))) (node (node (node (lf 1140973581) (lf 1022407285433204758) (lf 1140973581) (lf 1140973581)) (lf 927851487757353094) (lf 7584211023) (lf 102263641604154)) (node (node (lf 2617548835) (lf 990868890010189836) (lf 2617548835) (lf 2617548835)) (lf 8781650092016033906830) (lf 135256306679992) (lf 1035947767908483077)) (node (node (lf 11879637135) (lf 7231970443788607258660) (lf 11879637135) (lf 11879637135)) (lf 68725718556749) (lf 3375437) (lf 8855355984270085161004)) (node (lf 105016045559987) (lf 13282160193960348811304) (lf 3383707) (lf 8855419042361449857082))))) (node (node (node (node (node (lf 1138821) (lf 9298239979323086733370) (lf 1138821) (lf 1138821)) (lf 9224227824150619963546) (lf 132506789404873) (lf 3539327)) (node (node (lf 1204243) (lf 1022425977131155478) (lf 1204243) (lf 1204243)) (lf 1646665) (lf 16175194319) (lf 1080966174076698682)) (node (node (lf 1351717) (lf 8117243010447808053262) (lf 1351717) (lf 1351717)) (lf 14027448525) (lf 2056379) (lf 1035953265466703877)) (node (node (lf 1071953479747289230) (lf 855774095059959844) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 121510733455565) (lf 3408207) (lf 9298140892434703007788))) (node (node (node (lf 172037) (lf 1080983764853276736) (lf 172037) (lf 172037)) (lf 16980091053) (lf 909355) (lf 119855693643806)) (node (node (lf 3691241495) (lf 1022424879364341808) (lf 3691241495) (lf 3691241495)) (lf 5302231115) (lf 1085498367650955440) (lf 125353251864640)) (node (node (lf 2751782949) (lf 7010609506107596963860) (lf 2751782949) (lf 2751782949)) (lf 14698569875) (lf 3416479) (lf 102258474123294)) (node (node (lf 12282388643) (lf 8117450201319434911804) (lf 12282388643) (lf 12282388643)) (lf 778331) (lf 3359067) (lf 126450682822708))) (node (node (node (lf 1106053) (lf 9298113889528636407886) (lf 1106053) (lf 1106053)) (lf 4362592305) (lf 2056395) (lf 1035922479140667397)) (node (node (lf 14698111115) (lf 1044959921273897028) (lf 14698111115) (lf 14698111115)) (lf 51132458639373) (lf 2023603) (lf 954875280248963148)) (node (node (lf 3959791659) (lf 8191102048734865047574) (lf 3959791659) (lf 3959791659)) (lf 5973368903) (lf 3309863) (lf 126450682822686)) (node (node (lf 11437260579666835947558) (lf 8191291221909447508030) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 843875) (lf 3424615) (lf 918834384642506806))) (node (node (node (lf 42334217707533) (lf 1130511268005314572) (lf 42334217707533) (lf 42334217707533)) (lf 125908377247941) (lf 16980517101) (lf 138547525812276)) (node (node (lf 14832607373) (lf 7231916387398939181068) (lf 14832607373) (lf 14832607373)) (lf 122609573945547) (lf 2007253) (lf 1135020364855738446)) (node (node (lf 97318390292645) (lf 999881586957287446) (lf 97318390292645) (lf 97318390292645)) (lf 122610245066907) (lf 3359035) (lf 94562295382060)) (node (lf 31339772813337) (lf 9003074083391570215076) (lf 3252619) (lf 954865381221597242)))) (node (node (node (node (lf 1138823) (lf 1026932871938015296) (lf 1138823) (lf 1138823)) (lf 35738222026805) (lf 16175145189) (lf 131950455947269)) (node (node (lf 10403094675) (lf 1022421579353014298) (lf 10403094675) (lf 10403094675)) (lf 5436416069) (lf 1958095) (lf 112155286831109)) (node (node (lf 774711505958748292) (lf 8117414147233648443406) (lf 774711505958748292) (lf 774711505958748292)) (lf 14027432137) (lf 8389369917) (lf 1135032459349426276)) (node (node (lf 1450033) (lf 8117504231320823922724) (lf 1450033) (lf 1450033)) (lf 16980353243) (lf 3211601) (lf 100059853537332))) (node (node (node (lf 1220741) (lf 1080990361923141696) (lf 1220741) (lf 1220741)) (lf 4362592315) (lf 13355938164704931299370) (lf 131950321729566)) (node (node (lf 12215050374) (lf 1130512370738184252) (lf 12215050374) (lf 12215050374)) (lf 13758980291) (lf 811091) (lf 126452897726528)) (node (node (lf 7046766629) (lf 846758099712180244) (lf 7046766629) (lf 7046766629)) (lf 51133264076821) (lf 3227913) (lf 837769590141796382)) (node (node (lf 29140480991253) (lf 936852082492309564) (lf 29140480991253) (lf 29140480991253)) (lf 6376087583) (lf 3490139) (lf 1135019264605519924))) (node (node (node (lf 1646725) (lf 8855464092651374805076) (lf 1646725) (lf 1646725)) (lf 13356277955) (lf 1941613) (lf 1135001673023848492)) (node (node (lf 1269901) (lf 1022438074980466758) (lf 1269901) (lf 1269901)) (lf 114912724082885) (lf 1859763) (lf 1035940073407561804)) (node (node (lf 1400995) (lf 8191201127926667378710) (lf 1400995) (lf 1400995)) (lf 6375923735) (lf 3506477) (lf 981896874993221662)) (node (node (lf 105015777091751) (lf 8117459212916736180292) (lf 105015777091751) (lf 105015777091751)) (lf 1859747) (lf 3309929) (lf 8855355989767643299894))) (node (node (node (lf 11610988683) (lf 1022424877082640398) (lf 11610988683) (lf 11610988683)) (lf 8412670172895966150788) (lf 15906676941) (lf 1080963975053443126)) (node (node (lf 52228882915351) (lf 8117414146134136815628) (lf 52228882915351) (lf 52228882915351)) (lf 122609439695047) (lf 2023655) (lf 1080980466318344197)) (node (node (lf 103915728511117) (lf 8191201130125690634266) (lf 103915728511117) (lf 103915728511117)) (lf 9224371956933029609626) (lf 3506491) (lf 9297996777246626889772)) (node (lf 33539064422427) (lf 13208364209916567371814) (lf 3375485) (lf 1080966172667019322)))) (node (node (node (node (lf 1335435) (lf 1080977167783411776) (lf 1335435) (lf 1335435)) (lf 68723570860085) (lf 16175145129) (lf 102263641554974)) (node (node (lf 14161207443) (lf 1022418281489170468) (lf 14161207443) (lf 14161207443)) (lf 13490512069) (lf 7584161841) (lf 113258757996608)) (node (node (lf 1368103) (lf 8191210130727875624974) (lf 1368103) (lf 1368103)) (lf 1728595) (lf 1139548161054572732) (lf 1135033558995271782)) (node (node (lf 16174686381) (lf 8117504237917893689392) (lf 16174686381) (lf 16174686381)) (lf 16980353229) (lf 3473749) (lf 918836583665713204))) (node (node (node (lf 188423) (lf 9298113888429124780108) (lf 188423) (lf 188423)) (lf 34638576148511) (lf 1941707) (lf 138547525812254)) (node (node (lf 3825410069) (lf 1130531062436134972) (lf 3825410069) (lf 3825410069)) (lf 14698504387) (lf 2023669) (lf 138546787123205)) (node (node (lf 15637749927) (lf 8191210134026410508308) (lf 15637749927) (lf 15637749927)) (lf 102762974726246480931749908) (lf 3326221) (lf 102258876825630)) (node (node (lf 93089501971846011145191444) (lf 1044938474623008828) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6375989279) (lf 3375461) (lf 1135023662652096564))) (node (node (node (lf 1006739467) (lf 8855464095949909688410) (lf 1006739467) (lf 1006739467)) (lf 14161600707) (lf 7584194605) (lf 8926003252)) (node (node (lf 14832607387) (lf 124809334456408) (lf 14832607387) (lf 14832607387)) (lf 8707854109071898132620) (lf 8389566565) (lf 1135019265209892940)) (node (node (lf 1417261) (lf 8560145016600784257046) (lf 1417261) (lf 1417261)) (lf 1794139) (lf 3424565) (lf 1080980466318344222)) (node (node (lf 7010591510958326464662) (lf 8117504250012521594950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 107598382910851810972958756) (lf 3457387) (lf 9298113876334496874550))) (node (node (node (lf 9961376916589078724614) (lf 1130511268542185492) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 98531217785703672605851654) (lf 15906480301) (lf 1135007170716205110)) (node (node (lf 52228882882575) (lf 7674737324360576057356) (lf 52228882882575) (lf 52228882882575)) (lf 8781587041621250719886) (lf 16510779624) (lf 1135023662652096519)) (node (node (lf 8707709974640019669132) (lf 999883785980543002) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 51133398294605) (lf 3547567) (lf 1026915279751872556)) (node (lf 11584834534455803985946) (lf 9076870067985174806694) (lf 3473789) (lf 9298086856935755857978)))) (node (node (node (node (lf 1597603) (lf 1035944469373550656) (lf 1597603) (lf 1597603)) (lf 68723839311917) (lf 893003) (lf 112159112134686)) (node (node (lf 1220629) (lf 1130511269615927332) (lf 1220629) (lf 1220629)) (lf 15638012101) (lf 132506789224625) (lf 119852807749637)) (node (node (lf 127005875314855) (lf 6936651393026784149524) (lf 127005875314855) (lf 127005875314855)) (lf 14698586323) (lf 210014103650366) (lf 837764092583575582)) (node (node (lf 3691421747) (lf 855787289199493180) (lf 3691421747) (lf 3691421747)) (lf 16980353237) (lf 3424599) (lf 113254932676660))) (node (node (node (lf 1237127) (lf 9298185946023162839116) (lf 1237127) (lf 1237127)) (lf 12819325111) (lf 1958091) (lf 94566925991980)) (node (node (lf 50031738740763) (lf 1022431477776384068) (lf 50031738740763) (lf 50031738740763)) (lf 51132458688525) (lf 2007219) (lf 927853682350473292)) (node (node (lf 12416589993) (lf 8117261029244364079126) (lf 12416589993) (lf 12416589993)) (lf 990909030104334484) (lf 3277079) (lf 113254932676638)) (node (node (lf 93091568025198314593222676) (lf 8117459209618201296958) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1827025) (lf 3506533) (lf 1135039055815114804))) (node (node (node (lf 10403045515) (lf 9298240002412830916708) (lf 10403045515) (lf 10403045515)) (lf 97926090784102505085681668) (lf 8389501005) (lf 131948911951877)) (node (node (lf 1548429) (lf 7231799293808627335180) (lf 1548429) (lf 1548429)) (lf 44535523106831) (lf 7852564533) (lf 1026933971449659397)) (node (node (lf 90671650296583557193433100) (lf 8560172038198548529174) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 12765570287955624935450) (lf 3408183) (lf 1135032458745249822)) (node (lf 9076653868811560468630) (lf 128108474179749) (lf 3391859) (lf 8855473083357955145782))) (node (node (node (lf 5435957263) (lf 1022420479572934678) (lf 5435957263) (lf 5435957263)) (lf 8486430125394151096454) (lf 909415) (lf 918836587491065914)) (node (node (lf 11208532131) (lf 6936642382528994508814) (lf 11208532131) (lf 11208532131)) (lf 1712209) (lf 16510681272) (lf 1080983764853276677)) (node (node (lf 12819243151) (lf 846766895805202468) (lf 12819243151) (lf 12819243151)) (lf 14832853205) (lf 3440973) (lf 9298077842039919706156)) (node (lf 105016045559963) (lf 13282160193960214593576) (lf 3408255) (lf 8855464078357723643962))))))
set_option maxRecDepth 524288 in
private def p16565 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a1c1fc8405087a00c401681ef0e2a11fc25785070d161414381802f005a00cc1e284cb088e12e416a86d708b60aa41a186f509ba0c6c12e837707a616dc2fe85a70ba217741b0842f03e212d20f7c523087a00b40188a870b4a11240f784af893e05cc188802f006610141e285050996141c25c84af08b61304381868b0e2a193c154814708fe10bc2eb85db0b5a0c341a186e50dea0eac51b44c188b600bc01983f9078a141426585070972135c26085ae8b47176c2de44af805e00cc1e286cf0cfe1b5c32186c908fe051c22c84d704320c341a186bf0b460eac1558379142612ba0f7c43d005a00cc543840507f2169422382d503de1ae22d7c3430b471a0c32286c50dda1ba410c814708fe0aa41bd85ae8983135c22c802f005a00c401983c504ba0df41e9886710ee227c2dd85e90bea14440ae81b50c7107be26b8459005e00cc1e285050996141c25c86a10cf61ab4348847f05520dec1a1869b04ba0c6c1e985b70b7617f42f485a70ba217d41b0842f03de144221ec5a311262a1c20b85a5098210f402948c9847a1f022f3c47f07d914be2f3852f008922d61828a89008922062dd85e90be910f621e84a509ae116420283f9078a132c22384b9007a010c17b8881041a22bc42c848104ea23244668a670b8617f42db85ef07a6144412d837505820cb4168833d0d8d177e2f985df096922be29186969103141c44088af0a4619f2457c213043219060cb8640910300fc02188b5115e0d3444045a3950e224c2d146a98bda1db410b87668bdb086411087948b47127c20b8449087a1aa402943558056028e19883550146168c29dc5ed0a75216629186ae86ab0a441aa46a9807a01040c344c1898212e435484fa8ac317a42b046a9950e1aa420b8893089210f40298a1b10b122de26f85e18bd2178425a46a9950e169444986a89147051c1088a308d53105c20284c1097213ec24f83f9078a1414223843d150a014c50b822b02fe1c5c17b847f0d52147c53f86e68b1f163c29ac5ed0a691aa61d3870500a5169644984c9098210f428384b90d52169420784a307c213e409f803300a6286c02183f5116e148c33e86af1146085c32c46538426194a45bc43d099213041fa80430a0e1c5c34686bd1146083c33348a3916e228c1f588ae8b4b224c21e8a810b4a04fc20b84a29127130425c841509ed216601e81868b4b1694387871100a51aa626084b909f6224c42c8a87028610542d2c5230d4e014c29186a88a630d5402285310b492a2629785e70b212a1e26084b909ed2a16224843d1436014c01e818c9127132421e85070972103c25183e302d208a242cc0d10a0e200428288590ebe02fc1d7843d112608a4541c19714412a0626084b909f529fe30185c914cd29f6213851e94f720b4230877694f3051c10c81f694ef065c05dc489031102ce05980bb06a129d6281839f13d529ce12b827c868b077c04980ac867f0cfc25e834493e7088c4f94a71835a06ac1594a6f8ae215dc2d84a2f8a0a28ba516c5031459167e2f4859e93bf0c7c4ef458788fa0c04217858705c129b62da858c94d715dc2b845c98bb61722518c239146128ce1e38a3294d3110c26683708397029c0e54a6784ea0fb2532c4670a29298e18482f694c30ab41684a5f85620c7c1c38370947f141c2e9820913ce06ac0d68a3e93cb14c402245d38a0e112c0a9815513c9161e2e985f30b0d297623484a094b712242524a598bae10ba523c46b056a291a52bc3830a2e12f41b54a3d8a0e13440d581ad147a0dca2f8c50706da134410545278a4e17c252ac1510899294e13382d0948b29142cf4a4f88ee293a528c14d0446293e0388174949b17f42d34a4b89d60e7c28b4a4989d60d02191c32106460082523c487089929162f4860087e30f1c1f844af8b4e17441ad84af085d14ae29585d1085d16be288842f0bde17f42e845298a5216ba521c07102ed29062f985a8947f0ae451ec2b700410ace15982af0041280650085a8946b28d43004a3b879a0f3c0104a398bee16062ed8580946f0c6c1bb835a945328a42fd4a358bd2171a519c27507e128c60d181f2945f13ac1c48512945b0e4c27585129457169c514c5fd0bdd159604680a483d307a402285650a6317642984a27849e09fa512c031026603fc0894a2383a207b24f0c4f313c128861df84a4943f00bc0294a1d81fe043a177c0ff02210956177825504f9286e020813500a528660a484770562113250bc0430536014a0b7c16f033515062f68540801701040054a158266010407f81248017049400580528af717ac2bd430f861e014a256ca1106be07d42d384ad142714ac2f785109423159c2b7852b0a5217bc2d7835d06be12ac20f8510941f140c23684e90a29283611e851e9417282c28885ef0a56159c2ee81f3085612d2505c41d084212d40f98a098bc217a42b54a07863e0dfc4fcc505077227e2502c48f05f9280e2fe85669403149c2ff49e393c60dca4ffc99b11da0b0c4ce49f5878a137c22e89f493fb140c23a822709c614524fdc3c907c127de11789f693f30ad41b545698be615a24fbc1a103e527d608483da93e7053410349f186360de41ad49ef817e07da4f6c5fd0bf527ae275851a93d314a430249e786e2134410449e586e2278e1928327004127861e5848d02460fda4efc38906d5) (q (ReplayFast.packedGroup 6 0x138c1cb84f9089e11b423983f90fba1f3c26e85ed84ba0f4a2f5c4590a210bd621f82f48bd30e0c1b543978a260e5c51683830f9e1f543ec85e7855228da023c4df008d00ee01d86388b0f0a9c2c34345828e19120f4c1e90689179628289e28bc700c450e45dd8a0a295a2edc50713cd176610f85ec8147131405145678a0a159a2e7c3c70bcd170e09f80528b7311dc52143d3878a0f4a050c02701410fb61e383ec821700a4085425f8056097a034c02500d101ae012806a80db009403640a9806e02a203bc03500ed01e601a8078823700e408d41198072046213bc03b04ed16d62f985b88a6717f429945778bfa170a29cc5d90a7115762bb855c8aa315dc2a845a18b6a16822ccc5b50b31160e2da85828b77176c52c45578bd2155a2cac5e90b2915e62f485ba8ae715cc2bc45b38b66173a2a3c5b30a8d150e2f58542896b179425a45d58bc612d2299c5dd096910be2ea842e808b14cc022452d8a5a01122b8c5710aee181c28f44b3875e08ec05f81f5096607dc21684270a3e16a62ff85f30b520d8a1eac3c507a90f661e283d887af0f141eb43db878a0f6a030c03d00c112be1e584ae8ddb11dc52841ef8a0607ba374c04314e51b9628389f28d9f052453b46c98a062992362c50313d51afe2818a4a8acb00bc2b246ad8086289a12ac04304a90bbe09982ee824b0104092428180860a02142c043050909fe021827e84fb010c13e428380860a0a088c03102210dbe282836e86db14141b6420b8a0e082a1b9c50506e50dae282836a86e314141b8468b8a0a277a28bc5030a2d04161e7810487ef0f2c1fb40ad807e02b2057c03f015d01ee01e807a80e700b403940a5805e0292055c03f01550f8e1e483e287cb0f241f243f587960fd21f9c3cb07e5043e018810e822b00c408a41138062044a135c03304d509a6019826884df00cc137426d806609b2138c03304e1080e2838202840b141c10242078a0e081a104c50704110f9e1e483e68a37140c28d45198a06146228ac5030a29144e281851285d300f417446838a0a297a0f8c46503e1174623585d08cff14145344645843202fc50889ee8c730a2445a425785020f3412b84d286ab02e41aa458d89060b8c28f89e90b190ba6174806180c201ea2c5c3cb0246162a30dc4e5081e13da2fdc45d021205822ebc4e509ed16f627384fa8a03139c1a144ff89fe12dc280456789ce0c7c269455583d6014a1f7c27510610aee48b89c705be27020f4c03f0082077a0f3c4e709ed05164f685b6816f02dc0f440a3897a13ea023c3c50b6e15541ea81b907f2078427c40238796162a005c00b0bae195a005c5d10912051401981f109b6175c353863f08b20884084800b0cf606840a380230bfa159c0f9823b0c35008e1e285b70a920f540b083f9031e128a005c5d103de175c0a2863f006607c43538109057619ac02681ed001600bc0118009008e00c4055861b047a24844c2897b1286079c04480a3130d002e02681ef028a175c01981f10d4e174431f8109057607b4335845909b600240238031009e02ac2de83ef0796225c43e800b038a22522dec61b0012011c055866b078a0034018804d009e13bc356800b050211fc05383b51282251450683eb0c06168c1ea43ef8bae186c0f78145006607c435385d10c7e042415d804d03da19ac22c83c509b60fbc356847f076a28342fd85fd0b6e18e41ea42bb82a2122401881a5047e080c10580c901ae1a842de82bb0d2211341bd88a085771a840168007001a00c401985bd05761a44186837b131a263c16188e48c8715642a6c5db0a990fbe244840507ea05ec1f7463987f213fa2ebc523028916f6016803306220b6a2d3c2ab13e1162e20284ef095d10f6243830d09490fbe20284850945076618e83a706b906162ed858a828b051421e83f9006607c438786b90ba2193c0c286750cca04242d341858c9e1ae401886650212086c44c8229047e226c11a8634828b00cc0f8870f0ba2122421e84050e2a07bc2eb86650d72193c22e83f9078a137c2d3821b07aa19d42db85bd03b217f42ed818f0ace170c2ac847f07de045c31c8185028a05444fb868a8c7308fc345824b034206e22d3c45d078a137c10d819f03c60f5427ac1b906d316f42ed855883b313c435c864f08ba0fe41e281d90cca137c10d83d50b6e16ec2fe85e90b4e152c0b08145085a051c226868b034a08fc10584d3017a0da418b87030c6a0ebc1b141d989e211741fc83c5097e135427a83d50cca16dc2dd821b0bfa17a42e1854b02c2109c0a3868b047e076408b83ee8baf1744327803303e21c3c08486648b5f00bc01985ae8ba300b40188197029205ca2e3c5bb0bd2152a2d7c395067d130650484b4897312ec26184f6887b00cc0f8870f006207bc21e84bf09ce1bd433284b90cea130424484a309421ae40cb864f04360c4436b825d12fa03441148151047e082a2d2c48902a208fc0c6458986221282260c6650212193c0cb84c0899717f42b381f2898300b401884a3088205ca25cc43d009a070425b81ed09fd12be24283f48893280c2ba443d887a1b94223c487061a128221ec3b10d72122424184a105fe0c4436b82a7087a0b842c685b50c0a13dc278851f046619d221ec4f709de09d438a41f1879207c21f0c5c70bd216220f8c4e5081e0f820f7c4490b4a) (ReplayFast.packedGroup 6 0x2a5a035c05700fa01aa574c0fd02312b9e14f826c95cb093c14b826895c7020c161806a80b301640354ae18286014a56fc38b026b0c7c1b84011826a07b2007c40f08ca128a004c0090022014a003c007001e014a1efc29f07bd178e09985e284a713ac28b416584a609ba0afc15f0842059256ec01b01492b6e00f8112812f025c0564ad9828604ec1f14ad785e2233256ac47509762b4e113851495a316d42e24ac9888a2b22567c22f04761ca2564c177159205d2054c0b1011202a2085c1b502152b36018802d02ed2b2e02c806895930f241e78a92893f127c48b4ac781160d5246cc3c9079e2362562c42d06c12b0e0cc814309452b062ff856903e9270626184bb1381236609d811291a3137c1e881b8911b234446c834d11192afe0cb84a2957b16c453581f49577089c55cc4e90a35030e06380c300412ade218843903112ad609a81248fab13ac3ea4ab387ce04f44fd449d88ee05da24dc49d0936113251ec4d114791796225815302aa1792558c31d06c5299e09d81149427006c08944a990ce0dec50944a7895210c4253458988d21622364c3c714cd0d9e27186c886cb13441b283670ba6082a557c19f0a6528f61b982b9147929962788a64873b0e743624a658a0e2992556c2b505e5080e0d28202951f2a3c0cf84b49557168c2d642c987a60b24554c5830b7d2a9e09e8114954b0a7c138498b931a0cbc4c54321898a0c8427b829f04d52a8e301818505c12a860a381f294c3099c0f84a37860e29822b9c3fb07a513f626284fc8a6f032434142fb882e002c0294095812e025426942db946e1062169c2db086e0b4a17ac2f505f5097e12f85730a6d0e1e1588386953f12dc2628340953b10c421f82d6953713cc246812307e9077621b844b02e1075e0ee84c703ad2a66009805287bf0f7c1364a978132134a1eec3dd02252a5602d807a952704e40894a9182760442547c19f03c606e2546c7ab0ef608543f8476b8f3608443b5476f8436083c3b74a8b80b601ca3b2c39913dd1aa618e8319109916ce0e981cf095d07460e880ae87ff01142d983fe821703f4085416b82d604422ecc6a90bb2084c10e8764950b06945424a898a46209a53bc23114ed261626c89849487116c5214a878342083c0fa4a85847e2a060a8820a94ff0aa41664a77814e29ca06bc1a5047e035a049c093015929ce0f1819f0391035e0a880d694db0534111820294d308ec3f74a65834a134a52fc10909be0f5252cc42d03f5295e210851094a705240ba4a5182920622525c1090371282622f8a08948b0c6c1ae4a4384ba0f6a51fc42906b527de26d846113ed035e10580d7040528de27783f6944f11fc4f98601141928760cf84db13e5285e2418a0c9427117c4c349218636067c2708a1306b6109421489211419284e2d585290bc218142118a0c941311843be49f7844214424f9c3c70bc122d60d181ca896b157425a47cf84461f3a338c475044e146a337c48f089917ce0a8820883ff22d40ff84ef0be619c433784f7081a014a3e9c4ef0fa522562018894916b22d427187e093df11dc03882d686a329141a847d388061f4a3efc31f06791f660648a3e8fa712341f947cb8b3217e23e2c2b1070203241b84735849e09f22f9c40b09ed0c2e135833c83ff07fc2f988b50fc20b9627183830a2e144c21b87ca83ff07fc3ec82e5061617cc1e1839b116a1f82172c7d305561cd41d687df090209d418e88b50fc2138c3e285ad0b5614a40c2859f0c0a0b941a980f50a3d27ae23684e90a25270614d84f684c711bc13189fa928308ec0d0851f1243177c2ff439789c613ea0ffc1ff076a1cd20ffc5f30fbe1cd40ff88b50fc20e5c3ec82b5070617743e5c0d106dd0e5e45a87e109c625020ffc7df08fe17cc39a87d3050609d445a87e109c61f2c11a851f1382180c30085ff048206142cf8a41072e248421b87d90bba0e0c0ff836e92430c7415582e506a603ac4904917828610623e7c14d041117ce1d185f30fbe1cd43e5847f0a4608d43f0851f09c617fc5208397086210e423987cf13d60ee43ec831d122d27ae1d1847f0f961cd411a851f0c0617240c287d304ea0a9c1f882e5022e01d40c389e9827e07b22e5c2ab063a17142e58a4114da16841b182e501d60d4a4f3c4b7098a0e541a049e38312062c0a7812493bf054410149c78212011a44ac46f112917b622d85ec931f17fc52085e6930f28ac288498588c214424bdc307055a11bc1c88a528f8b248405f87c5044a250e1cd851692430c741b181d905520dd43e788e588e6144a466c05f00f51a2e21b85128be71cd41da87df11ca11fc39a89210fb222d43f084e3119a0e0c28f85130c0617fc21b85a314821a2c2f949218fbe11fc39a831d116a1f8427188cd124123961d187df0e6a22d43f084e311ca0ee43ec894188fe233418e89218a3e17fc520839708e61f3c48bc2a906b60d8c1ba80bf0a2e08943e248e587461cd43e9848104ea2334450851e919b08d43e548b58a461f2a450c6030b92173c44fc3f909fd0e1e1c3889b863e0daa44cc1a103f5225e23784ed112b099c4fd489388da28b22f4c2b50bd121f623985148fab11cc1ce85128be71f541b584c50be521de23983a10a25219e18e837b05520d6a3eec13902291c5623684e90c8b0e6c2894639863617f6155835a8be7))) (q (q (ReplayFast.packedGroup 6 0x28fc518816103722da40de822f07b60a4c09880b6895b2c6c25641c783c6071a45acb6f0c0515be11b88b483f70e9c18e856f14b207ec2ff8a7c96eb0ed428f4b7387f21b221d6c20d15e106ae1d6835e82a706ac0a9820a96e329344f6835f084a147a519c48114652dbe2d18a4294a708ec1db851e934b24bc19989a486c70c7405f836284ff0a6c13f42d588d6294a073c2d101ce0b521c6c2b107192db61fc858896d7121c1794b6982c602040b04b678b4617b21b9c373077a0dc25b2c0bd028e08ec0fb4b638662249a5b0c31b04ba0ddc19b438d871a0b422ddc483054e16ec301851e963f097458f8a428983068c2608a3096bf0ea44334805870a27e2401c39900e211dc157433b874e0cec0ec47ed900a0e6c3f6852515fe200a5aec5e71556290a5adc3110b4d0d0e19e80dd06852d661508ae0900b201429187ec96af0c7c5a9c37f06d52c4e233864589c61912580c19f09c2177a03bc05700ed2bfe2338ae789c6144a54ec4f103d9176e2ed838f162519be0648b24887b11ac21e415182a219ba24ac39f157106660cc849494ab141c52a4a198a0a286252fc50515fd290e26e8a428bdb13742f64a3f88ba297a2edc38f044a032410484bf16a6176a27ac45d14be042427a46c5873e089c23a86c490730de41be883882e7065c0b949f188ea2c0220ec31b06f228fc288841d083e17842d589f0855f0c4416b82d3153a0abc573858896ab12242c443e788da0f9a5a9c4370a350d8611b8360849f093c1354a598ad2290452c4abf88d6122455f4b51890e0bda5a7c5050796123450c4a5994b20d8a341c0bd0d05263e0a384570b7517f64c7851e87571a2c1d585fc8c0f029c3ad45dd870617722b7ca6b0c0e15bc294831d074e147c2128362887b065c21e4b4d8912061a52bc48714ad1a2e24183ab0a3d0dbe1b6836f097a1a2a5a5c4830762147a5a4c149030d05b621b843f0945059e0b3816d08992c6618884a6958b12242504361834602fc58c836115892d1e25e8a5d886e0dc2504c13f143d125609d8495141128fe2fa85ef0bc2293451f4a57861229724f1c5690a4e295c0f94137830604dc4f14ac5958a07ea58cc237034602fc58c43f389e60fca5a2c1a103792d0e0848a5f16830da40de4145828a0f6a59fc23b14e12cf611d8b3d14e2108c2604b3d84760ed421585ff0a3d2cce1128b32967711d428c4b39940616da58ec4d1163a0adc1b94b0395922c0c1b540c7818e0ae41b94b2b88d605d2515ca2b16552cde13782a294170df45054b1d834e2c720a7c149029d2cd614e82f296670e3c28b84bd097e03241c7820908960dc2598ca0314e110ae2b4842a895f13cc2574b2f8a0a122450c45fd940217f252ac48914a92b0e2448ac2965b12ec28a4b138192174a215c42b0bbd293e0a48a4e961702fc5894abb844a277a1f3c03300620f9a0b9c14914a22c2c54a80ff02e51d9615882d68b4f0ac43b2440188022a6a1f9c48b07e512c618c89f284ab2aec12a8ac8885710ac25881f2874b0e942d3420182a2082c10381ab035a080421f82b9056e2c2c020802096570de452244fd897a13f248ec4ef07e5163e075891c8607163c1814b2984462a4a593c02700560cda082c1a702092c9615a83b906dd2c8e2cc855a9643172436443d388ba0f4a58fcaa914ff0ddc53f4b1d835200820fcc0bd03f12c6e21681f695ff123c15a844c91fb276c16188fc88532bfc58943618ad60d8421485e0811f023c0524b198b5616c42f08a6b085607ea589c3771625172e13a85cb0d912c5e15682d684231cec1088724962b0a9c1664b1386360aa41b04b1186d206fa587c5330b6d0946128826e961b100c1fac4ef07e9277e11f89de87c70944134432989ca100c3e983e307ca0a5c127846f04d1096612c83288be317c4225836e840313441008370961701ec0c64a3d803201ea1f8c48104ea172c1f845e58bca28f410540cb834a2a14065832503d204840104b0988d612923e1c22f04661f0a1eac08d0159053e244819708d6128c0b883f9020e0f52082c14f0242041212aca9b13c20a6c374825506e10f5622c84d707a92c1e1c28b059592030c1b6836f064e2c0e15c802095930c9415b836a8f03119c23a878095870524235844c9577278454d829b04f92a8618382ad0ec92a4e1c287d8893b11dc24e8a9302e9177628c84370bb92a66189805294e3068410a8aa085f7105417d4a1780662a622e5c3ad0b95095e02182568b0f11542c3410b824e042a504c46b15850f762378aba827b04f41ee489588662b22364c4810d9105ae09c816a88a7114c504473589ca22522f4c3b90bd11ab61db8a1682df04fc0b7439d88e60e7221ac2970e6907be21a81ee85df0a5c35642b380620bba060c2b314e203041044abb87422aea529c19714a52c06113851895ff29bc0fc433b9402147a0e3c5df0abe071a19cc3390676134a57ec037016a14ba57dc0510912066a57cc4e507c50bb617688cc95330c4454c826895ef110422582fc84db004c1364495886211040b84427885a109c0c285c905c212541f64af5818a030451d487789c621da0c5c4671459060e0c5844103052bce2018a9a95e3138c28b4ab988da2ae2577c40509fd277e0d289de95db0f341e4826c8ae711442b94aeb812e024c1b84a97898a12f427b409b8136) (ReplayFast.packedGroup 6 0x8944be400b82b6093c01986b90d6617440f8800b0c7e1a9c234869106fa097432b824993ee22044fa415b849e148c292815b0e3609242e8800b0c9e11a436b825d04fe1c0c1c28665005f0424017427f8a46149438d800b08d21b5c2e8864f049e092426e83c5009a013c18d86650212086c5ae8009151e19d20adc8770a4a2c4c13f815b0c9509fe127852516261b4c0ae870b04ba138c1cd85170cc2083411289f50d0e16dc0d08147045e132a12bc1470981093e026804f0b5e093c37885250d35093e2d7824f16261bd2127c5af009a013c291869a849300cc38781f10e35091e27781b5880a13da0cac15b0c7d00be01780310066262c4914189845e29c20b4ca85034a048c27981e882b323444fa4157878a22da085c0bf005b2af41ae400d878a14ac2a485fa8013042c02983a30012055c1da8195091e0ad40da8625015a0c64016861f02d218ac12e800d02b21842006c62b001a00cc1d182810c5a0bcc186862f083206220acc3c502b213cc54d812307f217b42db8533033a06840ef823f0c2905a6247816915e618b20b4c15d0c6a00341f4828105e60c340b441b5856a0e8c5ab4195876218820c4c3fb13a20d3c4af402d805a00cc183416b84ba27d20b4c5210c5d057627483e682b7089c0a4847515990566270861082af042c02983a7076a189a096c041007a112c21f818c825309342248a868217042c088412788ce0e0c5734111876a0ec4311410b808600f41d18a05056a0ed41d3862880d701ac16f830281530a5c12740a1877e0192045c1a303f501de26f8b4280bf01dc467405b80b6017c07440858286287a02ac05500f30f241e684b9053e09ac03c829f088613341e48433079a12ec576826b072a0d0406c82d6810311140c4407989860f241e584bb0622245c27d407791ae0d34445406d84321442034c319066d0196446806506920d2c443406591960d3c444405d86f61d5202cc37706fa1d6a02ac05d1186015443a8443099a1114267843301b2033406d837305b222444558b2d041201645bf850f10761fd405f875080b32194455805900ba230c1df88c506b2143c41487870a4a0b5442e405d80aa037443a405982ae05740ad889d0222229a02ac05516f222a202bc45b0591015603288a700ba0164093853501a2033c455886502b60204034805500ae21bc17688c500f60bac45e834911810196150805880bb01640938535112201b4432806501020174565406d912205a45c3808b024e14ec05081b50251019615088a680b3016445381270a8201dc4528085117e14d421d843300ca219428d80df01c222ac46184a504921264287883280cb019402e8acb00da22445bf80d3118501761e483cf02ae0564548889c80b3049c2a08077114a021429a807910de0174432805700d2055c08880591139017606f83cf079205ac44e8079027e01dc45281270a8214ec21d8445115606d4085815701520174448808b014202c44428a23031902a622184330c8601ca03cc8d9024e150403b88a5113a01e4432805980b222ac0ae810a80b32194093854100ee2294042853501a2038c44888c316fe016203cc0df170a01e44554085917e0f241e7808500fe020c453886f10ca037c0b58b851156227403cc157021501de12388bf00ee021403f88a702fa21ba03bc077156a075444280b1039e22e45c480270a5e27942a9853f171606544534077956a073c45c81d5110a0f241e780a90a7e14e409688a702fa21bc07a807700f2219416e82df02d622f444e827f025e231a096c12d0253236444e40a9956a073c45c81d5110a070421d8445171602a2093c43b088a14f40938ab503aa073c5c581c1110a22e4054c0a9031203e407688c511222b5c31d4127914a0a5444280b1024e009c01c85450a5a04a45748257117d2ba604289e9114d095e14a888504ae0a6431dc63b1181095e14a88850986133c26483cb0976230412b863b869a22f22a2c2870986133c26483cb097623041458b82848f091c45f4295825202ba123c29511810656042824709320652150c2a1097104a609488a482d302e446041298a8a049e1e483cf024e04a4095889d114e231c0b4816b0c7621922a2c1c10a8a2364574889c971704fc1e583cf024a05ec0ea817d038222e4442886f01ea02a25c4c039006e22940ea88848c7722ac09f8065086612ec28a88d9112a22740cd815d036a18ec17d4b7983c22de25c3c0df11552e1622184330c862a2a5c1c25711792e0601e804103192bd602881ec956b0f2c1e78ab4893f11142678af485430f241e582a1093d2ce651f8b3914e104461e483cf02212dfe43282c5117d2df643188ab058622c257acaf504112dee21d8433094906ae15581aa965b10cc59640c3879e0f34061451b886612ec06f80e10a35190e07082d084ff0f2c1e6827e8187030c33f416987920f3c0b48111827204420dcc1a109be051c08485fb0c8606e25bcc4c3097613ea5bbc4390882128a359c5230a421aca5b4c415082e014a531c487008600f41568a6291cb138c47242e7890e10dc17384a09637101448e4381870a2c92183c381060e0b4a53ec1e1037d296629187ee946313c42b3469b8d361a74029408d811a02aa372c0c90dc904c64d38931066226ca05bc5ff0ad218042ab86030a9a168c22e81470342085453884df0212)) (q (ReplayFast.packedGroup 6 0x6ec0ca86f3049619341ee86b70052009c223870d08ba090c33984f10b7a198c0f084df07b6086c5884243888e1c345038701063a090c2ff83e70cc5092e35b824b0375062622881888497149421e8718832b1adc0ca86030b46092c1ee42cb89ba15ca125c0290056111c243870d09ba290c1ec8b6d0da9065618c86b7078e00a40158027048619cc27885250e32111c386866309ba092c1fc83d90b6e16fc2bb85330b32173c0d08069066a09cc344837506920654184870116ba1b52125c0250052111c52b84f70e1a1b5425e83cd0739090e23f82cd0c6506ee35b80e50dc60f3c12582430ce606ec38683fb0e321adc0dd870d0056078c3018abf0b4619344fa8662837709d424081bb0de6225c36a82a70762078c3018581030a0a7c170871905fe119456241bb8376078e1198b4a837718042ab86630052009c0f1819f09c206ea121c6e301ca1adc12583cf09e2175c33184f10052009c38683fb09be1c640f384ff0de607841658b550daa290c2e0855d037e090c5a542cb8de61c34014802b0c06168c52189f50daa200c326429f804a00ac153845506020b2a125c0e50d6e1b8c1ee824b0e1a186c27886730d9208cc1f4424b853e00a4015824a879f0394371802b00aa00a41fc846d0e1a18cc36483cf0b8a1c042da83d708a2116c22e87190daa2cbc326424b84960f62236c40f07bb149438c4351876a029c1a882cc873b201438042cd876a2832129c02500560aa41bd82cc8497137c33141f986f2170a0dec029004e085c5a241b78cb61b7c0d081f916490626014802b07f60f5a072c6ab0cba06dc30680e50dfa16b4389853d0fda0e3c10781891676191a0dbc60d01ca1bf42d687130a7a1fb410682270cba191c0c4c1a1004a00a401381890ada15ac2a6855702be092c0db40e58b5a1c4c07281bd0dd60ddc43b86cc837b03941ba85ad0e26094c32e80e506ea16b438981bd09be0f720dec20d0b5a1c4c0148027073a06f40d082250fd90e7607283750b5a1c4c2ac85a3073a0f764f58706873b16b4389802b13ea089c32340e58b5a1c4c014802b004e0f743f6865d034211b436680e50e0e137c23986eb0d8a0e74323820d168227d2239c65d01ca1c1c26f85ad0e2611b436683a108e60f743f681a10052009c18d8b270b3615740de820d0a3103962d6871308da1b341d083dd0fda19740d08029004e2ae410680e504ce1bac18d84e1164e2c8c0de40e5804a00ac01388f501ca24ea236c3dd0fda19740d085ad0e26009401582a9093a0b342bf85790b2a155c24a83db0e0e11b425584e1145a1baa255c5ad0e2600a40138b27037a1bac1068a7487b700a401584df07b51256012802b05521274166857f0aae15e41ee87ed0cba06842d687130052009c255831b07b606f43758707041a125224ec5ad0e26113c22d84630e0e191c2748ad287bb16b438985970d8a05341128025004e172c366807107420f7446e8add0939172e2d687130b2e1b143758225004a00a41e68a0f0e0d165e2d68713044a009401586470cba172c375831b09c22c9c2cb85a30b0227d438384e910fa1b3415484630599172e2d68713004a00ac1cf8a75073a2ae422786cd0e0e0aa41668aa913e9170e18d8b268b5f00940158b148b5b148c355444788ca103c223455589ae0f6a2a9c553043a084c3cb45538fc6085c3ce449f93ae0b0c47c40098012127a2a2c00915c1030e00480c28a8300245b4453f80121f6229ec0090bb514ee0048b028a73002458e42018012080229ac009165114be0048b0681970024065430f80120c3a296c009160914ae0048a928a37002454c40c1801203021b2c00906c913d6004855489e700242e144cb8012174a191c009064512160048a3a88fb002450d402180120082029c00900a5056e23e815b132e0b0c4ca415b858e056a23ec8eb11d20b0447344498e0a1b9c1e787168833135c2f543ed94660fa651a8b4a87cf0f1426f819f0bbd05ce235817280ef117403b42a186020a820a8c50702a106e610a81b880db118403643e58906294a1f0c4dd16c10f3e24085ca879b116c58f421f843e05920b4c23f02d10d661c2866e82e712240b942af88d20aba1a7c4df09e90c861898a16843f12f41904211843e08443a5421f869e084c10f871e869f1cdc10c8720812f025c0ef434b801203241b285e4866f237c16289588653179c55585ec86130c2423482ad05a2096c02a8a54860f28542778405157e186c159430380122d62022c02501060112179c13b14260292175c71908ea192216cc3ed07c20b82051c009098a13dc57080a285af26fc48a82df13890b26273834085430a9c23e82e0853f2b44364429580120c3c4f74281891a2c342f1832884ff11942078af8849f137c52542498bce13dc2d683f916cd003622e800c832b121c18683b915590576271894282b70b144c9404f890a2c6a026c19f02ad00ce1bc84d908be261c2f3402f84ba0df4124400b89ca0f92004c15b001606540ad800b001221dc348400982b6002c0ae86a7049e0974019827f0cd6002432b8375005d00ce005803189c608344a14009849e056c005815d0d4e09740188033009a013c0048657021226345ae838f0d4109fe0ad827f0cf6051c127800b02ba1a9c26e83c50632130213fc24f02b6002c0ae86a704ba00c401986570212) (ReplayFast.packedGroup 6 0x1f7a1ffc54109ed097e097825e87fb141452343ef855616a4345418189e2186a0aac4150301027604e815302aa082a1f5c055058e0b0443443e992d2163c4bc40f181e203d449f4137891204dc25143dd904220ac12e881087b700f402182f487b3148c3ac43cf84761fc2144c459049509b6241857114e10606207826d0a8105e60bc81810899031e0638538812f134404b406b851201aa0b9c01702e50b6611a83ce811708e4045410d88260432065c23f0195094e24082d880d7020c0354129841e04a2060c44b018106d64b1896b07d6251a09ac2530269043608681b487af114422b824a87ab176454643d39032086e3fb820f0f65017610d882310260ddc414405980b21d6402e874c80b301643a7805906f21d42085c31d02150b46219844305a105560aa80208073133c266803882ef10cc222817687a308cc117872e879f08ec46441cd87de2062040c1cd0102134a081c1cd020500e604e8484806b00dc01c803512050d8618e8360800f001c03943cd810601f4480439d8a420e721d2c4490c6d0e7629286bc852f010c14b805286df14843f841f988e2000e27289fa80030d541988001000607e212cc2ff04b2127c4e74259858a0b0447841bf886210e40c3418989de0622045c0bf011506f618183c282c30c740df410f82920f24238844c81370de426c809b021e14a42fc86050a22106c5ba410f875e026c18d837909b20d6c20f84250a2217bc4f68b748137026c26c83af083a0674290823b047a08ac01983790656058408785f70bde168c5268639148a02f40de8a810f8106f62448a850fc61fac3f284690b120e644018a3707f21db412d83d2821f144420c810e82c30de40ff882b0fde2a1420c80bd1455026e26c83af083a0674290823b047a08ac019832b06ae0f24272816103fe20443f784f114ca11bc54281690a0e07a404d8259037a045c0a883f1102d0586272823d075e00cc1bc831b04fe103c0838abf06de11844c285f70bde1534526835b085a13dc0b084f1031e2c643e3436f96aa1dc2087c44f0a12203c53d882b0622065c52d41018202043a1b4c4bf09a20cf217bc44308760bda1aec3a70e850d2e04a80ac86930c7c15a8b52866b12345864309878a0684587824285fb04242fd85c714850bbe1c1836e85d70e9c2f34125834214cc4e3410382060492166c389145e10dc09a42cb8f22068c3cb429f807e01040eb40a981522cd41384293886e10c401e804305f9056610a815884ef26a449983311369093e127836913e9099621c8431170105660d08b3914e20fe42b6856b09fe168c2ab81e102b1097e1e8829307fd094e15b82b90041092e3bb85230a4a1e2c589878883e7068410781f280f3134c03c833c846308c40cf831d014e177c2af8a7284870fec51f411b877214ba002c3eb07fa17342bd854304ee001408d41578342055a10dc21b10360dec405421b86f20df44064091826a0dc404880a4840b0f1c13a858683f32b8c161825e83b3010407f852c837f0ebc1ae41bd8a46148441741bb8792139426941b588e22be20cacb010bfd0646277840309ca13e20c4c4e30369047e23f851e81cb047c20484ae80db103c250406981ca0f1c0c480690a4606f434781950d3213641bc831b03f2164c2ca8a4d13da17d41d285330d2a0674550863d08fe0e9c0ec819100da147c05e820d0cf208ac10241958a4606f4072865509b6139c34783c70052009c18e81950d4a06ec2db85c10aee14cc2ae819f0cd213c42de84f703c20fe40df86c904421a54550863c832b14840ca41bd8a4606f42be8a4d16be18620dec45f04a506ee014802b08b215520dbca9d09fd06560ca86d10c1607c413f840f0c3613fc13289e70276287a0cac4e504ce225c2378a6115661044307805280d301a4273818901ca0e540ca8a070fbe0bbc2908395063e0b241ea8a070052148c30486950c321ac413a854103ce13fc27881ed0cd204ec0538944832b148c34f406981ca06240dd85230c121a6434f84d90caa01a433c83590a561a541068195036e1a3a034c4d90056009c0de855b0b3201a20ddc0e5078e143c29186990d3e13641be868f063206dc33c8655037a068425a41b78c321824014802706b21f1434a86550696120413a83b30456147c300855714fa22820cac45f0b5e28e4288419189b20de42e187cb130906260728195031206444fe863c83231914233852505d506260128029162606dc0c886b10d32115c1c986bf13d6083435281890b8215440b18147044a19e20c8c031162606dc0c88463004a00a438a85250dde1c2435f81bb0b8215440b18147044a1a120ddc02b13ea197a0c8c877004a00a436186d100620e4c0c8815f13d6152c3658579031106de5898877037606dc3688191006221dc01280290056057c2a5857905961c5436541b7804a00a40158463036e0ddc53f857f0b0a16542a885c309c20574106815f0322197a0dbc15d004a00a410681b70436290c2e0855102be064437f860f0a7a1a1210dc39b13d6149438441b7841a118c0128029028e058c2a585490a9e15e4501858314861c5437d870907060a7c0db41bb962621dc271802500521824358868f08ae06ec34f838313d6145c352820d148617042a8853d02c6051c33c41bb88ae0094015837714fe15fc2ca85c309c219520cac6b701ca)))) (q (q (q (ReplayFast.packedGroup 6 0xb4c1ef822313be1252060c399044605342dc86ed027201c4029830f04c20b4a02ac223018205342dc86ed027201521a7c5210f550ca657d818c855f08fc12bc20b01a2080a112c11f10a5055638886f90e0a0ca436c40ab873202ac5aa8415082e0c4423483c300a6033c53183bb05620e3456f815481570c440558391078613a42348b17077502ae5aa840f07320aba04ac095015504961ee81250f8e095c405839f044a27ac40742258f3a1b143b8815d044a1f8c11c815884af1f1c2718319073605744f58671041a0894407877104ae1f8a092c3dd07c604945898810824b1f8c27884e3024a202c362839f0ee21e7410a81a113d616f427b880f03c20d3a092c7e309e20c64271839b02ba27ac338820d101e0f5c3b8879d078a137409243dd87ba0f8e112815c87bb0f8c1ee852516261eb21eec3dd0a4a0fac4fe83f50ad629c4589877c87eb0e6c4f58aff106a127441e43eb8d8a0e7c0c5877d13d6056441e43dd845e08cc11a83dd07c70e6c2928aff0fe50f7655d873285d30ba419c43d98b3a0d4a1aec3b506b90be624382f882ef0e9c0bb4231878a137c11843d5846608f43a04331939226f41988936879f148c40f4213842608743cc43cb8a4a1f321e4c47f080d0d3e1fc834e874b277c0ff436f814e1f320bbc3b102ed0d9651486ac800300041fe4179800205e21a5c00106950546000815082cf00040b34343800228c219cc00114a90cce0008a188613000452f42f780022b0a173c00106710b46000849a812b000404a42cf8002299214ac0010acd0a3e000844c851b0004269425f8a4a20a212dc47b08fe21820a1c43908821282063c1430a42031a0bbc3b50ea505d611a83ce82df08d411e87cc82871d8c2918748823b23b4493899b133e14f44ce40e7847608d43f340e187ea032e29185211041031e292874a81870f643a040a3899e148c290881081430b9c17a409786ca17c2044c4df0839021e26880c68073131401c4081898a025a03cc48d023901ae16783e2805300a412f406589be0c2202fc4bd014501561cc829480730c9c0654005851a0012000c001008600fc050843300722b9c25d805504b6130c27b83f90002010c01e803f07960bdc168805f00ca01e406680d90cfe01ac28783a480f300e402a825b05a2000401f8043099a12ec1a1805f00ca10cc57380890666143c37c4065899a12ec02a825b0686000406d80df06660fac36340398002010c01f83bd00c9000600084c30976039c27b4001898612ec00084fa80131edc3d7825d0f79000626184bb09ee151420a814300aa096c07082d1018610cc28c80010336002446c81768013030c00480d9019e01bc01c80870909000607080c30012130c25d84f70a8a27042198519088a02040ba8001099201e41aa8565116622b41a6887e80030d5400040818186038426184bb09ee050c46c805504b60b4426484c3087613342228433097605c40f68a8b0102061a070c4c3097613dc0a1816f0a8a10540cd80c301c222520b7c4bb018610cc28a844501ba0024070800102ea0d52061c4b90186130c25d80e7860613ea061c4b9098612ec27d80db01ce12ec26183ff02de050407183c900aa096c16884c900f20a3c061836e86670ccc02a40e796f60a3c02a825b0886133421984bb01a2036c06f834301ce038c33f8ae706df150c1f5805d0a4a0dba1e4cad515fe066a1b7c8351072210a17dc3b1074e1b72044c87105f6022443f4333865a0ccc43c4087810e0bea035c05504b62df4458886310da01ac456435587aa17643b7876a80030a3c02a88b31162218c000887085f70154459835510e100e6266805504b614040a18055079210cc01c8a2305f614cc209823504760dbc1ee42918cfa196410b86bc8103073c040428f80aa0a3c14888d28a87015446b88d510f60004435453d851e000229cc69d0a461be2299c055117621cc563888e826f2adc09b432386460d020e9c1d304810c2e3ea830a89f312dc2628a5d0a2513a62348764861713ac4f5830a88bb148c4264411861a0f0a001c4030005058e084845d02c501b6232806c84c71394208826285570c7415544cf9026149442144b588f6101a245cac116951036292881a881714944034407874e17f21fac8230a4a215213dc6bd0a4a1c72128c48b04f6102c48e411d823a10341fa40a984a202a21f9c40707e51296291880c80af12242358197157e12941fc82ff00ad12be29187e28957148c40a41f9880607e43e944a38a4a1fc224fc5211511127618c8156892b2bd427f441b8632106a239c27504a511c60d081fa80f3130c03c41f9886a07e21f9c27b07e50aae15585a88837138420d446d8912065c5844257878a137412b445b886e10fc25042e785ce2d4201dc2df00750016095800486cb0d941b841d78276075a012c027004a236a03cc4bb099e133403c40f181e224544aa80eb12e503c6078890901da241a209c45b0826084c10e872687c70a741f1446789ce0d0a22dc7290e96085c39b413188b604c2230c4ff09f61394552445f85be26b222dc9a5065a0cbc494445584e209bc0288ada867b131419e410f891e043a228c31f059111260ff8239047a1ce20edc1a703b5107e08b856e85131184144441d878a068458789f488370684107842a883308bc39c44138e76083c396440989ce) (ReplayFast.packedGroup 6 0x43c35e8071000e0df4096c6930622048a08ec091021e1af403883a3023a048e1ce86b4823b001c17f804300920c34188804f0d2e1a4c357837d054e11cc34e811187f206dc0f3410f800e0efc038837500dd0246038837501d201bc003810f0122032405e852302ee18dc38286e7046a0442048c0bd023a148c31b80910d1a1b9c1f285ff0ad22a1c333411d81d20474021803d05262bdc184411d817a001c08782fb023a08bc291870502221b9a08ec5230d1904461558b4a821f0c34083c5250a461c72079c5250a4618c4589863680e301c4074c3bf000d01c603880d3008600fc1da80a992d227641a689dc80e302f406880a90c3a01c431485230bba18da054c0d10c3a08cc117861313be185a038c007063a0cec1d5847b0c460c34318406f800e01860258aff15ce21dc149831480270e5402180410026012402586450316224c185843105b62a5a003c00700c20e74024839b13e2066c1ce8041007a06fc3224061808200f402480610e3a05743228227086210e40cd818680c3148c35a4007800e01840388043007a01bc096826506721a5c117868080e302a4030807107b60e8c291804301e600f45a882b50086013c29180e8815301840038043007a2c4c0544071822201c2054c6e700df04b45a84061800e010401e806f01522c4c33b848908da060c096826506720a7c0c7868d03c201b403040a996261af4050848908da04b413283390942194434683f911462c842b640a18086013c38b40918d7a08bc346406f80de148c30e406f800e0b740218013007a00fc02583b3009e216413a80910576254448983bb01d602ac1c2806f12e20b5c13480cd01a2033c287811c8123010401e8523047608f433e85a50cd9001e04880a10456148c05584830086013c009804900961abc34982a707622d2c13a86030bfe061452082e110ce1a8c037838508da09a400382588123010c02780a10456004c024804b16261c5c24080ab0db20a9c13a83b11696180c2ff818514820b84244846d00da001c1358259072a0e1404840a1845602a405080718086013c370811f0bfe290403888af0dcd01c60c58aff00e21b6a050c043009e02a41158013007a012c0508a6316a20fe420782a508960ad41358b13020e1c1438b81550c6e047c1ca85ff067e0da452080cd01b6082455880bf0d19041e054803d00862d4415a804f0456148c07980e981d21a8a079ca630d2503a643385290c0a047c42c40a9808600f41d182f50221024636c87050bce1be2038c3a1071e1b042f386dc80df0e14009804b08a21024066809104d610fc03640618cce19440dc871080131384258400180b601841aa820d001208ac1208149015201c424482d5032e000454a83d3030e01bc08b8123041e0fb441840a980b601840048241045603a40548413070a0d54282847b01e60ad450389f90236043c18b8105020e051410787af0f6e1ef445a8b74828b1eac4168b7502ae1802079c05b08f60024120822b01d2104c1e983b70a4a204c5ba8603030a0a8413989e1039903a602d8355041a076400440a98cce083c14840718f7e083c419406180b61fc43cd81450011016e29181ab042e018402d85210fdd016e1068355070a016c3f2850505ee0b540cb848903ba2a545a48a51022e2894120840107da1fb202dc22b00b61b3a030c1ab042e0a4429082370fdd00261aa850501d2104c030820f045a01c43d982b50772281c550848f021e02a4004814a80e30d541c2820d05ba016c36780f280c30d540748413041a05d40b9838500b61b3c4198819076e120c0a48b4b0c0618042ff81850ac215a40308813054209cc0e6848d13c2063420f87cc80c320643d582b100e2169c5a7806105fe073405e82e1085a22620b9c41302ea0d5428282b50772281c550848f021e208c40980a9042620b2079c52501e503a63f88413046a0d54346879b01d214bc10d81730815086e28282b5140e2a84247810f0ff61fd40548801042709740a5c3b513790516107821d082608d43468355041a1414120814903b21fd40a5821b056a00041848a070236043c403844f0ff60414400847b09c20974083814516e9052e10683550a4a201c2358197091228840a541d98a0a0ac423b8179149d03a610783b9043a1fdc0ec840a80c30e1404880e880b701ec46680610122016a0ecc2dd06aa08340a4819705aa2a5405d414b8d1a0b7429780ff82960b542448a9501fd01be1aa821300de0b740d581d9041a01ec123852f029603fa123c35508d62a0a07fc46b032e2d2407f81708427083416a835483b3194c33341ab86aa196401687a30356084c0ec423786aa084e000814b023507663cf81ab005a1e8c3d5879506aa08342098acf16b6154c10981d90c062d2a0ecc2ff054e0edc1c284830a0a0614171807505ee065c24481dd16920efc0ec421386aa11b40d5c34f01e500b6016879f08261e5405f87ab0a1e06ac294860507c900b63ca87ab06aa2a84209855306f6084c3d08b0b0a5218143d583a9005a1e3c290823b023e1ea42c587a684271eac1aa8aa10aa6104c3ca83a916be14a430285210476047c27387a9048e1e9a079c7bf04261ea2016c0bf063a068c11b83610a1a00b2077c0f301de252209cc4b70679030622d8b6a80ab088c0a685b900aa03041cc86ed003e04e40388053061e)) (q (ReplayFast.packedGroup 6 0x14012812d06ea2bfc0278273080a2a5c4fc88470f6e120c025806a80772bbc007402586ea2bfc055835700ba0dd457f8005063a003c277861b10a2008c08b80250fae08cc3db83c509be067c0e340258b16003e080837515fe001401d8853001e0c3442382750902012a007c005004a04b41ba8aff00760e9c41180590fae08cc11286010d5212240078851009a1eda02cc005004a04b4055837515fe00ec41184f10c36028402c83c3021e050c1d484bf077608d421e82af016d00961ba8aff000a00ec4298025108e11fc13a804b0f6e01ae002837515fe208c0f080a1152e116c2538371031e1d6405e8235019204a43fd404b815600140a282a706ea2bfc1d8882305fe0c4c1708041030a1f5c30181e2807701ac189805f009602440578005015605141bd812d06ea009401d806b05fe01fc1898283016204740b68371019209043e189cb13860d344ab40b1862600fa048c06b0626059a03fc815103e0a9c1d8847280d7028427f821d009703cc01d8375000a02ac0a2837b025a2bfc050846d09e2186c2538135045217643ee852313061dcc40e81090f4100ee1ba8005015605141bd812d004a2bfc1fc803b08b6129c0a1806b09e2186c03680c9119a12240cb818700960e8c09e80c280db2a5c1b840538546014a035c89f07f2087401dc375000a02ac0a2837b025a009418982ff07f213fc02084ab079e0a9c13a847f0a461f243a083b107aa2a8c5ba402587721042002c0ab06ea2bfc195806d020207ac02181c100d612440508a97094e116c01281d1039e16cc034809103b20dcc0bf80cf01a20324000807f02622b9422a803b126a24b447f892b124a0b7c0024091820201b41ba80a1004a07ac021845b094e2bfc0f78091047e08a42358178812301b44ef837515fe0cac036810103d6010c055805900ba028401285b3094e063c22d811103c20e8c0f78179012211ac1aa402580da04040f5804306ea0284253818f09e2043c25f814301562bfc195811103c20e8c12b802500ba01641dd843d01ca0d54048402580da04040f5804306ea02840a184f1021e12fc0558aff0656095c22d8a9700d6124440281d915d60dcc00081df119a033c0688a25004a04c4572807f0076247c495834d125d00ee197894b121a25fc4d589b7135e02c4097803a80ff01fc19783cd11b501fe486807f135d04460368375078603ce189804102cd01b61ba806d07860c4c02f81b506d6059c1e1831301e604420dac06b01560cac1ba806d07860c4c2088aff00ba016402980af02ee028403c84ff050611f429181f106ee083c3ed8607036901b6036830d014213fc10ec9e9094d0246291832b046a09342ba89ed023e083c420406d80d60dd408083bb06562bfc0558af504e201b41068091000101b657a806d06562bfc54b8abf011e04c411480c906e2044601f816c811f0444047821c844f1d2c1be873c843f1d44291873c832b065450641f18fa220fc3d782311075059e03684fe8203028427f406d882e014a035c32b081e13fc244800f84fe04ec0f881ef001e01b403582d102ce040210ec16d06e1086e0508abe81cb0fcc072805283b3116c066837283770a6420a84a683731d7c39681b90e49066e47088fb069a23da0b8c5250f022b9a07fc9df0b160e8c098850509e206ec146834306ce0ee4061813d08d6065c0a48abf01fe05c209ec0e7016e148c3d087e70ee609b440a40ff81fe04f205bc851044a1edc37b86f30ff602dc3c141418b7a118202dc50900b503e60a080a1033503be0ec899e81db03bc4a7896f01da268a077c0ef12da03e449e40fb81f203ec482421395fa1642107c20f025a0df442d420f86ee0dec42940f79346252407b890a83b32d8c4cd41d7817a041a0dfc3fb08e505462378150837b08ec136411987520d8a022c1190a8e01120dbc147034209740b582fd049e16dc1228b30830f041409087dd030d025604a808d811a2a7a0a8c2ad02a106ae1d7892083070d0410f833e82e729141af82a90289055611a8a68829708d420c41338266075a0a2c80b0a46049441b413581922a12096c81b08ba1034589884a8247101402ac4ef03cd001e0038054823b001c181411b800e0c8a04bc007012d04460038a08821f001c1ff409d800e0272043c007010d041e003813480a7001c02940f3800e06f2074c0070235017e003805e810b001c04240a1800e1502048c0070a7d01c6003853a80df001c29a4061800e14ba01cc0070071012e003852c8093001c2954043800e146a020c00709e900fe00384f2807b001c2654021800e287a009c021000f001c1df801301e61872009c04b0762001c1e08013008200f401f804907d2018429c8043064201bc1968967123603ac4bb406f807a00fc4ba891901d62572030c061000d012e00380e900961a5c29186e700c30e6c030404b800e0f04074806f000e0c34021c27b020e148435a40138086001c0258311061a004c17f80490a461b9c36c80a1054e09d41d8811104a5010e003804b06220c3417f804300921a5c34982a70762013c357811108e5012e00981070026048a020c071000e024408786bd00821a8c1bd812c8083024408e81450d3a043c35e807106ea02f40038041007a012c064889b070e0d2430e867d089610fc34b831504760f942ff856914f219040c341458122) (ReplayFast.packedGroup 6 0x1e945998795159e01ac09387a880d70e0c5998795028e0f14231847b075a0ed45ba85bb0bfe1e7c2b48b6516490156599838315fe1c5402a85250f7501561c18aff00aa14943cc4055878a1c541c189fd15fe2bc41068ae7089e00ac034812500d601540a385250f6a1cac26e83b5063213042dd87930f6203a42f4805d020901ae292876880d30e0c4724065845e15c4543405d94ce2a9c27e40598a2e2d1c28c4057845e149442b81590f71015611782350e4d014e029852104bd014e24f885c809f1484251404b89c22502022c23b007f02fc238403b81b6038c1a0400d878a115c006842f092e15e451f403989a2069c04c8070806f28045ba4033822e0fc2017c54d0b460f140a3821513ea28fc2fd816309260af44c74029805200743a440298922031c01487d513fa1c840148729073e13ac0088743063a27ac0ae83e30e8a08340c18737013e01940d080770e8e0fe402a40118022031c014802b863e0e2435f8a4901aa0b32008c02906fe00a4015873f09ce0c7c28282c90fbe00bc173834309de023421a87310e8e09d4007801112c226640e281c307d900be2638029002216f2015ca07005300ac39e874100521d1412e80330e9613641138729005e1c8401b8149091211ac0f78057054a0a3a01bc033018d00d601c82ce805300a4019c71500561cf43a0874504ba27f439083190e5205ac04485b70e6e293459982eb0e8500ae43b80ab018d00a6063840f004f004427f4025904e1d240d587a8803f009400f8816804b148c29288488047296440340218ef2148c3c6401f8a42206200ec011020100661da83a70e9d00564ed8965069a275a008c01509e2004200ac01d003200540508b1303c202ac27b861b097e00440f58043094e063c00f80d301c60e142f981770826030c0198523043606e439d401f8142007400881eb0086116c2538041050e13dc25f861b002a2a5c5898021001e02ac24883c3004e00941dd802900da0324575801f119a033c0688001022603fc4d8804b121e2b9422f401d814200844f381e6803300442c580a1002207ac0218143094e13c427b84bf0302010400a8b13001e02ac0148019003a01ec056802302f611b40298257045200ac1de80d301d900ae4d0894d01ea243a011c01103d6060405580a1002a01040218029003e044c00e80ad003201ec22d828703822c4c010800f006a008c1c2806d0192033c0688001137624c44d889b3132223bc4c080b9025603f40224023814207ac021845b094e005458983bb02ee0f0c06980e3004500a61428b36804707bc015817f02f211ac029894f122203ac4b74011802a028454b800f15ea27a400880af094e05b401183c1077e0a0c1b58177015100560508a97004202ac1868447094e116c01f801516a20304151817d02fe0ef4164826f003a02b4035401581420c34253803f04a204fc0a18a97100a10f4589802101560a5c2338037015a02bc0e881a903aa095c114805300520bc400a80c304ee147401d401581420c342538143087a00dc0e880af03aa00a41788b1300a602b40d48257045202ac00a8073152e04fc14b84670042013c1da8276809f051407389fe806f028454b830d094e04fc14b8467007e09440348287090e050c402843d088e0b74589800f0156124401b83b5009e0514096807d077a0bc402c807f045601740e984f709aa12a405b407f831a03c415980cf01a2012a03ec0a1061a129c01f845b05f205f40bf806b80562bd2027c03701420c34253813f052e013c01b80a1061a129c09f8297087a2c4c010800f077a0bc402c813101a203c4114805d847e27a202ccb1300a708344f489df06a9013e1da830d0142050c22d84a70042104417c80d301c605f40bf802b040e0b64198403781422a5c18684a7027e0a5c233814308b6201421e8b13004200dc1de80d301c60be40be817f0056081c10880c304ee0d741e880ee806f028454b830d094e04fc14b8467007e09e41288069050e121c0a18805087a111c16e8b130042003c055849108220bc4061803b0456063401b82b3019e03444f4804b04060d5201dc21f0076148c3b083c90eb500ee3a183c90e8d00de0c68103013a08441148131018500ce3a1874b00661cf2015c4f109ee12fc0ef4029865200fa013c00f0156009c015806912762b9402740218042033405580d90aca003c2488b1301ba036c050803b09ee186c05284bf05e6007400a826f00a617cc10d8355129a00dc4c089bb136623bc4d3890f016a01f4014405380f60c3420882f1094e04fc029403b81ba028454b80db16260084278803b0439012e4c089b1137626cc4a688ef01060c1409782128077131c06685f30142003c189830d077e010c0478177033200ea010c00f0316139c01080dd01b6036406680a1021e2a5c253816d16ee131c18683bf06e22cac104817700770d544dc402189ce04fc010400f8202003c09f800509ce008654e810e801f02840078101000a048c1ba81e716ee131c2788a9f019a036c10481d3026d003e080800509ce0dd405580a1021e129c09c8313061a003c51e826a801f139c232861b15b2008454f4005801e101427f800f000a009601f858b15e900160078375000a02ac0a2802506f604b4202804f094e05b45bb81bb061a010413e86e915920dc417680bb01920902012c00f0076))) (q (q (ReplayFast.packedGroup 6 0x10c00740738a4a013602680a8808f03dc07d894f01ea2442013c131008d0016013800480631244018400f801e0012038cb4d0009007600e800480d70ba4002405b83020012027c46d0009011e24880b080871244051403f860e001201dc2f7000900e60218004805b053c00240258b160012011c46b000900860cb8004803f08340248000801b02fc0064015800200b2008c039010d003650881f7084212b2002c011001a02c404080150a461ea405780050046055401f401180d602bc0ff823d000a0ebc00a8071002220445af85290c0a047c41784ef00f207b42de401183fe01c400880af000a022c3f7401180e2013c00a882b078a02bc003802109ce00440ff8005075e0c743d484db033e289c4178109044213bc5578046802300540128288800b01ac0088005063e139c01d8048802300440e08449000a14140068241016202bc01184e706fe281c2048095003e10d40d18015014e254c4a8895511060d1c28585e10c020f92008c00500d600540ff852300220dfc503881700b606941a1405b802a1fbc0aa8343033a06a40d3805b03ae122a035c00d01960052012c04f08a5004e08a80930265003600a800d002607fc2918025093d004e0068015093e00540e080af0a46026c3d4820d008a01ca006c00d070a0324009822b00de0d6419580150a46007c3d48319169608fc30081ff143a013441782811055003601180af0632005426c800d0042031c03580150a461ea2006c0af063208ec00a84d900e200043d481a1001a030c2ff881116ea11e41994073874a1fba012c379004901c6291801480d7068459e404f809e099c1c8833e809f098c13384ed072204e427d8085112d005604183b5002a01c406a8073009e02f403a822f03f606840484015809e020c06a807300ee02f403a806b00fe0244000801500ca15ac05a8af3100a01f418b815681ab01ac03f804f019f03444ef4077809e02f403a80770762033c038831d07de08d404140cf819e032402740cf810601cc03b80750766013c05e848300ca0242027c04f070201c4041806b00fe033c0228090809f01dc04180d500e6120c1d88075046a147c2ff8569148201ac03f80d9023201c4048841b0052013a06cc075085a07cc04840d580d62a1403f406b80d6020a005c4030fa62c340fc84350bc6002a035c09100d6013c06c80d480d7067c11e83b5014e0c642708a2700d6123406d81170396157c2b08b010c02108c28f40db89de0cd41fb807d04e60f9c1ec40d9833e08f40538a0700ee1ab430186010b9215840e481e10b7a13bc27f8b7300d50356038807501220c7411e83b5014e29dc11885630ac201f42d0860106a6047c13987d300d5020654289df01aa035c27380810681033e5428072819b01a404f81090151031e29182190ef1031600e80ae81870c645054081950a08fc4ef80d5018a0204090811a805b00b43d140c1950a02e2025c319076a012a001c003086a1f4a02cc4af00b1009e202802680a713ec08e84f6800b0014029401f800a007a010c005004102ee002836e80030014000402d800a00b205cc00502dd02de0028174816b001412d40b1800a0382057c005018d028e00280a2815700140e640a9800a20b2050c0050d6d027e002877a813b00144094099800a1aea04bc0050f99024600287be811f0014418408d800a1fc2044c0051031020e002876280ff00143f0407d800a217a03bc005109101d6002883280e700144034071800a2172036c005105101ae002886080d300143d54063800a20ea02fc0050fa1017600287ae80b300143fa4057800a210202ac0050efd0146002883e809f001442a403d800a208a009c03d02a6025c10582b7057206b40094023800a013c0114031800a120c50683cb0fc100be09081da80530e2c1a181a9034e041a00ac1a1047607d2006c1a10855001638a84e310ee00141c9818301b61afa002c877024a005438a82a9000a00a41f187a1103a1f9c01889fd16261dcc410814708f60032014c715002a001401787a513fa05741f1824b041a1fac0a381a1085202fc014402f800a0f8c00a84e3005213741e2831b075e179c1248b5d0b5614a427784f10b2a18142ea82d907c2047c0d787a6800b001402a80150e2a08d41d785e70b6214a453586050a4a047c1f1802f006212ca017c4e30fda13bc0c482490ffd001600a80550e2a0f8c01880e710ee014405f802f06ea001429281710f6a0564427405187c62c4c028405587362bc41068ae708ea2bfc38a83e30a4a01b439540518a4a1fe2017c3af096629bc0b94015873600bc1f189fd15fe005438a85250f0a015c3fe402f87c627f41cd8aff002a1c5441287a300521fa43ba8827167e15b443b802f101900ae1db81bc802b049c17283bf070600540688af0802b01a4092802b16661c544fe805507062c9427c82ef00b20e8c06d80df00e2138c289843708720dc4193832502ca017c27b839700ba014414d80f903da056c0318499002a066c16389d3066e0d344e6406380d6052c031807500e6005412c8077058623f41a688e280ef27541a6895a80e701cc0cd82bf058e16344e98939065e2112039c2c1058a0964479834d066d018e0318105002501c628184e3069501b63ab87230eba06dc39c406b80521de43f781bd102d01564fe80690e2a0154014879d0ece) (ReplayFast.packedGroup 5 0x2dd414a80a9019a180c5b7803c8013001c0368079018a0224002848d09de007c0348385000211ec037800f011a2dd40d086030c02122c0c28561017a0a8412a8273012e107c1fb4007818a0c74000847b00d201140468009000e0014154800d098e069404b80b9141a12d4300803d072a0da40268007021a07b40a0400d8f9e29b405e822b006e2ac2004c0c500d20114046847b001200345ba80cf002100360048069018a011404680130bfe290430185a3001200040348015013e0314022808d048602a4040803d05d605440024009813e01a4062831d000211ec0508099012e02e405d8351141a067c30186010a9a17242b0859f00e607241a981e103ca02cc1458191011e00244f9803d0a6206cc0d8800d03260014033815e802b0314022808d063a11ec0448015012e02e405d819f141a18042b0859f00e6072c1a98117066a02aa00ac0c509e22a140b481a5047e07a4019808e802705a40474011818202da007c22b0dca02da000c3a3074e0004036400d912e1cd41fc897b011e02ac2e740058086003c00a80050a5217e40094005803217fc00b80050a460c7400880c5001a05841ad80bd084a2a1450687c6803300542938012802f005c00a80c5001a001406480790a462a14009880906ca1f1a00bc4a500090056021800d0042088c283803b03ba277c0a68023007e01c2009c043000a148c3ce8771001e27da006c00d0023001429183a300020e9c406400d8022016400280c50476004c05f85230a42003c02d800d068a2dc4407820d0ee216dc016401380b2031411d8011000a1484291880d001e016c03c880f10122d2c26b84590bfe149c00a851080230014290800f0022148c03580590f8e202411c8b4b0bfe00543ce84db13c5004600285230a4201ac02c8079001e1f1c4068239002a031400c810a800b017406283b50022016411d801708f6147c2ff800500be0114031809d00ca106c0094017800a017c00b802500ad005e002805f00b6014404e801100b2031411d83b508fe047c300805d008a019424e8063002702f401481448023001402f807700ba010c002805f013a031411a805500ea016c028810901ae08fc54280131311001604e8233018a0ed4002851f0c02158453b805c800b11ec23f800500ad0006030801b015a014c024800100a6012403c8061002e01ec062801b070a011c120801109e20d0c082802f02760f0c052804100720a740134053870a0344029836c80f30ee41c2880500a712f426280530785004600880d3010d00562918217002901ae02c81a1059500260348009011d013e04483010139008e011806b009d01de11189de80eb)) (q (ReplayFast.packedGroup 2 0x11ec004808d016e0684025848b0d0600f2004c53701921f1401e8a85062e065404b4005800e01b406280790112000423d8005009e0a9c004808f015606fc10280a9084e13943018b75006200d405b4009800e01b403c80c501120014034838508f613bc2468009013e00ac04680c90092080400881fd0016) (ReplayFast.packedGroup 1 0x742928521000e01b403c800500020f141e380a9011e11bc0014001800a001c036801f00d2031403c80890002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16565 : (runProg 6 (evenMask 217) (s16565,get4 s16565 0) p16565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h43 h63 h64 h78 h80 h87 h90 h108 h112 h124
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u80 (R u78 Z788 78) 80) 112)
  have u76 := (R u112 (R u80 (R u78 Z797 78) 80) 112)
  have u72 := (R u112 (R u80 (R u78 Z799 78) 80) 112)
  have u96 := (R u112 (R u80 (R u78 Z800 78) 80) 112)
  have u23 := (R u87 Z1129 87)
  have u107 := (R u43 Z2189 43)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16565 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5575,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1479,Z2693,Z3883⟩,⟨⟨(R u4 Z346 4),Z6196,(R u4 Z346 4),(R u4 Z346 4)⟩,(R Z1815 u107 107),(R u53 Z2818 53),Z4380⟩,⟨⟨(R u65 Z843 65),Z6895,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2033,(R (R u124 (R Z3104 u108 108) 124) u128 128),Z4641⟩,⟨⟨(R u87 Z1164 87),Z7527,(R u87 Z1164 87),(R u87 Z1164 87)⟩,(R u112 Z2376 112),Z3675,Z5153⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5613 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1518,(R u53 Z2725 53),(R Z4078 u79 79)⟩,⟨⟨(R Z461 u14 14),Z6386,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u68 Z1863 68),(R Z2906 u128 128),(R Z4438 u96 96)⟩,⟨⟨(R u87 Z954 87),Z7086,(R u87 Z954 87),(R u87 Z954 87)⟩,(R u121 Z2117 121),(R u64 (R u63 Z3266 63) 64),(R (R Z4908 u79 79) u96 96)⟩,⟨⟨(R u57 Z1242 57),Z7737,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u78 Z2394 78),Z3722,(R (R Z5342 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5700,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R (R (R Z1602 u79 79) u96 96) u127 127),(R u117 Z2745 117),(R Z4140 u96 96)⟩,⟨⟨(R u78 Z631 78),(R Z6610 u108 108),(R u78 Z631 78),(R u78 Z631 78)⟩,Z1935,(R u121 Z2935 121),Z4472⟩,⟨⟨(R u68 Z1015 68),Z7202,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2185 u108 108),Z3489,(R (R Z4981 u79 79) u96 96)⟩,⟨⟨Z1341,Z7779,Z1341,Z1341⟩,(R u112 (R u80 Z2495 80) 112),Z3783,(R Z5418 u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5864,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1749,(R u53 Z2762 53),(R Z4298 u90 90)⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z6758,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,Z1998,(R u57 Z2956 57),Z4536⟩,⟨⟨Z1098,Z7274,Z1098,Z1098⟩,(R Z2320 u61 61),Z3575,(R Z5049 u79 79)⟩,⟨Z1394,Z2607,Z3837,Z5504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5587 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1498,Z2699,(R Z3922 u96 96)⟩,⟨⟨(R u1 Z389 1),(R Z6214 u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u4 Z1825 4),(R u117 (R u87 Z2836 87) 117),Z4413⟩,⟨⟨Z882,Z6928,Z882,Z882⟩,Z2059,Z3158,Z4677⟩,⟨⟨(R u87 Z1179 87),Z7535,(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2380,Z3683,Z5179⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5630 u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R Z1548 u90 90) u96 96),(R u53 Z2731 53),(R Z4092 u79 79)⟩,⟨⟨Z514,Z6502,Z514,Z514⟩,(R u53 Z1879 53),(R Z2911 u128 128),(R Z4448 u96 96)⟩,⟨⟨(R u4 Z976 4),Z7129,(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2131 u107 107),Z3337,(R (R (R Z4939 u79 79) u90 90) u96 96)⟩,⟨⟨(R u121 Z1277 121),Z7745,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u43 Z2414 43),Z3735,(R (R Z5348 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5748,(R u68 Z162 68),(R u68 Z162 68)⟩,(R u64 Z1621 64),(R u117 Z2750 117),Z4173⟩,⟨⟨(R u78 Z635 78),Z6632,(R u78 Z635 78),(R u78 Z635 78)⟩,Z1945,(R u121 Z2939 121),Z4482⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z7248,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,(R u43 Z2194 43),Z3527,(R (R Z4987 u79 79) u96 96)⟩,⟨⟨(R Z1364 u59 59),(R Z7788 u108 108),(R Z1364 u59 59),(R Z1364 u59 59)⟩,(R u121 (R u117 Z2538 117) 121),Z3789,(R Z5433 u96 96)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z6006,(R Z249 u14 14),(R Z249 u14 14)⟩,Z1760,(R u117 Z2782 117),(R Z4317 u96 96)⟩,⟨⟨(R u78 Z703 78),Z6823,(R u78 Z703 78),(R u78 Z703 78)⟩,Z2007,(R u121 Z2977 121),Z4558⟩,⟨⟨Z1113,Z7287,Z1113,Z1113⟩,Z2339,Z3591,(R Z5084 u90 90)⟩,⟨(R Z1419 u60 60),Z2613,Z3861,(R Z5513 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5594 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1502,(R u124 Z2706 124),(R (R Z4058 u79 79) u90 90)⟩,⟨⟨(R u65 Z422 65),Z6262,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u4 Z1833 4),Z2859,(R Z4422 u96 96)⟩,⟨⟨Z913,Z6998,Z913,Z913⟩,(R u112 Z2070 112),(R Z3183 u61 61),Z4688⟩,⟨⟨Z1197,Z7593,Z1197,Z1197⟩,(R u112 Z2385 112),Z3691,(R Z5315 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5645 u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1559,(R u117 Z2737 117),(R Z4108 u79 79)⟩,⟨⟨(R u4 Z548 4),Z6546,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u117 Z1905 117),(R u57 Z2927 57),(R Z4453 u96 96)⟩,⟨⟨(R u4 Z989 4),Z7133,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2151,Z3355,(R (R Z4953 u79 79) u96 96)⟩,⟨⟨Z1301,Z7755,Z1301,Z1301⟩,(R u63 (R u43 Z2418 43) 63),Z3741,(R Z5369 u90 90)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5777,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u65 Z1692 65),(R u53 Z2754 53),Z4184⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z6642,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,Z1971,(R u121 Z2944 121),Z4497⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z7258,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,(R (R u43 Z2212 43) u59 59),Z3534,(R Z5000 u79 79)⟩,⟨⟨Z1373,Z7801,Z1373,Z1373⟩,Z2576,Z3801,Z5452⟩⟩,⟨⟨⟨(R u78 Z274 78),Z6130,(R u78 Z274 78),(R u78 Z274 78)⟩,Z1764,(R u117 Z2786 117),Z4356⟩,⟨⟨Z719,Z6856,Z719,Z719⟩,Z2021,(R u124 (R u121 Z3029 121) 124),Z4574⟩,⟨⟨Z1124,Z7363,Z1124,Z1124⟩,Z2346,Z3596,(R Z5115 u96 96)⟩,⟨Z1464,(R Z2639 u59 59),Z3874,(R Z5519 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5606 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1509,Z2715,(R (R Z4069 u79 79) u96 96)⟩,⟨⟨(R u65 Z430 65),Z6362,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u68 Z1851 68),(R u64 Z2879 64),(R Z4429 u96 96)⟩,⟨⟨(R Z938 u23 23),Z7013,(R Z938 u23 23),(R Z938 u23 23)⟩,(R u57 (R u43 Z2086 43) 57),(R Z3208 u128 128),Z4713⟩,⟨⟨Z1221,Z7714,Z1221,Z1221⟩,(R u112 (R u78 Z2389 78) 112),Z3713,(R Z5336 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5683,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u63 Z1566 63),(R u117 Z2741 117),(R Z4126 u90 90)⟩,⟨⟨(R u4 Z561 4),Z6570,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u117 Z1917 117),(R u121 Z2931 121),(R Z4462 u96 96)⟩,⟨⟨(R u68 Z1008 68),Z7146,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2171,Z3386,(R Z4975 u79 79)⟩,⟨⟨Z1310,Z7763,Z1310,Z1310⟩,(R u112 Z2429 112),Z3776,(R Z5393 u90 90)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5826,(R u1 Z180 1),(R u1 Z180 1)⟩,(R u65 Z1703 65),(R u53 Z2758 53),(R (R Z4264 u90 90) u96 96)⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z6678 u108 108),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,Z1975,(R u57 Z2952 57),Z4508⟩,⟨⟨Z1088,Z7266,Z1088,Z1088⟩,Z2299,Z3568,(R Z5019 u79 79)⟩,⟨⟨Z1389,Z7827,Z1389,Z1389⟩,Z2584,Z3823,Z5484⟩⟩,⟨⟨⟨(R Z306 u23 23),(R Z6150 u108 108),(R Z306 u23 23),(R Z306 u23 23)⟩,Z1792,Z2806,(R Z4369 u96 96)⟩,⟨⟨Z724,Z6865,Z724,Z724⟩,Z2027,(R (R u124 Z3100 124) u128 128),Z4584⟩,⟨⟨(R u87 Z1157 87),Z7392,(R u87 Z1157 87),(R u87 Z1157 87)⟩,Z2354,Z3641,(R Z5123 u96 96)⟩,⟨(R Z1472 u61 61),Z2666,Z3878,Z5547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5577,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1495,(R u124 Z2694 124),Z3884⟩,⟨⟨(R u4 Z347 4),Z6197,(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1816 u107 107),(R u63 (R u53 Z2820 53) 63),Z4382⟩,⟨⟨(R u65 Z851 65),Z6904,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2052 u48 48),(R u121 (R u117 Z3136 117) 121),Z4642⟩,⟨⟨(R u87 Z1176 87),Z7529,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u112 Z2377 112),Z3677,Z5155⟩⟩,⟨⟨⟨Z35,(R Z5615 u96 96),Z35,Z35⟩,(R u78 Z1534 78),(R u53 Z2726 53),(R Z4080 u79 79)⟩,⟨⟨(R Z462 u14 14),Z6412,(R Z462 u14 14),(R Z462 u14 14)⟩,(R Z1865 u108 108),(R Z2907 u128 128),(R Z4440 u96 96)⟩,⟨⟨(R u87 Z961 87),Z7087,(R u87 Z961 87),(R u87 Z961 87)⟩,(R u121 Z2119 121),(R u64 (R u63 Z3268 63) 64),(R Z4917 u79 79)⟩,⟨⟨(R u57 Z1248 57),Z7738,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2401,Z3726,(R (R Z5344 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5703,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u64 Z1610 64),(R u117 Z2747 117),Z4142⟩,⟨⟨(R u78 Z632 78),Z6614,(R u78 Z632 78),(R u78 Z632 78)⟩,Z1937,(R u121 Z2936 121),Z4473⟩,⟨⟨(R u68 Z1016 68),Z7206,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2186 u108 108),Z3498,(R (R Z4983 u79 79) u96 96)⟩,⟨⟨Z1347,Z7780,Z1347,Z1347⟩,(R (R u112 (R Z2501 u108 108) 112) u128 128),Z3784,Z5421⟩⟩,⟨⟨⟨Z225,Z5990,Z225,Z225⟩,Z1750,(R u53 Z2763 53),(R Z4305 u90 90)⟩,⟨⟨(R u80 (R u78 Z694 78) 80),Z6760,(R u80 (R u78 Z694 78) 80),(R u80 (R u78 Z694 78) 80)⟩,Z2001,(R u124 (R u121 Z2973 121) 124),Z4545⟩,⟨⟨Z1101,Z7275,Z1101,Z1101⟩,(R Z2321 u61 61),Z3578,(R Z5052 u79 79)⟩,⟨Z1395,Z2608,Z3840,(R Z5509 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5588 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1499,(R u124 Z2700 124),Z3926⟩,⟨⟨(R u1 Z392 1),Z6218,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u4 Z1827 4),(R u117 Z2844 117),Z4414⟩,⟨⟨Z885,Z6992,Z885,Z885⟩,(R u112 Z2061 112),(R u64 Z3170 64),Z4678⟩,⟨⟨(R u87 Z1180 87),(R Z7541 u108 108),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u78 Z2381 78),Z3684,Z5181⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5639 u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1553,(R u53 Z2732 53),(R Z4098 u79 79)⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z6538,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,(R u53 Z1885 53),(R u57 Z2917 57),(R Z4449 u96 96)⟩,⟨⟨(R u4 Z980 4),Z7130,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2136,Z3341,(R (R Z4948 u79 79) u90 90)⟩,⟨⟨(R u121 Z1279 121),(R Z7749 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u63 Z2415 63),Z3737,(R (R Z5350 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5764,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u64 Z1624 64),(R u117 Z2751 117),Z4174⟩,⟨⟨Z645,(R Z6634 u108 108),Z645,Z645⟩,Z1947,(R u121 Z2940 121),Z4489⟩,⟨⟨(R u117 Z1056 117),(R Z7252 u108 108),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u43 Z2196 43),Z3530,(R (R Z4989 u79 79) u96 96)⟩,⟨⟨(R Z1367 u59 59),(R Z7789 u108 108),(R Z1367 u59 59),(R Z1367 u59 59)⟩,(R u121 (R u117 Z2544 117) 121),Z3791,(R Z5439 u96 96)⟩⟩,⟨⟨⟨(R Z250 u14 14),Z6014,(R Z250 u14 14),(R Z250 u14 14)⟩,Z1761,(R u117 Z2783 117),(R Z4318 u96 96)⟩,⟨⟨Z716,Z6825,Z716,Z716⟩,Z2010,(R u121 Z2978 121),Z4569⟩,⟨⟨Z1114,Z7290,Z1114,Z1114⟩,Z2342,Z3593,(R Z5086 u90 90)⟩,⟨(R u124 Z1429 124),Z2623,Z3866,(R Z5515 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5596 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1504,(R u124 Z2707 124),(R Z4064 u79 79)⟩,⟨⟨(R u65 Z424 65),Z6284,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u4 Z1834 4),Z2866,(R Z4424 u96 96)⟩,⟨⟨(R Z914 u90 90),Z7002,(R Z914 u90 90),(R Z914 u90 90)⟩,(R u112 Z2073 112),(R Z3205 u128 128),Z4701⟩,⟨⟨Z1198,Z7661,Z1198,Z1198⟩,(R u112 Z2386 112),Z3707,(R Z5323 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5648 u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u63 Z1560 63),(R u117 Z2738 117),(R Z4113 u79 79)⟩,⟨⟨(R u4 Z554 4),(R Z6550 u108 108),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u117 Z1907 117),(R u57 Z2928 57),(R Z4454 u96 96)⟩,⟨⟨(R u68 Z999 68),Z7134,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2154,Z3357,(R Z4954 u79 79)⟩,⟨⟨Z1303,(R Z7759 u108 108),Z1303,Z1303⟩,(R u43 Z2419 43),Z3756,(R Z5371 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),Z5781,(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,(R u65 Z1694 65),(R u53 Z2755 53),(R Z4260 u90 90)⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z6654 u108 108),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,Z1972,(R u121 Z2945 121),Z4498⟩,⟨⟨(R u117 Z1067 117),(R Z7260 u108 108),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R u43 Z2215 43) u59 59),Z3547,(R Z5004 u79 79)⟩,⟨⟨Z1374,(R Z7803 u108 108),Z1374,Z1374⟩,Z2581,Z3803,Z5460⟩⟩,⟨⟨⟨(R Z277 u72 72),Z6134,(R Z277 u72 72),(R Z277 u72 72)⟩,Z1765,(R u117 Z2787 117),Z4361⟩,⟨⟨Z721,(R Z6858 u108 108),Z721,Z721⟩,Z2024,(R u121 Z3040 121),Z4581⟩,⟨⟨Z1125,Z7366,Z1125,Z1125⟩,Z2347,Z3613,(R Z5117 u96 96)⟩,⟨(R Z1469 u61 61),Z2660,Z3875,Z5528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5609 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1511,(R u53 Z2721 53),(R (R Z4070 u79 79) u96 96)⟩,⟨⟨(R u65 Z431 65),Z6366,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u68 Z1854 68),Z2895,(R Z4430 u96 96)⟩,⟨⟨Z941,(R Z7028 u108 108),Z941,Z941⟩,(R u57 Z2089 57),Z3209,Z4714⟩,⟨⟨(R (R Z1234 u72 72) u96 96),Z7733,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,(R u112 (R u78 Z2390 78) 112),Z3715,(R Z5338 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5685,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u63 Z1569 63),(R u117 Z2742 117),(R Z4128 u90 90)⟩,⟨⟨(R u4 Z566 4),(R Z6582 u108 108),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1919,(R u121 Z2932 121),(R Z4463 u96 96)⟩,⟨⟨(R u68 Z1010 68),Z7148,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2182,Z3413,(R Z4977 u79 79)⟩,⟨⟨Z1312,Z7764,Z1312,Z1312⟩,(R (R (R Z2453 u79 79) u107 107) u127 127),Z3778,(R Z5404 u90 90)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5830,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1712,(R u53 Z2759 53),(R Z4289 u90 90)⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z6738,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,Z1976,(R u57 Z2953 57),Z4516⟩,⟨⟨Z1090,Z7268,Z1090,Z1090⟩,(R Z2316 u61 61),Z3569,(R Z5034 u79 79)⟩,⟨⟨Z1391,(R Z7833 u108 108),Z1391,Z1391⟩,Z2585,Z3830,Z5486⟩⟩,⟨⟨⟨(R (R Z329 u72 72) u79 79),Z6154,(R (R Z329 u72 72) u79 79),(R (R Z329 u72 72) u79 79)⟩,Z1797,(R u63 (R u53 Z2808 53) 63),(R Z4370 u96 96)⟩,⟨⟨Z725,(R Z6869 u108 108),Z725,Z725⟩,Z2028,(R (R u124 (R Z3101 u108 108) 124) u128 128),Z4625⟩,⟨⟨(R u87 Z1160 87),Z7513,(R u87 Z1160 87),(R u87 Z1160 87)⟩,Z2356,Z3642,(R Z5125 u96 96)⟩,⟨(R Z1473 u61 61),Z2667,Z3880,Z5549⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5579,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1496,(R u124 Z2697 124),Z3885⟩,⟨⟨(R u4 Z353 4),Z6202,(R u4 Z353 4),(R u4 Z353 4)⟩,(R Z1817 u107 107),(R u117 Z2833 117),Z4405⟩,⟨⟨Z859,Z6907,Z859,Z859⟩,(R Z2055 u48 48),(R u121 (R u117 Z3148 117) 121),Z4644⟩,⟨⟨(R u87 Z1177 87),Z7531,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u112 (R u78 Z2378 78) 112),Z3679,Z5168⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5626 u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u78 Z1536 78),(R u53 Z2728 53),(R Z4082 u79 79)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6418,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1871,(R Z2909 u128 128),(R Z4445 u96 96)⟩,⟨⟨Z967,Z7097,Z967,Z967⟩,(R u121 Z2126 121),(R u64 (R u63 Z3273 63) 64),(R Z4919 u79 79)⟩,⟨⟨(R u121 Z1274 121),(R Z7743 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u43 Z2412 43),Z3729,(R (R Z5346 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5713,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1611,(R u117 Z2748 117),Z4150⟩,⟨⟨(R u78 Z633 78),Z6618,(R u78 Z633 78),(R u78 Z633 78)⟩,Z1939,(R u121 Z2937 121),Z4474⟩,⟨⟨Z1023,Z7208,Z1023,Z1023⟩,(R Z2188 u108 108),Z3500,(R (R Z4985 u79 79) u96 96)⟩,⟨⟨Z1349,Z7783,Z1349,Z1349⟩,(R u57 (R u53 Z2512 53) 57),Z3786,Z5427⟩⟩,⟨⟨⟨Z228,Z5998,Z228,Z228⟩,Z1752,(R u117 Z2780 117),(R Z4306 u90 90)⟩,⟨⟨(R u78 Z695 78),Z6802,(R u78 Z695 78),(R u78 Z695 78)⟩,Z2003,(R u124 (R u121 Z2974 121) 124),Z4546⟩,⟨⟨Z1102,Z7279,Z1102,Z1102⟩,Z2322,Z3585,(R Z5074 u90 90)⟩,⟨Z1396,Z2610,Z3841,(R Z5510 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5590 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1500,(R u124 Z2701 124),Z3954⟩,⟨⟨(R u65 Z415 65),Z6222,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u4 Z1828 4),(R u117 (R u87 Z2845 87) 117),Z4416⟩,⟨⟨Z903,(R Z6996 u108 108),Z903,Z903⟩,(R u112 Z2064 112),(R u64 Z3171 64),Z4685⟩,⟨⟨(R u87 Z1181 87),Z7542,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u78 Z2383 78),Z3686,Z5188⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5641 u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1556,(R u53 Z2735 53),(R Z4102 u79 79)⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z6542,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,(R u117 Z1900 117),(R u57 Z2918 57),(R Z4450 u96 96)⟩,⟨⟨(R u4 Z982 4),Z7131,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2147,Z3352,(R (R Z4950 u79 79) u90 90)⟩,⟨⟨(R u121 Z1280 121),Z7750,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2416,Z3738,(R Z5359 u90 90)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5766,(R u68 Z166 68),(R u68 Z166 68)⟩,(R Z1627 u16 16),(R u117 Z2752 117),Z4181⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z6636 u108 108),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,Z1949,(R u121 Z2942 121),Z4493⟩,⟨⟨(R u117 Z1058 117),Z7253,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u43 Z2198 43),Z3531,(R Z4992 u79 79)⟩,⟨⟨Z1369,Z7797,Z1369,Z1369⟩,(R u121 (R u117 Z2550 117) 121),Z3793,(R Z5441 u96 96)⟩⟩,⟨⟨⟨(R Z254 u14 14),Z6062,(R Z254 u14 14),(R Z254 u14 14)⟩,Z1762,(R u117 Z2784 117),(R Z4320 u96 96)⟩,⟨⟨Z717,Z6839,Z717,Z717⟩,Z2012,(R u121 Z2980 121),Z4570⟩,⟨⟨Z1115,Z7353,Z1115,Z1115⟩,Z2344,Z3594,(R Z5102 u96 96)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z2634 u59 59),Z3868,(R Z5516 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5598 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1505,(R u124 Z2709 124),(R Z4066 u79 79)⟩,⟨⟨(R u65 Z427 65),Z6350,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u4 Z1836 4),(R u64 Z2876 64),(R Z4425 u96 96)⟩,⟨⟨(R Z916 u90 90),Z7005,(R Z916 u90 90),(R Z916 u90 90)⟩,(R Z2079 u72 72),(R Z3206 u128 128),Z4702⟩,⟨⟨(R Z1207 u23 23),Z7663,(R Z1207 u23 23),(R Z1207 u23 23)⟩,(R u112 (R u78 Z2387 78) 112),Z3710,(R (R Z5327 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5668,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u63 Z1563 63),(R u117 Z2739 117),(R Z4114 u79 79)⟩,⟨⟨(R u4 Z555 4),(R Z6552 u108 108),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u117 Z1911 117),(R (R (R u57 Z2929 57) u59 59) u61 61),(R Z4456 u96 96)⟩,⟨⟨(R u68 Z1004 68),Z7135,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2160,Z3373,(R Z4962 u79 79)⟩,⟨⟨Z1305,(R Z7760 u108 108),Z1305,Z1305⟩,(R u63 (R u43 Z2420 43) 63),Z3763,(R Z5378 u90 90)⟩⟩,⟨⟨⟨Z175,Z5784,Z175,Z175⟩,(R u65 Z1698 65),(R u53 Z2756 53),(R (R Z4261 u90 90) u96 96)⟩,⟨⟨(R u78 Z684 78),Z6658,(R u78 Z684 78),(R u78 Z684 78)⟩,Z1973,Z2946,Z4505⟩,⟨⟨(R u117 Z1069 117),Z7261,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R (R Z2268 u48 48) u60 60),Z3563,(R Z5013 u79 79)⟩,⟨⟨Z1375,(R Z7808 u108 108),Z1375,Z1375⟩,Z2582,Z3805,Z5469⟩⟩,⟨⟨⟨Z281,Z6138,Z281,Z281⟩,(R u43 Z1782 43),(R u117 Z2788 117),Z4362⟩,⟨⟨Z722,Z6859,Z722,Z722⟩,Z2025,(R u124 Z3093 124),Z4582⟩,⟨⟨Z1126,Z7374,Z1126,Z1126⟩,Z2348,Z3614,(R Z5119 u96 96)⟩,⟨(R Z1470 u61 61),Z2661,Z3876,Z5530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5611 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1513,(R u53 Z2722 53),(R (R Z4072 u79 79) u96 96)⟩,⟨⟨Z436,Z6370,Z436,Z436⟩,(R u68 Z1857 68),Z2901,(R Z4432 u96 96)⟩,⟨⟨(R u87 Z950 87),Z7031,(R u87 Z950 87),(R u87 Z950 87)⟩,(R u57 (R u43 Z2095 43) 57),(R u64 (R u63 Z3221 63) 64),Z4716⟩,⟨⟨Z1235,Z7735,Z1235,Z1235⟩,Z2391,Z3718,(R (R Z5340 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5694,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u63 Z1572 63),(R u117 Z2743 117),(R Z4137 u96 96)⟩,⟨⟨Z599,Z6602,Z599,Z599⟩,Z1931,(R u121 Z2933 121),(R Z4464 u96 96)⟩,⟨⟨(R u68 Z1012 68),Z7178,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2183 u108 108),Z3424,(R (R Z4979 u79 79) u96 96)⟩,⟨⟨Z1313,Z7773,Z1313,Z1313⟩,(R u112 (R u80 Z2484 80) 112),Z3780,(R Z5406 u90 90)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5833,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1729,(R u53 Z2760 53),(R Z4293 u90 90)⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z6744,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,Z1977,(R u57 Z2954 57),Z4524⟩,⟨⟨Z1093,Z7269,Z1093,Z1093⟩,(R Z2318 u61 61),Z3570,(R Z5043 u79 79)⟩,⟨⟨Z1392,(R Z7843 u108 108),Z1392,Z1392⟩,Z2601,Z3833,Z5495⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6178,(R u4 Z335 4),(R u4 Z335 4)⟩,(R Z1813 u107 107),(R u53 Z2809 53),(R Z4372 u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z6874 u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2029,(R u124 (R Z3102 u108 108) 124),Z4629⟩,⟨⟨(R u87 Z1161 87),Z7523,(R u87 Z1161 87),(R u87 Z1161 87)⟩,Z2365,Z3671,Z5134⟩,⟨Z1474,(R Z2691 u60 60),Z3881,Z5562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5582,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1497,Z2698,Z3886⟩,⟨⟨Z387,Z6206,Z387,Z387⟩,Z1818,(R u117 Z2835 117),Z4406⟩,⟨⟨Z864,Z6913,Z864,Z864⟩,(R u112 Z2058 112),(R u121 (R u117 Z3149 117) 121),Z4673⟩,⟨⟨(R u87 Z1178 87),(R Z7534 u108 108),(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2379,Z3682,Z5170⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5628 u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u78 Z1546 78),(R u53 Z2729 53),(R Z4090 u79 79)⟩,⟨⟨(R u43 Z512 43),Z6462,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u53 Z1874 53),(R Z2910 u128 128),(R Z4446 u96 96)⟩,⟨⟨(R u4 Z973 4),Z7128,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u121 Z2128 121),Z3331,(R (R Z4938 u79 79) u90 90)⟩,⟨⟨(R u121 Z1276 121),Z7744,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u63 (R u43 Z2413 43) 63),Z3733,(R (R Z5347 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z5715,(R u68 Z159 68),(R u68 Z159 68)⟩,(R u64 Z1615 64),(R u117 Z2749 117),Z4169⟩,⟨⟨(R u78 Z634 78),Z6622,(R u78 Z634 78),(R u78 Z634 78)⟩,Z1942,(R u121 Z2938 121),Z4476⟩,⟨⟨(R u53 Z1032 53),Z7224,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u43 Z2191 43),Z3505,(R (R Z4986 u79 79) u96 96)⟩,⟨⟨(R Z1363 u59 59),Z7784,(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R u57 (R u53 Z2518 53) 57),Z3787,(R Z5431 u96 96)⟩⟩,⟨⟨⟨Z244,Z6000,Z244,Z244⟩,Z1755,(R u117 Z2781 117),(R Z4308 u90 90)⟩,⟨⟨(R u78 Z698 78),Z6821,(R u78 Z698 78),(R u78 Z698 78)⟩,Z2005,(R u124 (R u121 Z2975 121) 124),Z4548⟩,⟨⟨Z1103,(R Z7284 u108 108),Z1103,Z1103⟩,Z2334,Z3589,(R (R Z5075 u90 90) u96 96)⟩,⟨Z1397,Z2611,Z3854,(R Z5511 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5592 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1501,(R u124 Z2703 124),Z3958⟩,⟨⟨(R u65 Z418 65),Z6258,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u4 Z1831 4),(R u117 (R u87 Z2848 87) 117),(R Z4421 u96 96)⟩,⟨⟨(R Z911 u90 90),Z6997,(R Z911 u90 90),(R Z911 u90 90)⟩,(R u112 Z2067 112),(R u64 Z3174 64),Z4686⟩,⟨⟨Z1182,Z7553,Z1182,Z1182⟩,(R u78 Z2384 78),Z3690,(R (R Z5314 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5643 u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u63 Z1557 63),(R (R u53 Z2736 53) u61 61),(R Z4106 u79 79)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z6544,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,(R u117 Z1903 117),(R u57 Z2926 57),(R Z4452 u96 96)⟩,⟨⟨(R u4 Z986 4),(R Z7132 u108 108),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2149,Z3353,(R Z4952 u79 79)⟩,⟨⟨Z1296,(R Z7754 u108 108),Z1296,Z1296⟩,(R u63 Z2417 63),Z3739,(R Z5361 u90 90)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5775,(R u68 Z167 68),(R u68 Z167 68)⟩,(R u65 Z1689 65),Z2753,Z4182⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z6638,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,Z1951,(R u121 Z2943 121),Z4494⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z7254,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,(R u43 Z2207 43),Z3533,(R Z4994 u79 79)⟩,⟨⟨Z1372,Z7799,Z1372,Z1372⟩,(R u121 (R u117 Z2551 117) 121),Z3799,Z5450⟩⟩,⟨⟨⟨(R u78 Z262 78),Z6070,(R u78 Z262 78),(R u78 Z262 78)⟩,Z1763,(R u117 Z2785 117),Z4354⟩,⟨⟨Z718,Z6844,Z718,Z718⟩,Z2014,(R u124 (R u121 Z3027 121) 124),Z4573⟩,⟨⟨Z1116,Z7359,Z1116,Z1116⟩,Z2345,Z3595,Z5113⟩,⟨Z1455,(R Z2635 u59 59),Z3873,(R Z5517 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5604 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1507,(R u124 Z2710 124),(R Z4068 u79 79)⟩,⟨⟨(R u65 Z428 65),Z6358,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u68 Z1848 68),(R u64 Z2877 64),(R Z4428 u96 96)⟩,⟨⟨Z917,Z7006,Z917,Z917⟩,Z2083,(R Z3207 u128 128),Z4704⟩,⟨⟨(R u87 Z1212 87),Z7674,(R u87 Z1212 87),(R u87 Z1212 87)⟩,(R u112 Z2388 112),Z3712,(R Z5328 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5670,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1565,(R u117 Z2740 117),(R Z4116 u79 79)⟩,⟨⟨(R u4 Z560 4),Z6564,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u117 Z1914 117),(R u121 Z2930 121),(R Z4461 u96 96)⟩,⟨⟨(R u68 Z1006 68),Z7142,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2161,Z3380,(R (R Z4966 u79 79) u96 96)⟩,⟨⟨Z1309,(R Z7761 u108 108),Z1309,Z1309⟩,(R u63 Z2421 63),Z3775,(R Z5380 u90 90)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5824,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u65 Z1700 65),(R u53 Z2757 53),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u78 Z688 78),(R Z6674 u108 108),(R u78 Z688 78),(R u78 Z688 78)⟩,Z1974,(R u57 Z2951 57),Z4506⟩,⟨⟨Z1076,Z7263,Z1076,Z1076⟩,Z2295,Z3566,(R Z5017 u79 79)⟩,⟨⟨Z1388,Z7819,Z1388,Z1388⟩,Z2583,Z3806,Z5471⟩⟩,⟨⟨⟨(R Z302 u23 23),Z6140,(R Z302 u23 23),(R Z302 u23 23)⟩,Z1788,(R u117 Z2789 117),Z4364⟩,⟨⟨Z723,Z6863,Z723,Z723⟩,Z2026,(R (R u124 (R Z3099 u108 108) 124) u128 128),Z4583⟩,⟨⟨Z1127,(R Z7389 u108 108),Z1127,Z1127⟩,Z2353,Z3620,(R Z5121 u96 96)⟩,⟨(R Z1471 u61 61),Z2665,Z3877,Z5540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5612 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1515,(R u53 Z2724 53),(R Z4074 u79 79)⟩,⟨⟨Z440,Z6372,Z440,Z440⟩,(R u68 Z1860 68),Z2904,(R Z4437 u96 96)⟩,⟨⟨Z952,Z7043,Z952,Z952⟩,(R u121 Z2115 121),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R Z4907 u79 79)⟩,⟨⟨(R u57 Z1239 57),(R Z7736 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u78 Z2393 78),Z3719,(R (R Z5341 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5696,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u87 Z1590 87),(R u117 Z2744 117),(R Z4138 u96 96)⟩,⟨⟨Z615,Z6606,Z615,Z615⟩,Z1933,(R u121 Z2934 121),Z4470⟩,⟨⟨(R u68 Z1013 68),Z7184,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2184 u108 108),Z3427,(R (R Z4980 u79 79) u96 96)⟩,⟨⟨Z1314,Z7778,Z1314,Z1314⟩,(R u112 (R u80 Z2489 80) 112),Z3782,(R Z5413 u90 90)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5858,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1734,(R u53 Z2761 53),(R Z4297 u90 90)⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z6756,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,Z1984,(R u57 Z2955 57),Z4529⟩,⟨⟨Z1097,Z7270,Z1097,Z1097⟩,(R Z2319 u61 61),Z3574,(R Z5045 u79 79)⟩,⟨Z1393,Z2602,Z3835,Z5499⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6194,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1814,(R u63 (R u53 Z2817 53) 63),Z4374⟩,⟨⟨(R u65 Z840 65),Z6891,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2030,(R (R u124 (R Z3103 u108 108) 124) u128 128),Z4633⟩,⟨⟨(R u87 Z1163 87),(R Z7526 u108 108),(R u87 Z1163 87),(R u87 Z1163 87)⟩,(R u112 Z2375 112),Z3674,Z5136⟩,⟨Z1476,(R Z2692 u60 60),Z3882,Z5573⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16565 ok16565)
