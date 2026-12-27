import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36480 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3260681) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1022431475360464928) (lf 1646665) (lf 1646665)) (node (lf 1859779) (lf 8560226083593100328986) (lf 1859779) (lf 1859779))) (node (node (lf 2214731791) (lf 3522875) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833297) (lf 8855464075059188760628) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609573945547) (lf 1044959920737026108) (lf 122609573945547) (lf 122609573945547)) (node (lf 811051) (lf 6936804525309719674918) (lf 811051) (lf 811051))) (node (node (lf 3825410069) (lf 3408241) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 123159664394326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 7010609501709550452748) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057856721) (lf 8560289150480558047288) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10773348923201055662114) (lf 123157516910646) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 16980091053) (lf 1022399588314824718) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 1153018271562596372) (lf 1826911) (lf 1826911)) (lf 16577650871))) (node (node (node (lf 335897) (lf 3195157) (lf 335897) (lf 335897)) (node (lf 130304007577765) (lf 8412643133699505373228) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270277) (lf 1044959919126413348) (lf 14564270277) (lf 14564270277)) (node (lf 8707908163813707907236) (lf 6936804522011184791584) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11879587985) (lf 3227975) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 8043699252721969889338) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297806) (lf 1022435875957178438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194661) (lf 7969822198936891752496) (lf 7584194661) (lf 7584194661))) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (node (lf 466985) (lf 126459138850916) (lf 466985) (lf 466985)) (node (lf 122609976631447) (lf 8191020979543525720078) (lf 122609976631447) (lf 122609976631447)) (node (lf 974947) (lf 1153043563148984382) (lf 974947) (lf 974947))) (node (node (lf 56628540153895) (lf 113263388508236) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228325409) (lf 1022401787740766228) (lf 4228325409) (lf 4228325409)) (node (lf 140202833862875) (lf 1153040261795479572) (lf 140202833862875) (lf 140202833862875)) (lf 141304224719037))) (node (node (node (lf 5033385995) (lf 3211553) (lf 5033385995) (lf 5033385995)) (node (lf 11879669903) (lf 7896026217641687826484) (lf 11879669903) (lf 11879669903)) (node (lf 13893197963) (lf 1022420481317765168) (lf 13893197963) (lf 13893197963)) (node (lf 9076870067985174806694) (lf 1153025968949411872) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 3277145) (lf 12013756563) (lf 12013756563)) (node (lf 134702859493557) (lf 8486430127586663841868) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085573321) (lf 8190993956846249820172) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676909) (lf 1153030368069730352) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684845205) (lf 100067101294636) (lf 12684845205) (lf 12684845205)) (node (lf 94905178115550791936065562) (lf 8412724223781565628506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973401625) (lf 7969786151448175050766) (lf 5973401625) (lf 5973401625)) (node (lf 2056371) (lf 8560289163674697580624) (lf 2056371) (lf 2056371))) (node (node (lf 3288670247) (lf 131955220676686) (lf 3288670247) (lf 3288670247)) (node (lf 14161600707) (lf 1022407285433204758) (lf 14161600707) (lf 14161600707)) (node (lf 6510338129) (lf 1153012774138593302) (lf 6510338129) (lf 6510338129)) (lf 141304358953183))) (node (node (node (lf 1207006484530069517) (lf 3457325) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1071961176731336846) (lf 8043708256622689763380) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130306155323533) (lf 140749837197368) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 8560289137286418513952) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1252047979033067543) (lf 3391845) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 93696104730989123407855638) (lf 125358150811726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609772716176) (lf 8560009903114404757516) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718439) (lf 7674701319752812838968) (lf 17114718439) (lf 17114718439))) (node (node (lf 15100813465) (lf 113261777895476) (lf 15100813465) (lf 15100813465)) (node (lf 33539064504365) (lf 1022405085738827788) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825607806998102042) (lf 6493947549655459119124) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2023543)) (node (node (lf 12416589993) (lf 138552827412566) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 846761398985261082) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709622460577) (lf 8560226081394077073430) (lf 123709622460577) (lf 123709622460577)) (lf 141304291885296)))) (node (node (node (node (lf 548883) (lf 3195149) (lf 548883) (lf 548883)) (node (lf 33538393350157) (lf 139654083887216) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 140752723378208) (lf 7047028807) (lf 7047028807)) (node (lf 64328208785445) (lf 1153011675298037792) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 3288473613) (lf 3440961) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 7600977392753112088630) (lf 3959857203) (lf 3959857203)) (node (lf 114912858267791) (lf 1022425979815510078) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056429) (lf 8560136018197622521894) (lf 2056429) (lf 2056429))) (node (node (lf 5973155865) (lf 3506545) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 138552827412566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 8191246158425383026700) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419314385) (lf 1153025970828460092) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 99517413499043) (lf 139650191573046) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 1022408384407977998) (lf 8523341883) (lf 8523341883)) (node (lf 53332690001999) (lf 8560117993903508357140) (lf 53332690001999) (lf 53332690001999)) (lf 1693418338862694456))) (node (node (node (lf 1253521) (lf 3326229) (lf 1253521) (lf 1253521)) (node (lf 103915460010125) (lf 123156845821996) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 846767996055027750) (lf 15638143177) (lf 15638143177)) (node (lf 57731273252903) (lf 8191183119025716002848) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1543675923) (lf 3440975) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 8412643141396086767674) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750412365) (lf 1022435876628267088) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501029) (lf 7305757426680649449520) (lf 8389501029) (lf 8389501029))) (node (node (lf 12550627475) (lf 3391869) (lf 12550627475) (lf 12550627475)) (node (lf 833265998702641304) (lf 131956831289446) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804653068439) (lf 8191029986742780477454) (lf 135804653068439) (lf 135804653068439)) (node (lf 111830139851395718072385586) (lf 8560226106682844512324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1324114369164148775) (lf 123158993305676) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 4094042145) (lf 1022413882368851988) (lf 4094042145) (lf 4094042145)) (node (lf 122610245099727) (lf 6493947550754970746902) (lf 122610245099727) (lf 122610245099727)) (lf 1153060609606975676))) (node (node (node (lf 13624254603) (lf 3178789) (lf 13624254603) (lf 13624254603)) (node (lf 12819243151) (lf 7527109350565335220276) (lf 12819243151) (lf 12819243151)) (node (lf 1679437) (lf 1022439173015715888) (lf 1679437) (lf 1679437)) (node (lf 7584161895) (lf 8191237162221244547104) (lf 7584161895) (lf 7584161895))) (node (node (lf 1243022086067363858) (lf 3391835) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 6936804533563976614036) (lf 123158993305676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132505178595473) (lf 7969660049559096819724) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298240007367613317292) (lf 1153035865627951152) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12684894349) (lf 1409068) (lf 12684894349) (lf 12684894349)) (node (lf 103916399648923) (lf 9372081016405773746266) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509769) (lf 7674674275065304383502) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056518695862450) (lf 1153049062452035672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825541157) (lf 1785946) (lf 3825541157) (lf 3825541157)) (node (lf 1459208065542299714) (lf 846759199962005526) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 53332689952801) (lf 6936804516513626652694) (lf 53332689952801) (lf 53332689952801)) (lf 141304358756543))) (node (node (node (lf 13758505101) (lf 3375413) (lf 13758505101) (lf 13758505101)) (node (lf 3288702993) (lf 117659824472116) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 1022421581634715708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855486620552901755048) (lf 8560081973902582349860) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118209782145171) (lf 3359079) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 8043744299713359953998) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586627) (lf 1153012773467504652) (lf 6107586627) (lf 6107586627)) (node (lf 2089199) (lf 7674728341350577111096) (lf 2089199) (lf 2089199))) (node (node (lf 2617548835) (lf 123157382692916) (lf 2617548835) (lf 2617548835)) (node (lf 8389107765) (lf 1022418279878557708) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967331868874) (lf 8191075026037589147668) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 974903)) (node (node (lf 3959791659) (lf 126458467762266) (lf 3959791659) (lf 3959791659)) (node (lf 12027736550504854519879) (lf 1022431474957811738) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1013431976446263456) (lf 1153049058022850582) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 141304157569248)))) (node (node (node (node (lf 1597579) (lf 3326221) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 98967589650476) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973352521) (lf 846766896543399972) (lf 5973352521) (lf 5973352521)) (node (lf 130307766132933) (lf 6789194540624220913696) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5436219409) (lf 3178821) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 123157516910646) (lf 12282405043) (lf 12282405043)) (node (lf 113813078204559) (lf 140754334236734) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958091) (lf 1153030367398641702) (lf 1958091) (lf 1958091))) (node (node (lf 14563877015) (lf 3473779) (lf 14563877015) (lf 14563877015)) (node (lf 3825655861) (lf 131956025983066) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 1153035863212032012) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818464107210014928) (lf 1153035866433257532) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 125905692598437) (lf 117660227125306) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866551) (lf 1022424877082640398) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451415) (lf 7969840197942238478356) (lf 69825364451415) (lf 69825364451415)) (lf 1007707))) (node (node (node (lf 1646745) (lf 3277079) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 138550008840236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 1022425978204897318) (lf 6107537483) (lf 6107537483)) (node (lf 131407277777095) (lf 7674692299359418548256) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5570256915) (lf 3211601) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337364) (lf 125356808634426) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 1044959922616074328) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389500973) (lf 8560136023695180660784) (lf 8389500973) (lf 8389500973))) (node (node (lf 14698373275) (lf 3539325) (lf 14698373275) (lf 14698373275)) (node (lf 101717040758936) (lf 8265123247394833252438) (lf 101717040758936) (lf 101717040758936)) (node (lf 9076798002144061571222) (lf 7969714093854136991758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007251) (lf 1153049061109858372) (lf 2007251) (lf 2007251))) (node (node (lf 15503532199) (lf 138552156323916) (lf 15503532199) (lf 15503532199)) (node (lf 1441185969645944864) (lf 1022424877485293588) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9371954918371161194702) (lf 7231844335302459260950) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 69826975096895))) (node (node (node (lf 11476885643) (lf 3309861) (lf 11476885643) (lf 11476885643)) (node (lf 11476983951) (lf 9297996781644673400884) (lf 11476983951) (lf 11476983951)) (node (lf 44535388872717) (lf 846777891659677752) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258185) (lf 8560181050895361425440) (lf 7047258185) (lf 7047258185))) (node (node (lf 10268876947) (lf 3342685) (lf 10268876947) (lf 10268876947)) (node (lf 9002857884217955877012) (lf 138552156323916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556881) (lf 8191029985643268849676) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211023) (lf 1153049059767681072) (lf 7584211023) (lf 7584211023))) (node (node (lf 103364831690900) (lf 125355869110316) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224227824150620029082) (lf 9372081019704308629600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123159866687640) (lf 1153030365788028942) (lf 123159866687640) (lf 123159866687640)) (lf 958517)) (node (node (lf 7046897705) (lf 1966192) (lf 7046897705) (lf 7046897705)) (node (lf 125907840311491) (lf 1022431474689376278) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 8191183113528157863958) (lf 53332287299617) (lf 53332287299617)) (lf 9445881521099734106302))) (node (node (node (lf 148435143614474) (lf 3522869) (lf 148435143614474) (lf 148435143614474)) (node (lf 7583703057) (lf 126455917625396) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 1022425979681292348) (lf 1695823) (lf 1695823)) (node (lf 909421) (lf 1153022670682914852) (lf 909421) (lf 909421))) (node (node (lf 117659959230615) (lf 3178857) (lf 117659959230615) (lf 117659959230615)) (node (lf 135802102669479) (lf 8265123242996786741326) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 1153018271025725452) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 1153030368606601272) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476983971) (lf 138550545711156) (lf 11476983971) (lf 11476983971)) (node (lf 12685107381) (lf 1022424876948422668) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 7674584206371291693076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 7986798679)) (node (node (lf 11611234467) (lf 125359358771296) (lf 11611234467) (lf 11611234467)) (node (lf 127007486173379) (lf 1022408385615937568) (lf 127007486173379) (lf 127007486173379)) (node (lf 1153045214162190496) (lf 8560009910810986151962) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3260675)))) (node (node (node (node (lf 106663500726410) (lf 3260687) (lf 106663500726410) (lf 106663500726410)) (node (lf 95119232770189) (lf 9297996777246626889772) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 1022425978070679588) (lf 14027399367) (lf 14027399367)) (node (lf 128108474179749) (lf 7969786161343779700768) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940559) (lf 3293509) (lf 14026940559) (lf 14026940559)) (node (lf 12550856883) (lf 8486529194683838267446) (lf 12550856883) (lf 12550856883)) (node (lf 131406606491791) (lf 1022439174357893188) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056395) (lf 1153040263003439142) (lf 2056395) (lf 2056395))) (node (node (lf 12416458905) (lf 3408249) (lf 12416458905) (lf 12416458905)) (node (lf 3825655833) (lf 126458870415456) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 5903624714399380570126) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445818464106941382832) (lf 1153049060572987452) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1026919682362613922) (lf 126456320278586) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 4228358201) (lf 1022439170734014478) (lf 4228358201) (lf 4228358201)) (node (lf 12913288357932669026390) (lf 1153030366190682132) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 2056411))) (node (node (node (lf 1006739467) (lf 3195163) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 8855473077860397006892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698520779) (lf 1044959919260631078) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394310) (lf 1153024869437767712) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161191059) (lf 3424599) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995733) (lf 9298140900131284402234) (lf 103915996995733) (lf 103915996995733)) (node (lf 101553901350691461298454544) (lf 5460875833932270125068) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177933) (lf 1153025970023153712) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805797013) (lf 3441023) (lf 10805797013) (lf 10805797013)) (node (lf 34638576115739) (lf 9371954913417183887446) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 8191102044336818536462) (lf 1777753) (lf 1777753)) (node (lf 2023635) (lf 1153043563685855302) (lf 2023635) (lf 2023635))) (node (node (lf 15503646887) (lf 119860592590926) (lf 15503646887) (lf 15503646887)) (node (lf 13356277955) (lf 1022439171136667668) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621446862) (lf 1153009475603660822) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 14093884496544902398014))) (node (node (node (lf 1206988890464952330) (lf 3309863) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 855780697633505422) (lf 8486421107193269551156) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912724082829) (lf 1022424879901212728) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404901) (lf 8560226086891635212320) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 8855473095452583051340) (lf 34638441930775) (lf 34638441930775)) (node (lf 8265082710607389065360) (lf 7231844329804901122060) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194343) (lf 8191201146618365050936) (lf 16175194343) (lf 16175194343))) (node (node (lf 1318945) (lf 139649520484396) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 1022395190134030348) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 1153049057485979662) (lf 1794139) (lf 1794139)) (lf 16980549861)) (node (node (lf 15637749927) (lf 123159664394326) (lf 15637749927) (lf 15637749927)) (node (lf 125357748953282) (lf 1022407285701640218) (lf 125357748953282) (lf 125357748953282)) (node (lf 141302345490641) (lf 1153024868766679062) (lf 141302345490641) (lf 141302345490641)) (lf 141304359002353))) (node (node (node (lf 13892706443) (lf 3359035) (lf 13892706443) (lf 13892706443)) (node (lf 16174686381) (lf 8412679166894570913844) (lf 16174686381) (lf 16174686381)) (node (lf 52232104501263) (lf 1022435875286089788) (lf 52232104501263) (lf 52232104501263)) (node (lf 909411) (lf 1153049058962374692) (lf 909411) (lf 909411))) (node (node (lf 2214797335) (lf 3391851) (lf 2214797335) (lf 2214797335)) (node (lf 100617327796375) (lf 8486529207877977800782) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 7305739392490930634764) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 1153035866164822072) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 55528357437477) (lf 113261912113206) (lf 55528357437477) (lf 55528357437477)) (node (lf 16980091067) (lf 1022439170599796748) (lf 16980091067) (lf 16980091067)) (node (lf 8389402701) (lf 7231916391796985692180) (lf 8389402701) (lf 8389402701)) (lf 17114783959)) (node (node (lf 1532075) (lf 126459138850916) (lf 1532075) (lf 1532075)) (node (lf 1035941177416278210) (lf 1022420480244023328) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 811075) (lf 1153018271965249562) (lf 811075) (lf 811075)) (lf 3383707))))) (node (node (node (node (node (lf 286731) (lf 3293449) (lf 286731) (lf 286731)) (node (lf 33538124898341) (lf 138553901154406) (lf 33538124898341) (lf 33538124898341)) (node (lf 4899528773) (lf 1022435873407041568) (lf 4899528773) (lf 4899528773)) (node (lf 1859747) (lf 1153035864151556122) (lf 1859747) (lf 1859747))) (node (node (lf 3288473615) (lf 3350935) (lf 3288473615) (lf 3288473615)) (node (lf 1080961228892078224) (lf 9371972909123995729972) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858300559) (lf 140750105632828) (lf 114912858300559) (lf 114912858300559)) (node (lf 109412288176133264657432618) (lf 8560118003799113007142) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5972893717) (lf 3441009) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 125358687682646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 1153024868095590412) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 1153043562746331192) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10773348927599102173218) (lf 125356540198966) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1135011022429913260) (lf 1022401787338113038) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690034775) (lf 7010591491709087449108) (lf 53332690034775) (lf 53332690034775)) (lf 7047159865))) (node (node (node (lf 598041) (lf 3227925) (lf 598041) (lf 598041)) (node (lf 103915728511117) (lf 8486430109994477797420) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012101) (lf 140752723410980) (lf 15638012101) (lf 15638012101)) (node (lf 9003056068993060733092) (lf 7010591498306157215776) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14027071633) (lf 3260743) (lf 14027071633) (lf 14027071633)) (node (lf 6863008549520194945170) (lf 8412634134196832010298) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125265038) (lf 1022439174492110918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389533805) (lf 8191183127821809025072) (lf 8389533805) (lf 8389533805))) (node (node (lf 1270064574753816586) (lf 3187075) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 466969) (lf 131956697071716) (lf 466969) (lf 466969)) (node (lf 118211661586583) (lf 8559955861018387841038) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 7674737355146901635140) (lf 974899) (lf 974899))) (node (node (lf 1324087979945549858) (lf 1671244) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 4228259873) (lf 1022405086275698708) (lf 4228259873) (lf 4228259873)) (node (lf 123710025162959) (lf 8560289130689348747284) (lf 123710025162959) (lf 123710025162959)) (lf 141304224653501))) (node (node (node (lf 9597722763) (lf 3244321) (lf 9597722763) (lf 9597722763)) (node (lf 12819243175) (lf 8043600170231632674868) (lf 12819243175) (lf 12819243175)) (node (lf 14698504387) (lf 1022424879364341808) (lf 14698504387) (lf 14698504387)) (node (lf 1908841) (lf 7305793446681575456800) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3293529) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 9298086866831360507980) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178595529) (lf 1152999579327774732) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980484301) (lf 7969930285327948841008) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684845197) (lf 102266124582956) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124557991190806554) (lf 9298167939321234718810) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288969) (lf 1153018271159943182) (lf 6510288969) (lf 6510288969)) (node (lf 1859795) (lf 1153043564356943952) (lf 1859795) (lf 1859795))) (node (node (lf 3825541159) (lf 138552290541646) (lf 3825541159) (lf 3825541159)) (node (lf 14161633475) (lf 1022408384944848918) (lf 14161633475) (lf 14161633475)) (node (lf 6510338081) (lf 6789194535126662774806) (lf 6510338081) (lf 6510338081)) (lf 141304358953151))) (node (node (node (lf 11610988683) (lf 3522861) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176328683662) (lf 8412643138097551884340) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130305886822541) (lf 140752723574840) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388457) (lf 1153043561135718432) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1252047979033059346) (lf 3424613) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 93696104730989123407757334) (lf 126457662455886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 1153009474932572172) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 8191210153817619808312) (lf 16040911055) (lf 16040911055))) (node (node (lf 15100813457) (lf 1474612) (lf 15100813457) (lf 15100813457)) (node (lf 68723570860085) (lf 1022407284762116108) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245066955) (lf 6493974571253223391252) (lf 122610245066955) (lf 122610245066955)) (lf 1040503)) (node (node (lf 15637815465) (lf 139652339056726) (lf 15637815465) (lf 15637815465)) (node (lf 12027664488512367419458) (lf 1022420479841370138) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 141302345441441) (lf 1153035863883120662) (lf 141302345441441) (lf 141302345441441)) (lf 141304291885280)))) (node (node (node (node (lf 1161964990027153418) (lf 3244301) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 33538124849165) (lf 6862999537914772619308) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 1022408385884373028) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280644) (lf 6789149504627947126816) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957261) (lf 3473729) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 112162400469046) (lf 3557187603) (lf 3557187603)) (node (lf 122609573945487) (lf 1022431477373730878) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941707) (lf 1153024869840420902) (lf 1941707) (lf 1941707))) (node (node (lf 10268893333) (lf 3359091) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 123159932829786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 1153030365653811212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419314353) (lf 1153029269363392572) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 125905692565667) (lf 112162668904506) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341879) (lf 1022413881966198798) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701911) (lf 1153022669609173012) (lf 69825498701911) (lf 69825498701911)) (lf 1693418338057388088))) (node (node (node (lf 1384593) (lf 3162391) (lf 1384593) (lf 1384593)) (node (lf 130304812884133) (lf 125355869110316) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769540) (lf 1022420480646676518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563847118798918) (lf 8560118000500578123808) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812111379) (lf 3457359) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 117660227125306) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434573) (lf 1022439175163199568) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693645) (lf 7674692308155511570480) (lf 7315693645) (lf 7315693645))) (node (node (lf 14698111123) (lf 3416479) (lf 14698111123) (lf 14698111123)) (node (lf 101717040857256) (lf 138553901154406) (lf 101717040857256) (lf 101717040857256)) (node (lf 135804116066455) (lf 6493974567954688507918) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023669) (lf 1153035866970128452) (lf 2023669) (lf 2023669))) (node (node (lf 1324114369164140578) (lf 125358016593996) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 3825606689) (lf 1022418280415428628) (lf 3825606689) (lf 3825606689)) (node (lf 140202699612375) (lf 1153006177068728342) (lf 140202699612375) (lf 140202699612375)) (lf 1153060609606910140))) (node (node (node (lf 10403045515) (lf 3195173) (lf 10403045515) (lf 10403045515)) (node (lf 16040583345) (lf 7600896326860307644468) (lf 16040583345) (lf 16040583345)) (node (lf 44535388921869) (lf 1044959919931719728) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047274537) (lf 8560172043696106668064) (lf 7047274537) (lf 7047274537))) (node (node (lf 151734215417874) (lf 3195229) (lf 151734215417874) (lf 151734215417874)) (node (lf 9002857885867424759972) (lf 125358016593996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 8191020978444014092300) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 8191327243009885143088) (lf 1957999) (lf 1957999))) (node (node (lf 12684796045) (lf 117659287601196) (lf 12684796045) (lf 12684796045)) (node (lf 105015911276699) (lf 8486529217773582450784) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509721) (lf 8191183109130111352846) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007157) (lf 1153049062854688862) (lf 2007157) (lf 2007157))) (node (node (lf 7046766629) (lf 1835104) (lf 7046766629) (lf 7046766629)) (node (lf 11953940561512800755778) (lf 1022420479572934678) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6510288977) (lf 7305739397988488773654) (lf 6510288977) (lf 6510288977)) (lf 140204310257855))) (node (node (node (lf 13758734477) (lf 3391797) (lf 13758734477) (lf 13758734477)) (node (lf 7583703085) (lf 119858847760436) (lf 7583703085) (lf 7583703085)) (node (lf 1062963875027697804) (lf 882808887701962812) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1049465172316979368) (lf 1153018272636338212) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100065759912082) (lf 3408231) (lf 100065759912082) (lf 100065759912082)) (node (lf 105015777091735) (lf 8265105228598277226574) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586579) (lf 7231916387398939181068) (lf 6107586579) (lf 6107586579)) (node (lf 1958095) (lf 1153029269094957112) (lf 1958095) (lf 1958095))) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (node (lf 8389107757) (lf 846753702403866636) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967331868826) (lf 8560009907512451268628) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8523800679)) (node (node (lf 3959775267) (lf 131956025983066) (lf 3959775267) (lf 3959775267)) (node (lf 12027736550504854511682) (lf 1022435873004388378) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1153045214564909216) (lf 6493974574551758274586) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 8264952087519248678956) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047094345) (lf 1022420480512458788) (lf 7047094345) (lf 7047094345)) (node (lf 130307766132901) (lf 6936768493214165762080) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9731956877) (lf 3195205) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 125356540198966) (lf 12550840499) (lf 12550840499)) (node (lf 122609439694991) (lf 1022425980218163268) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958059) (lf 8191291208715307974694) (lf 1958059) (lf 1958059))) (node (node (lf 10805780629) (lf 3539315) (lf 10805780629) (lf 10805780629)) (node (lf 3825655849) (lf 138553095848026) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881991) (lf 1153040261258608652) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445818464107210014896) (lf 8191327249606954909756) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 125906229502117) (lf 119859250413626) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 1022425976594284558) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451407) (lf 8560136008302017871892) (lf 69825364451407) (lf 69825364451407)) (lf 1007675))) (node (node (node (lf 1646761) (lf 3293463) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 139649520484396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 1022431475763118118) (lf 6107553867) (lf 6107553867)) (node (lf 135805324288167) (lf 7969840204539308245024) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10134659219) (lf 3244369) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 131953878499386) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843418129) (lf 140752723837016) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315497005) (lf 1153024870511509552) (lf 7315497005) (lf 7315497005))) (node (node (lf 120409073868947) (lf 3359103) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716906541208) (lf 9298140915524447191126) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076770979996205891734) (lf 8191075022739054264334) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007219) (lf 8560226107782356140102) (lf 2007219) (lf 2007219))) (node (node (lf 12282290339) (lf 139651667968076) (lf 12282290339) (lf 12282290339)) (node (lf 1441184869865881632) (lf 1022425976996937748) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1008928926708973774) (lf 7674566193072293806102) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 69826438225983))) (node (node (node (lf 13624369291) (lf 3162407) (lf 13624369291) (lf 13624369291)) (node (lf 12819193999) (lf 7600977391653600460852) (lf 12819193999) (lf 12819193999)) (node (lf 5436448781) (lf 1022420481854636088) (lf 5436448781) (lf 5436448781)) (node (lf 7047258153) (lf 1153030366995988512) (lf 7047258153) (lf 7047258153))) (node (node (lf 12147925139) (lf 3162463) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424645268) (lf 139651667968076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353737) (lf 8559964867118130970636) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735143) (lf 7010609525898806263864) (lf 8523735143) (lf 8523735143))) (node (node (lf 103364831690892) (lf 126455380754476) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224227824150619963546) (lf 9298194966416557129828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311374549144) (lf 8560226076996030562318) (lf 119311374549144) (lf 119311374549144)) (lf 8389566565)) (node (node (lf 11342766245) (lf 2064508) (lf 11342766245) (lf 11342766245)) (node (lf 125907840344261) (lf 1022435872735952918) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179345) (lf 8560117995003019984918) (lf 123710025179345) (lf 123710025179345)) (lf 9445881521099733975230))) (node (node (node (lf 1216014781417381898) (lf 3359031) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 11216124826914660876304) (lf 131953475846196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232238784583) (lf 936852083230507068) (lf 52232238784583) (lf 52232238784583)) (node (lf 893027) (lf 7674692301558441803812) (lf 893027) (lf 893027))) (node (node (lf 117659959222418) (lf 3260777) (lf 117659959222418) (lf 117659959222418)) (node (lf 135802102669463) (lf 9371927887421373104206) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569923) (lf 6936804511016068513804) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992432) (lf 7969930289725995352120) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013854883) (lf 139650057355316) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021045) (lf 1022425976460066828) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510305357) (lf 8560027921910960783380) (lf 6510305357) (lf 6510305357)) (lf 7986798647)) (node (node (lf 12550774955) (lf 131956428636256) (lf 12550774955) (lf 12550774955)) (node (lf 127008023044291) (lf 1022413883174158368) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859683) (lf 6789194537325686030362) (lf 1859683) (lf 1859683)) (lf 3293443)))) (node (node (node (node (lf 204817) (lf 3293455) (lf 204817) (lf 204817)) (node (lf 103915460059277) (lf 112161729380396) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564270279) (lf 1022431475628900388) (lf 14564270279) (lf 14564270279)) (node (lf 134705543946405) (lf 8191147090228696973344) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10805715085) (lf 3342661) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 8855473083357955145782) (lf 12282388643) (lf 12282388643)) (node (lf 8781650092566125297862) (lf 1044959921273897028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1663147) (lf 6936804530807277813808) (lf 1663147) (lf 1663147))) (node (node (lf 14563942553) (lf 3424633) (lf 14563942553) (lf 14563942553)) (node (lf 3825639465) (lf 131956428636256) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 6493920524759159963662) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818463007429755056) (lf 7969930293024530235454) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1026919682631049378) (lf 131953878499386) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228358193) (lf 1044959917650018318) (lf 4228358193) (lf 4228358193)) (node (lf 12913288357932669026382) (lf 8191291198819703324692) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 2056379))) (node (node (node (lf 1812045835) (lf 3244315) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 6863008549512073887796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 140752723427366) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394278) (lf 7674701306558673305632) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 3178841) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 113263388508236) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461164236816) (lf 5903597691702104670220) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177901) (lf 7674728336952530599984) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805797005) (lf 3473791) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550665770) (lf 8486529212276024311894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348809) (lf 1153012773601722382) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023603) (lf 1153049061244076102) (lf 2023603) (lf 2023603))) (node (node (lf 1035927981128999074) (lf 123159127523406) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13624713411) (lf 1044959918052671508) (lf 13624713411) (lf 13624713411)) (node (lf 1144036915530088654) (lf 6789140491931134230550) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 14093884496544365527102))) (node (node (node (lf 1207006482650996746) (lf 3326247) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1071961176731369638) (lf 8855355988668131672116) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 112713566560397) (lf 1022431476971077688) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608659625) (lf 1153035864554209312) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1252030384833749010) (lf 3342687) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 31339772698647) (lf 117661569302606) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855378520966094717072) (lf 7674566187574735667212) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114734831) (lf 8560136028093227171896) (lf 17114734831) (lf 17114734831))) (node (node (lf 6509830169) (lf 100067638165556) (lf 6509830169) (lf 6509830169)) (node (lf 4094124085) (lf 1022398488668962828) (lf 4094124085) (lf 4094124085)) (node (lf 6376087635) (lf 5903633724897170210836) (lf 6376087635) (lf 6376087635)) (lf 16980549813)) (node (node (lf 11879653541) (lf 125358687682646) (lf 11879653541) (lf 11879653541)) (node (lf 125358017388738) (lf 1022408385213284378) (lf 125358017388738) (lf 125358017388738)) (node (lf 123710025113761) (lf 1153025968278323222) (lf 123710025113761) (lf 123710025113761)) (lf 141304359002337))) (node (node (node (lf 113259362508938) (lf 3391803) (lf 113259362508938) (lf 113259362508938)) (node (lf 16174686377) (lf 8265123228703135580212) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465414) (lf 999902478013808700) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909387) (lf 6789194543922755797030) (lf 909387) (lf 909387))) (node (node (lf 3825410071) (lf 3457387) (lf 3825410071) (lf 3825410071)) (node (lf 105015642742935) (lf 9298185947122674466894) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721043) (lf 7674674273965792755724) (lf 52232775721043) (lf 52232775721043)) (node (lf 141303419363537) (lf 8191327247407931654200) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 55528894308389) (lf 1490998) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685058221) (lf 1044959917515800588) (lf 12685058221) (lf 12685058221)) (node (lf 191321466421324) (lf 7674638249566820237332) (lf 191321466421324) (lf 191321466421324)) (lf 17114783927)) (node (node (lf 1400971) (lf 131956697071716) (lf 1400971) (lf 1400971)) (node (lf 1035945575462789314) (lf 1022421579755667488) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 811043) (lf 1153022670011826202) (lf 811043) (lf 811043)) (lf 3178761))))) (node (node (node (node (node (lf 548875) (lf 3326217) (lf 548875) (lf 548875)) (node (lf 33538393350181) (lf 139653412798566) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 1022439171941974048) (lf 5436416071) (lf 5436416071)) (node (lf 1876069) (lf 1153049058291286042) (lf 1876069) (lf 1876069))) (node (node (lf 5435957263) (lf 3375425) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 8855473082258443518004) (lf 1466419) (lf 1466419)) (node (lf 122609573945543) (lf 140754334220348) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958125) (lf 1153022670817132582) (lf 1958125) (lf 1958125))) (node (node (lf 3825475609) (lf 3457393) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 126458199326806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470535) (lf 8191237151226128269324) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419347153) (lf 1153049060304551992) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 99517145063587) (lf 131953610063926) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 1022405085873045518) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 7231952420594004721684) (lf 53332690034767) (lf 53332690034767)) (lf 1693418338862825560))) (node (node (node (lf 598057) (lf 3277077) (lf 598057) (lf 598057)) (node (lf 130304812916909) (lf 117659287601196) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564335817) (lf 1022413883576811558) (lf 14564335817) (lf 14564335817)) (node (lf 9003074083391570215076) (lf 7674674284960909033504) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027202705) (lf 3293511) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 113262180548666) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 1044959921408114758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194637) (lf 8560118009296671146032) (lf 7584194637) (lf 7584194637))) (node (node (lf 1270064576834265106) (lf 3219847) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 101717107974313) (lf 138553766936676) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804653068487) (lf 1153002877996924942) (lf 135804653068487) (lf 135804653068487)) (node (lf 811091) (lf 8560181070686570725444) (lf 811091) (lf 811091))) (node (node (lf 1324114368224616482) (lf 117661435084876) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 4094107697) (lf 1022407285298987028) (lf 4094107697) (lf 4094107697)) (node (lf 140202833862871) (lf 1153043560330412052) (lf 140202833862871) (lf 140202833862871)) (lf 1153060609606975724))) (node (node (node (lf 10403029131) (lf 3277089) (lf 10403029131) (lf 10403029131)) (node (lf 11879637135) (lf 8486322028001467220020) (lf 11879637135) (lf 11879637135)) (node (lf 14698504331) (lf 1022425978875985968) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243941) (lf 7674728328156437577760) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 3342681) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 117661435084876) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353743) (lf 5903624713299868942348) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980484269) (lf 8191291214212866113584) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805747853) (lf 112161729380396) (lf 10805747853) (lf 10805747853)) (node (lf 105016045559987) (lf 9371954915616207143002) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288921) (lf 6936804512115580141582) (lf 6510288921) (lf 6510288921)) (node (lf 1859763) (lf 1153049061915164752) (lf 1859763) (lf 1859763))) (node (node (lf 7046766631) (lf 139651802185806) (lf 7046766631) (lf 7046766631)) (node (lf 8338874188302428700867) (lf 1022413882503069718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 7969786155846221561878) (lf 53332690018385) (lf 53332690018385)) (lf 141304358887647))) (node (node (node (lf 13758472331) (lf 3260721) (lf 13758472331) (lf 13758472331)) (node (lf 1450033) (lf 8486430114392524308532) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 140749837393976) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080992019110461640) (lf 1153049058693939232) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118207768879251) (lf 3457381) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091763) (lf 131955220676686) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107619411) (lf 1153011673955860492) (lf 6107619411) (lf 6107619411)) (node (lf 1958119) (lf 8560145035292481929272) (lf 1958119) (lf 1958119))) (node (node (lf 123156108083344) (lf 117659824472116) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570860077) (lf 1022408384273760268) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245066907) (lf 6789122476433113088020) (lf 122610245066907) (lf 122610245066907)) (lf 974951)) (node (node (lf 15637881001) (lf 123159932829786) (lf 15637881001) (lf 15637881001)) (node (lf 12027736546106405347394) (lf 1022424877887946778) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 141302345375905) (lf 1153040261929697302) (lf 141302345375905) (lf 141302345375905)) (lf 1157564759124345056)))) (node (node (node (node (lf 1204363) (lf 3260685) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 7527082324569524437036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286981) (lf 1022413883442593828) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280612) (lf 8560036935707285307424) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288604689) (lf 3522881) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 113261912113206) (lf 3959873587) (lf 3959873587)) (node (lf 131405666967695) (lf 1022435875420307518) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941675) (lf 1153025969352065062) (lf 1941675) (lf 1941675))) (node (node (lf 10805780631) (lf 3391859) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (node (lf 122610110882003) (lf 8191291194421656813580) (lf 122610110882003) (lf 122610110882003)) (node (lf 132506789224625) (lf 1153030368875036732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 125906229436579) (lf 113262180548666) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705591) (lf 1022418280012775438) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 7231970434992514236436) (lf 69825498701903) (lf 69825498701903)) (lf 1024123))) (node (node (node (lf 1646737) (lf 3211543) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 126455380754476) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1022421580158320678) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 1153022670414479392) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812127763) (lf 3490127) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 119859250413626) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192783) (lf 1044959922079203408) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693613) (lf 7969840213335401267248) (lf 7315693613) (lf 7315693613))) (node (node (lf 12550627467) (lf 3441021) (lf 12550627467) (lf 12550627467)) (node (lf 101717040857240) (lf 139653412798566) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798002144061571270) (lf 6789122473134578204686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056437) (lf 8560262135479863541828) (lf 2056437) (lf 2056437))) (node (node (lf 11342766243) (lf 126457528238156) (lf 11342766243) (lf 11342766243)) (node (lf 1441185969646010416) (lf 846758100450377748) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 140202699612367) (lf 6493974572352735019030) (lf 140202699612367) (lf 140202699612367)) (lf 1139548161054703804))) (node (node (node (lf 11476787339) (lf 3227941) (lf 11476787339) (lf 11476787339)) (node (lf 16040468623) (lf 102266661453876) (lf 16040468623) (lf 16040468623)) (node (lf 5167996997) (lf 140752723509296) (lf 5167996997) (lf 5167996997)) (node (lf 7584161893) (lf 1153029267484344352) (lf 7584161893) (lf 7584161893))) (node (node (lf 1243022086067363858) (lf 3244381) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 9002857885867424759956) (lf 126457528238156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132505178579145) (lf 8559955859918876213260) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211047) (lf 1153040263674527792) (lf 7584211047) (lf 7584211047))) (node (node (lf 846764701211852940) (lf 119858310889516) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911211163) (lf 8855464099248444571744) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159866687688) (lf 1153022669206519822) (lf 123159866687688) (lf 123159866687688)) (lf 1024117)) (node (node (lf 3825606697) (lf 1867876) (lf 3825606697) (lf 3825606697)) (node (lf 1459221259681833026) (lf 1022424877619511318) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 6510288929) (lf 7674674279463350894614) (lf 6510288929) (lf 6510288929)) (lf 140203773386943))) (node (node (node (lf 918828891648401546) (lf 3424565) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62125695672337) (lf 123157382692916) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062962225558880396) (lf 1022424880169648188) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080992019110232232) (lf 7674674287159932289060) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 117657945956498) (lf 3424615) (lf 117657945956498) (lf 117657945956498)) (node (lf 135802505339063) (lf 8412679181188222074958) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698602707) (lf 7674638245168773726220) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 7969885253729721565240) (lf 1974385) (lf 1974385))) (node (node (lf 11476967587) (lf 126455917625396) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 1022420478901846028) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126021967331803290) (lf 1153009475469443092) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8523800663)) (node (node (lf 3959775243) (lf 138553095848026) (lf 3959775243) (lf 3959775243)) (node (lf 118211393167559) (lf 1044959918455324698) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214564843680) (lf 7231844337501482516506) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 9297969755648862617644) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047159881) (lf 1022421580024102948) (lf 7047159881) (lf 7047159881)) (node (lf 134705812644037) (lf 7010555469509138186272) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10805715087) (lf 3227973) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 126456051843126) (lf 12148170915) (lf 12148170915)) (node (lf 122609439662223) (lf 1022431477776384068) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859787) (lf 1153035864956862502) (lf 1859787) (lf 1859787))) (node (node (lf 12416393365) (lf 3252619) (lf 12416393365) (lf 12416393365)) (node (lf 466999) (lf 139652607492186) (lf 466999) (lf 466999)) (node (lf 135804653084887) (lf 1153043559793541132) (lf 135804653084887) (lf 135804653084887)) (node (lf 8892402629997261095088) (lf 1153040264479834172) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 810742502202319010) (lf 123157785346106) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 17114325175) (lf 1022431474152505358) (lf 17114325175) (lf 17114325175)) (node (lf 69825364418639) (lf 1153024868632461332) (lf 69825364418639) (lf 69825364418639)) (lf 2072827))) (node (node (node (lf 109962438312080) (lf 3326231) (lf 109962438312080) (lf 109962438312080)) (node (lf 8707655931444491223180) (lf 8265123224305089069100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 1022435873809694758) (lf 13893214411) (lf 13893214411)) (node (lf 128108608413863) (lf 8191201133424225517600) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 3260753) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 139650460008506) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553310987325458780586000) (lf 1044959923018727518) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177957) (lf 7674701315354766327856) (lf 16175177957) (lf 16175177957))) (node (node (lf 120409073868939) (lf 3383707) (lf 120409073868939) (lf 120409073868939)) (node (lf 1531963) (lf 9371927891819419615318) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 8560009904213916385294) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056439) (lf 1153035867104346182) (lf 2056439) (lf 2056439))) (node (node (lf 15503515811) (lf 1687630) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 1022431474555158548) (lf 1597507) (lf 1597507)) (node (lf 1144037465621479638) (lf 7969714098252183502870) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 14093884496544902529118))) (node (node (node (lf 7453250302387237781643) (lf 3211559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819161231) (lf 112162266251316) (lf 12819161231) (lf 12819161231)) (node (lf 5167947789) (lf 855785090914435128) (lf 5167947789) (lf 5167947789)) (node (lf 7584161865) (lf 7969930276531855818784) (lf 7584161865) (lf 7584161865))) (node (node (lf 12147957909) (lf 3244383) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 8486529206778466173004) (lf 1499191) (lf 1499191)) (node (lf 132506252353681) (lf 6493974566855176880140) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927759) (lf 7674692312553558081592) (lf 7449927759) (lf 7449927759))) (node (node (lf 103364428988556) (lf 131952938975276) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224218816401005428890) (lf 138001326563388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008925627905540248) (lf 1153035863346249742) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8389566517)) (node (node (lf 11879653543) (lf 2080894) (lf 11879653543) (lf 11879653543)) (node (lf 112163609419970) (lf 1044959918186889238) (lf 112163609419970) (lf 112163609419970)) (node (lf 141302345490649) (lf 1153022669743390742) (lf 141302345490649) (lf 141302345490649)) (lf 9445881521099197104318))) (node (node (node (lf 148439304372239) (lf 3408183) (lf 148439304372239) (lf 148439304372239)) (node (lf 11879686313) (lf 138550545711156) (lf 11879686313) (lf 11879686313)) (node (lf 44535523106831) (lf 1022431477239513148) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007725) (lf 1153024869706203172) (lf 1007725) (lf 1007725))) (node (node (lf 1253401) (lf 3342697) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 9298167932724164952142) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569875) (lf 7010591487311040937996) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510795824) (lf 8191291218610912624696) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 8338730055520019054755) (lf 102266795671606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685107373) (lf 1022431474018287628) (lf 12685107373) (lf 12685107373)) (node (lf 8389402715) (lf 6789194534027151147028) (lf 8389402715) (lf 8389402715)) (lf 7986667575)) (node (node (lf 11611234443) (lf 138553498501216) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 1022418281220735008) (lf 127008023109831) (lf 127008023109831)) (node (lf 827491) (lf 7674638252865355120666) (lf 827491) (lf 827491)) (lf 3416479)))) (node (node (node (node (lf 335889) (lf 3326223) (lf 335889) (lf 335889)) (node (lf 103915728511141) (lf 8855355984270085161004) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012103) (lf 1022435873675477028) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229124) (lf 8560081971703559094304) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879456909) (lf 3162439) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 7600977394952135344186) (lf 12282388627) (lf 12282388627)) (node (lf 8191291231262545068174) (lf 140752723673156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023323630321834) (lf 7010591507102250238000) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14564139161) (lf 3449251) (lf 14564139161) (lf 14564139161)) (node (lf 466997) (lf 138553498501216) (lf 466997) (lf 466997)) (node (lf 135804250415255) (lf 6789068429939049660430) (lf 135804250415255) (lf 135804250415255)) (node (lf 974965) (lf 8191291221909447508030) (lf 974965) (lf 974965))) (node (node (lf 1026919682631073957) (lf 138550948364346) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4228358177) (lf 140752723230734) (lf 4228358177) (lf 4228358177)) (node (lf 123710025195735) (lf 8560226080294565445652) (lf 123710025195735) (lf 123710025195735)) (lf 2072701))) (node (node (node (lf 1812062219) (lf 3277083) (lf 1812062219) (lf 1812062219)) (node (lf 11879669927) (lf 7527091336166825705524) (lf 11879669927) (lf 11879669927)) (node (lf 13893198019) (lf 1022418282294476848) (lf 13893198019) (lf 13893198019)) (node (lf 8781695141208057757862) (lf 7969849211738563002400) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013723795) (lf 3211609) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 8043708269816829296716) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085573325) (lf 6493893502061884063756) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484325) (lf 1153029268558086192) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684894363) (lf 3539327) (lf 12684894363) (lf 12684894363)) (node (lf 94905178124558541550665754) (lf 8855473100950141190230) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288983) (lf 6936768483318561112078) (lf 6510288983) (lf 6510288983)) (node (lf 2056419) (lf 8191327260602071187536) (lf 2056419) (lf 2056419))) (node (node (lf 1384489) (lf 125358150811726) (lf 1384489) (lf 1384489)) (node (lf 14161584323) (lf 140752723279892) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 6936714444521079078934) (lf 1843297) (lf 1843297)) (lf 115457101795695841518534718))) (node (node (node (lf 9887797121270329483274) (lf 3375405) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1071953479747289230) (lf 9371864822732938641460) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306155323589) (lf 1022435875017654328) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 8191327234213792120864) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1252047977019793426) (lf 3514795) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 34638307581975) (lf 119860592590926) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906966672) (lf 7969714092754625363980) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194319) (lf 1153024871048380472) (lf 16175194319) (lf 16175194319))) (node (node (lf 6509830161) (lf 102266661453876) (lf 6509830161) (lf 6509830161)) (node (lf 4094124077) (lf 1022399588180606988) (lf 4094124077) (lf 4094124077)) (node (lf 6376087579) (lf 6789077440436839301140) (lf 6376087579) (lf 6376087579)) (lf 16443547829)) (node (node (lf 12416524453) (lf 126458199326806) (lf 12416524453) (lf 12416524453)) (node (lf 125358017413317) (lf 1022413882771505178) (lf 125358017413317) (lf 125358017413317)) (node (lf 141302345490593) (lf 8191246163922941165590) (lf 141302345490593) (lf 141302345490593)) (lf 141304358904033))) (node (node (node (lf 1187857) (lf 3440955) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 9298167918430513791028) (lf 16174686353) (lf 16174686353)) (node (lf 100949364644899552838074382) (lf 1022439173821022268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909355) (lf 8560081975002093977638) (lf 909355) (lf 909355))) (node (node (lf 5972893719) (lf 3285391) (lf 5972893719) (lf 5972893719)) (node (lf 135802505322663) (lf 9298194954321929224270) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587159) (lf 8560117989505461846028) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303419363505) (lf 8560262128882793775160) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 55528894341157) (lf 117659958689846) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971885) (lf 140752723214348) (lf 139100905971885) (lf 139100905971885)) (node (lf 191323345518682) (lf 7969786154746709934100) (lf 191323345518682) (lf 191323345518682)) (lf 16577781975)) (node (node (lf 12550758563) (lf 138553766936676) (lf 12550758563) (lf 12550758563)) (node (lf 1035945575865450695) (lf 1022424878290599968) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1876195) (lf 1153024869035114522) (lf 1876195) (lf 1876195)) (lf 3211529))))) (node (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 138554572243056) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 1044959918857977888) (lf 5973286983) (lf 5973286983)) (node (lf 57731139018789) (lf 7674584212968361459744) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 3408193) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 102266795671606) (lf 3691421747) (lf 3691421747)) (node (lf 131405666967751) (lf 1022424880303865918) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941731) (lf 7010609516003201613862) (lf 1941731) (lf 1941731))) (node (node (lf 5972959257) (lf 3482023) (lf 5972959257) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 131955757547606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 1153029266142167052) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057660081) (lf 7674701321951836094524) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 125905424130211) (lf 138550679928886) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341815) (lf 1022407284896333838) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701915) (lf 7674674278363839266836) (lf 69825498701915) (lf 69825498701915)) (lf 1693418338862825528))) (node (node (node (lf 1188989886728962064) (lf 3293461) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 130304007577741) (lf 119858310889516) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 1022418281623388198) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 7969822190140798730272) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 8043708259921224646714) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 140752723689542) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 1153022671488221232) (lf 7584194605) (lf 7584194605))) (node (node (lf 1270064576834265098) (lf 3375485) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 101717107974297) (lf 139653278580836) (lf 101717107974297) (lf 101717107974297)) (node (lf 122609976533143) (lf 6789077437138304417806) (lf 122609976533143) (lf 122609976533143)) (node (lf 811059) (lf 1153030369411907652) (lf 811059) (lf 811059))) (node (node (lf 10847144912192706764834) (lf 119860458373196) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4094107681) (lf 1022408384810631188) (lf 4094107681) (lf 4094107681)) (node (lf 140202833862863) (lf 1153049057888632852) (lf 140202833862863) (lf 140202833862863)) (lf 9445872513900345131196))) (node (node (node (lf 11476770955) (lf 3326241) (lf 11476770955) (lf 11476770955)) (node (lf 16040468647) (lf 9297978767246163886132) (lf 16040468647) (lf 16040468647)) (node (lf 8043708269824413548682) (lf 1022431476434206768) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047274597) (lf 7969876233336327274528) (lf 7047274597) (lf 7047274597))) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 119860458373196) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085573265) (lf 7674512144379207122956) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906480301) (lf 8560226095687728234544) (lf 15906480301) (lf 15906480301))) (node (node (lf 12684894357) (lf 113261241024556) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559963) (lf 8486529214475047567450) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691792317210438467608) (lf 7010591488410552565774) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1728691) (lf 1153043564893814872) (lf 1728691) (lf 1728691))) (node (node (lf 3288670245) (lf 1753174) (lf 3288670245) (lf 3288670245)) (node (lf 1613893) (lf 1022418280549646358) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 1153018271696814102) (lf 53332690018337) (lf 53332690018337)) (lf 141304358887615))) (node (node (node (lf 11611021453) (lf 3309873) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672361) (lf 9298086853637220974644) (lf 62125695672361) (lf 62125695672361)) (node (lf 936861435992506508) (lf 855787289937690684) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1080992019110461608) (lf 6789194542823244169252) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 118209782161559) (lf 3539301) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 138552290541646) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151123) (lf 8191102043237306908684) (lf 5839151123) (lf 5839151123)) (node (lf 17114718415) (lf 1153025970560024632) (lf 17114718415) (lf 17114718415))) (node (node (lf 1335331) (lf 119858847760436) (lf 1335331) (lf 1335331)) (node (lf 4094074925) (lf 1022413881831981068) (lf 4094074925) (lf 4094074925)) (node (lf 122610245001371) (lf 7674566191972782178324) (lf 122610245001371) (lf 122610245001371)) (lf 974935)) (node (node (lf 1400875) (lf 125358956118106) (lf 1400875) (lf 1400875)) (node (lf 12027736550504451858498) (lf 1022425977399590938) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1153045214564909264) (lf 1153043560464629782) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 141304291786976)))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 7600869300864496861228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 1022418281489170468) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076771388835266596) (lf 1153012774809681952) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436088337) (lf 3547567) (lf 5436088337) (lf 5436088337)) (node (lf 3691405347) (lf 119858981978166) (lf 3691405347) (lf 3691405347)) (node (lf 122609439695047) (lf 1044959920871243838) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958115) (lf 8191246172719034187814) (lf 1958115) (lf 1958115))) (node (node (lf 12416393367) (lf 3424627) (lf 12416393367) (lf 12416393367)) (node (lf 3825655861) (lf 126458467762266) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 8560226075896518934540) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419117745) (lf 7969930291925018607676) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99517413531813) (lf 1523770) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325111) (lf 846754801915494414) (lf 12819325111) (lf 12819325111)) (node (lf 52232909938767) (lf 7674692292762348781588) (lf 52232909938767) (lf 52232909938767)) (lf 1040507))) (node (node (node (lf 1384601) (lf 3227927) (lf 1384601) (lf 1384601)) (node (lf 130304812884109) (lf 131952938975276) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 1022424878693253158) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563297027211302) (lf 7010609512704666730528) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5570224147) (lf 3178833) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593337380) (lf 123157785346106) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418185) (lf 140752723771472) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389501005) (lf 8191201142220318539824) (lf 8389501005) (lf 8389501005))) (node (node (lf 14698111115) (lf 3473789) (lf 14698111115) (lf 14698111115)) (node (lf 833265998702641304) (lf 139654083887216) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8191327264458147414166) (lf 7674566188674247294990) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007267) (lf 1153040265016705092) (lf 2007267) (lf 2007267))) (node (node (lf 12282306727) (lf 131955086458956) (lf 12282306727) (lf 12282306727)) (node (lf 1441185969646010400) (lf 1022420479438716948) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 140202699579599) (lf 6789122477532624715798) (lf 140202699579599) (lf 140202699579599)) (lf 2089087))) (node (node (node (lf 13624270987) (lf 3260709) (lf 13624270987) (lf 13624270987)) (node (lf 12819194023) (lf 8412553066105004310580) (lf 12819194023) (lf 12819194023)) (node (lf 5436448837) (lf 140754334122032) (lf 5436448837) (lf 5436448837)) (node (lf 62129454227497) (lf 7674737335355692335136) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 151736094490645) (lf 3277149) (lf 151736094490645) (lf 151736094490645)) (node (lf 9002839869819446395028) (lf 131955086458956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353741) (lf 1153002877862707212) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523751535) (lf 1153043562209460272) (lf 8523751535) (lf 8523751535))) (node (node (lf 87971266199692) (lf 123156845821996) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224227824150620029098) (lf 8855473106447699329120) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008925627905540248) (lf 1153024868229808142) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 958565)) (node (node (lf 7046832169) (lf 1884262) (lf 7046832169) (lf 7046832169)) (node (lf 1459221259950293061) (lf 1022425977131155478) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 6510223393) (lf 7969822184643240591382) (lf 6510223393) (lf 6510223393)) (lf 9445881521099734106334))) (node (node (node (lf 1171471) (lf 3473717) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 125356405981236) (lf 7583703081) (lf 7583703081)) (node (lf 1062963875027648652) (lf 891816086956720188) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1080992018976014504) (lf 8560118002699601379364) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 963870386017198226) (lf 3457383) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107859607) (lf 9371909873022863589454) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 8560081960708442816524) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 8191246182614638837816) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013838499) (lf 131953475846196) (lf 12013838499) (lf 12013838499)) (node (lf 103916399665325) (lf 1022421578413490188) (lf 103916399665325) (lf 103916399665325)) (node (lf 1126020317460381850) (lf 6789140490831622602772) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 8523800631)) (node (node (lf 1417387) (lf 139652607492186) (lf 1417387) (lf 1417387)) (node (lf 127008023060679) (lf 1022407286104293408) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445746397715736690848) (lf 7674566195271317061658) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3195139)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 102266124582956) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490512069) (lf 1022424878559035428) (lf 13490512069) (lf 13490512069)) (node (lf 134705812644005) (lf 7674638256163890004000) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11879456911) (lf 3260741) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (node (lf 131405532684431) (lf 1022435875822960708) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859755) (lf 8191327237512327004198) (lf 1859755) (lf 1859755))) (node (node (lf 14563877013) (lf 3375481) (lf 14563877013) (lf 14563877013)) (node (lf 3825655849) (lf 125359358771296) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881943) (lf 1153049057351761932) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818464107209818288) (lf 1153043563014766652) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1026915284316102818) (lf 125356808634426) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 139650796044470) (lf 1022435872199081998) (lf 139650796044470) (lf 139650796044470)) (node (lf 12913153249393756520526) (lf 8191246162823429537812) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 2089211))) (node (node (node (lf 1138699) (lf 3162395) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 9298167914032467279916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 1022439172344627238) (lf 13758980291) (lf 13758980291)) (node (lf 131407143297191) (lf 8560136014899087638560) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013707411) (lf 3342673) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 8265123232001670463546) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901283135817486237712) (lf 140753059471464) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980517101) (lf 8560145030894435418160) (lf 16980517101) (lf 16980517101))) (node (node (lf 981886983751221386) (lf 3408255) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638710399003) (lf 9298167937122211463254) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 1153009475066789902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023651) (lf 1153040265150922822) (lf 2023651) (lf 2023651))) (node (node (lf 127005875298467) (lf 117661569302606) (lf 127005875298467) (lf 127005875298467)) (node (lf 4765294659) (lf 1022435872601735188) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479630) (lf 8560009908611962896406) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 14093884496544902529086))) (node (node (node (lf 1155085) (lf 3227943) (lf 1155085) (lf 1155085)) (node (lf 16040583311) (lf 8412634130898297126964) (lf 16040583311) (lf 16040583311)) (node (lf 114912724082885) (lf 1022421581366280248) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807456308923179341512744) (lf 8191291205416773091360) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 98966248267922) (lf 3277151) (lf 98966248267922) (lf 98966248267922)) (node (lf 34638441930791) (lf 8855464088253328293964) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609906966728) (lf 6789122472035066576908) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523735119) (lf 7969840217733447778360) (lf 8523735119) (lf 8523735119))) (node (node (lf 103364831641740) (lf 138550008840236) (lf 103364831641740) (lf 103364831641740)) (node (lf 9224227823600260169882) (lf 127558583541864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123159866572952) (lf 1153043559927758862) (lf 123159866572952) (lf 123159866572952)) (lf 7852564533)) (node (node (lf 12416524455) (lf 119861129461846) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878649893058) (lf 1022405086678351898) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123710025179297) (lf 7010609507207108591638) (lf 123710025179297) (lf 123710025179297)) (lf 9408965512754617893054))) (node (node (node (lf 13892722831) (lf 3424567) (lf 13892722831) (lf 13892722831)) (node (lf 11879686289) (lf 139650057355316) (lf 11879686289) (lf 11879686289)) (node (lf 52232238784527) (lf 972880880249536572) (lf 52232238784527) (lf 52232238784527)) (node (lf 892971) (lf 8191291207615796346916) (lf 892971) (lf 892971))) (node (node (lf 1677910037) (lf 3359083) (lf 1677910037) (lf 1677910037)) (node (lf 105015642841239) (lf 9371954909019137376334) (lf 105015642841239) (lf 105015642841239)) (node (lf 981902380672499858) (lf 7231952416195958210572) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312604388730732592) (lf 8560226100085774745656) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 1022435872064864268) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389353549) (lf 7010555462912068419604) (lf 8389353549) (lf 8389353549)) (lf 17114783975)) (node (node (lf 1400995) (lf 139653010145376) (lf 1400995) (lf 1400995)) (node (lf 963883583378350274) (lf 846764697520144416) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 843875) (lf 7969786158045244817434) (lf 843875) (lf 843875)) (lf 3547567)))) (node (node (node (node (lf 598033) (lf 3178773) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 113261241024556) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 1022439172210409508) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229092) (lf 1153018272367902752) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14026940557) (lf 3211591) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 112162668904506) (lf 12550824099) (lf 12550824099)) (node (lf 8781587041621250719886) (lf 1022431477910601798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941613) (lf 7674674293757002055728) (lf 1941613) (lf 1941613))) (node (node (lf 7969822190145161576596) (lf 3473785) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639465) (lf 139653010145376) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 7674512145478718750734) (lf 122609976631495) (lf 122609976631495)) (node (lf 958515) (lf 8191327250706466537534) (lf 958515) (lf 958515))) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (node (lf 4228325425) (lf 1022399588717477908) (lf 4228325425) (lf 4228325425)) (node (lf 123710025195727) (lf 1153035863748902932) (lf 123710025195727) (lf 123710025195727)) (lf 14020088513050675347516))) (node (node (node (lf 2885902347) (lf 3178785) (lf 2885902347) (lf 2885902347)) (node (lf 12819243179) (lf 100067638165556) (lf 12819243179) (lf 12819243179)) (node (lf 14698537163) (lf 846773493613166640) (lf 14698537163) (lf 14698537163)) (node (lf 9076843046387410583718) (lf 8191210140623480274976) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 3227993) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 8412643151291691417676) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178595533) (lf 7674485122781442850828) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906676941) (lf 7674737344151785357360) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094669) (lf 98967589650476) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550600218) (lf 9372081014206750490710) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401673) (lf 7674638246268285353998) (lf 5973401673) (lf 5973401673)) (node (lf 2056403) (lf 1153040265822011472) (lf 2056403) (lf 2056403))) (node (node (lf 2751782949) (lf 126457662455886) (lf 2751782949) (lf 2751782949)) (node (lf 13624729795) (lf 1022405086409916438) (lf 13624729795) (lf 13624729795)) (node (lf 6510338137) (lf 6936723451720333836310) (lf 6510338137) (lf 6510338137)) (lf 141304358953199))) (node (node (node (lf 1207006484530044938) (lf 3440941) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1071961176731369614) (lf 113261777895476) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912724033677) (lf 1044959920468590648) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404841) (lf 1153040262600785952) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10256777044238889312274) (lf 3375461) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 93696104730989123407855654) (lf 123159127523406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855446076609906933904) (lf 8191075021639542636556) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1974511) (lf 7231979461982978293816) (lf 1974511) (lf 1974511))) (node (node (lf 1297089471455625232) (lf 112162266251316) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8389107771) (lf 1022401787203895308) (lf 8389107771) (lf 8389107771)) (node (lf 6107586587) (lf 1153003977911222292) (lf 6107586587) (lf 6107586587)) (lf 138554908639412)) (node (node (lf 15637749925) (lf 131955757547606) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 1022418280818081818) (lf 1630279) (lf 1630279)) (node (lf 141302345441489) (lf 8191291199919214952470) (lf 141302345441489) (lf 141302345441489)) (lf 141304224686305))) (node (node (node (lf 1140973581) (lf 3473723) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833321) (lf 8486529193584326639668) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858300615) (lf 1044938474623098940) (lf 114912858300615) (lf 114912858300615)) (node (lf 811083) (lf 1153018272770555942) (lf 811083) (lf 811083))) (node (node (lf 2214797333) (lf 3375473) (lf 2214797333) (lf 2214797333)) (node (lf 135801968320663) (lf 119861129461846) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775721031) (lf 1153022669072302092) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507191877809) (lf 1153040264211398712) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10773132750418941878306) (lf 119858981978166) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 16980091061) (lf 1022398488803180558) (lf 16980091061) (lf 16980091061)) (node (lf 191323345518668) (lf 8191147083631627206676) (lf 191323345518668) (lf 191323345518668)) (lf 16577781943)) (node (node (lf 12550758539) (lf 139653278580836) (lf 12550758539) (lf 12550758539)) (node (lf 1035945575865442498) (lf 1022425977802244128) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892579) (lf 7969930273233320935450) (lf 1892579) (lf 1892579)) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p36480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ba59ac8bd104324944104b31a15a1ff257bc5750aee2b22577c0a901b92bae57585830b0a161c5774aeb95d62bdc2c78b3895d716442c98aea95e32bc42ca8b3095e72cd42c48af295d3162c2c68ae896272c4c58e857315a1202608880ea824f049c40450bd87f6129285dc4d5006921de48e8876a1731d5c85bc91d121f243c394486b925621aa45fc915117d42d641f88139246204a859c8bf2163245442150af916242b64928808a157046c854c0a10069429e0518034a14b0da41af8a4ea14720b406e50a18aea2c32576c5910b262bb2400c801019623f44124fdf804e3f7c460509da13a1ffa84fc8bf213b2454459509b850200d2426c9151099426604c80349eb73d6c1d65097823a00d284ac1e906ca0cfa849c27921231b7c12f508f89da0f041fb508d86160c0c845c0bb2113043c07650878f321b9c21f87d70e7215a283cc7990ada15ac3489078a10b07d40f88018a107028c0b2803109bd0d4e1ba8352a1030a8414f9012a03b1e5c374901ca09f1e5c3bb86e10fa140063c9838d205d23de050816491bb413c3e848b9923a22e2341c6830de2400447b48ad91ba22b283fc0a500692206447888091df241c4774fed8f260e347f64933926621e43dbc78f0f6e1c8c19d507d9ef2249a83dc6f304ca096a83cc7390fad41de3c983871fd941d605284e120e700cc141462f8bee18ba838c76b0da61ed2837c1b904b941b604b807aa0d71a543a1856ea0d30f8431550678cce41960f08332a0c710d42325061884600d282fc79b1eaa0d547ab829f20bb0a8480a505b8d6e1f9a82cc83f106f248c41b50579fbe009a7aac79b0d3607f40ff8f54a0ab1e6c1c987d4a0a718d433550518d721c42827c73b069d413636787b491f723ec341504b8db61f3a816c6bb087e40b2824c6df04b5411e3d487310ad141163bc87cea0871e343b687b892531e6c494856aa0831e6c098856d0ad61a6c494c74706ad1fd63fa89288ff31fe4493879ea07f07e434e503da0261a7281dc79b03f20e4c37487d70e760d5a81cc79b03f20e4c374834f0e761f5a81bc1f906ea40d6363806b046d231e49a88c68f771e3c3dd503387ea3d42818c6d70f7540be3b787b88aa302ec079454d8a9a00c42a845358f020c2a297c5350e7214ba816c6dd0d3940ae220843d003140a67f89024a04f0fd43be864104aa1292812c78f0ed61b4c3db50238bfe1b8c1fa877d0c81408621a8ffea03f1f643e8501d87261f4280dc3950fa140663fc88f70d05405e49588c8a02b111480a413380a604cc80ac4430031404e21d84370031404602983c301860062807c3770d8a08ca806c26b0de5402e3008603003140263b685950f69401e36187aaa00b24a449589008fdb1fb44098072a0073d6447f5001926a23fa7ffc6c71f6d3ff63678ffb8f1e1eda7fcc26b0de93fde2fe87590d7a187a7fac1f904bd3fce2fe86c11f6d3fc67f3893291db2474476462f87c218ba7f7c06b04713fb6146833a8f6b1e3c3da4feb823a0cca7f4c8c71fcf24d44934fe58dca06ea7f1c0b301ad3f863728f889fbf23f44004fdd853a1d2405f83049fb70ee41fc4fd983a605ac0cc42d385d60ca2164c2c90e660b4a7ebc821024f2494420412589da15aa05cc1270002049205bc0b9016e1d227eac293069d3f4e075878101d93f4614883049ea31dfc7a84fcf8832121c26d450d8a1a14543a44fcd9f9a38440e88e1c9f9b07340e78e2a9f97045401a4fa58c6a10747d246378bfe18dc34e4fc982d6065c0ca875d05993f1e0b581969f8b0efc21a83f69f873edc34e8799026d3f060ea81d304653eee7dd8e4b08163962721ce431ca2100c7254e438812103c7214fbf891e3ef61df83f69f77104c2078e449e9f3d3c7dc83fd07f612141dc84649f73105c20c84649e9f123c7a74fb78f3607cc34e4fb5823a10a47d64fb38dc63ec621a869c9f4307bc7d04faf845a11840364fad83ae00d27d5c6e9072d3ea62b3869c9f4f07bc36384390d393e960dd801707f53e8e20c848509bd3e86372825c9f3f107401a4f9d9cca1bbc72d4f9b84460a0a7cccd6d0f9235a27cbce1b0f92387a7cac5ff0f2e1ddc3a44f93827204f41684f91828a05241684f8f884e1c24336484b924a212a7c4c1d31f113e36001817f0d5a060a7c5c11902c93e260b581ba913b248c44e4f87899600d27c2c7950d7a1d643d34f83884e00d27c0c9270ff221e4485833b0d021ca27bfc6730cee1ca419d890f123a21f27b7c7990b3e3dba7bec0290a9d3dee37584a49ef324d443c44dd8f1e0a343b783431ed21eda26bc4d7005a13727a9cf530ae13dde14982d08c3b17f430e4f75905e245440b4f738f021d22446c799087215ba3fbc7f711193dc63cc84ed0b523dbe21f85689edb1e6427685a9087e15c27b5c7550d620db43cf4f658f1e3daa43dc78f1eca1fe44938f6310f61fd449b8f6b8f721eec38e86710f3d3d8e19e871f1ec53da649b8f67925621ea7b2c78f10f224cc19e87230f713d8e19f86770f3d23e6211866c86a707cc1a9432d8d0624dc49588f886570cb4017832a9ec31d34357879e9ebf14f43b38f5d8ea20c743c44f5b910a3d6649a89329eaf15bc3a383549eab15bc7a9c4f309ea00627a8c5ff0dca06e43204f4f877e0ffa7a6c77b0fad199e014802f0505199633280330ccd) (ReplayFast.packedGroup 6 0x1d7430e4b3d8efa19023b9c7730eea2cf28d5c10b01d546a60c9861ea34f1df431d51a59006249a8d1c033234300bc2ab519f8d3608da8cec11101e1466e4388728a333190c30f48dd8dd207e446e51978236155c8cac02d02c9464e08c8330a32300a4270518f85260b32894c37522514636115869ca3170434075518990421fea8c3c193230b1b0431251838d7e0f628c0c3730f5945fe098905ea2fb10e48ad517b826222328bcc6c522ef0e043d6517586ba07a419f51738dd61a728b8c8e310f945be0f9834ea2db0a4c3a4516b83f20d528b4c31d0561459e0f98fd4a2cb06241195163887215a28b0c3f50935457e1de83d4a2bb1ddc37087cea2b71b1c035846aa2b31ac41b5879ea2af223c45951558ce21ed28a9d0c70c153bc677885031ba93fc67f8879ea2a31b9431c514f82de06528a6c3b907ed452e3cf907d0679452637087770836451e2148638a28b1b843bb86410c72076433751439ca611d469b514181763f4a89fc3c91136009a89ec6bd0eb21e9289dc9230f0a23a64748916a2731afc1e9861ca26f1fd448c5135817644ce08780eaa26304742aa512f823a155a896c1e50cd144ae3a786470f0d44a60f98354a24f0dc41aa51258ffa448e42c81a2a243097c13081f70375447e0fc834ea23b399472f87831c59446e0c982caa23315347a351178fde205288ac04b20d9444e025807aa2231a2c3d2510f897a10d424d510d8dd24112885c6e90fa943b621f8568a18b1b9c82250a98a26155284ac6c30f4941a637385a70f9d411e34887cea05f076c0ce502783c619a280fc0bb01d5406e297852d09e203aa7f7c59d09da15a27f3c53d0f0922a637387ce8a1322a445c8508893b1a4424e4f9b87720fea7bfc7eb0fe13d8e37190269eaf1e348624f5383ba0cba49ac5fd21d924ae3cc8f528ceb19d47bf49258f1a3d8a491c77120d124763cc904691bb1e5c46e491b8f363d5a26ec38d09b924563cb8fe692271e5c80d491183c242a2485c79321290b4e08782d2920f1b1c7f749058f2e407a47ec78f205d23ce04e8f9a867f1e4c19f460b8bea182a315c5f70c551ee63c787b88c5b17dc31648e192562382401c935100523a649a88e890e724d4439400b91fa002a44bc8fd112d213e47e884e901b23f440648b591fa23ca432c8fd10c9206647e8818914723f445a48a191fa228a44ac9151129215e48a8856905f24544174823922a208a447c915114121c6447887090c7223c43148fb920e23ea47ac9071209238e48e891a90db247443648db923a238a441c88311b5234644188d09137220c44d48d9910623d2462c883118922de44188b6914f220c453486791b2219a42cc8d910b1214646c88508fdf24943f748cb924a232a449c925112520e649288388fd7248c3f548d39246234a429c92310a51ca64898728900b2444394480392161ca2013c805004d1ff640180268ff71ff401347f18ff6009a005c7f100151fce3f9800a8fdf1fbc005460f82ee183a464c937125623242b050318f1e40c219dc79306750d0e3c98342867b1e4c19e43418f260d027b0c78d1ec11ef63c787bc8ac31e442b0460d8bea1832307c5f50c1d43a630090e8a19b1e5c86650cb8bfe432a1a9c79b06a5424e0f79092a0971e5c82550878b5a421a82ac6e920a941163cb9044a01f07cc80750078f2a401a804c6d7201104963cc81249fab1e6c7ea4fc783a63f1a7d2c1d91f493ebe04f8fae9f1f07947c747d38f2e1f4a3e8c7970fa11f563cb87d48f9f1e5c3e747d78f2e1f5a7a6c7971e9915b63cc856c8ad71e642b543578f360d5a2b8c7990ae115a63cc85688adf1e642b747a98f2a1ea20bac60302e90f1630083c48c8317fc320461f8bfa187a311c5fd0c4518fe2ff863e8c7b17fc31e463b8bfe18ea31cc5ff0c710d3e3cd834e86a31e6c1a843558f360d527b5c78d1ed518862fe86208c4b17f431247ad8f2a1eb23d5c7950f551e9e3ca87a68f4b1e543d24ab98f1a2ae2835c79920d53396104820519c91fae3f5800aa213175c2a751078756399284ec405213944161fd860107821d2202ac749018a01520ffc69703fe07f43a4910389de13c400c40558d2e1a5402a900aa20338e476e83ab1d6543fe00a800d088d43f61e18447001a13da87dc15702a243e6022806ca1ef0264241804ea1eb11fc879c3bf07f1013e027807aa1e308fc11e830295731e443c98ab8a1df1ab40be820ca1db180c34b8199046942f60088441217943ae0f98375027608da874c41b08420f12873c11d0651439621a84a08ff31e343fc49338f1a24ca871c7530d521e7e3c6879e90df21bc430c90710c1438673a8d9505563b7286fc2130d39437636e84c50e2d436e36c87129fcf0e4486649338f3e3f9c49948ab920e22aa43cc5910f691fe63fc8878a0531e34814879ea1b3143c3a450d785120aba472c2af11ca241c43750d583d20d7483b485f91c6247442f50d38d261c5a487c91d09c6243a868c1bf18712cc65988026a19f009c5988060a19b1b6c3e850cb8db218ea864cf791109431e48388e48fff24543ff8026908f22dc0af8883108d427625c909d004d43163a986a90bea0b3c166817706b218343cf90c391c6247449650c1821e00d285fc8bb1057248c41550a9823242a2486c92b121a1ca2400c801004d42c60af8b39a162)) (q (ReplayFast.packedGroup 6 0x4dae21f84a08a57148c2958748a6d3350c1d58d4ca6cf21049b2c82101914d8e0eb81ba9fc7042c7f1536182d606521a7c29f03fa0d3a9afc62503be18729aec6bf07a21892383c6c70471182e3a7860a8dff1c1c37f869ca6b710e42b6535987223d329abc76f1ff54ba69748916a6ab07740ce5353903220f29a8c6b706e6473298bcff10f691c6e0be93168e331c6c3428718a69f1ae42678710924717dc491534d821a03b29a5c7470aca3d541ab5349a2b2401480653478b561f5a9a2ce171c760e7c712513b8da217dc324913aa687043c0785341a26e1e2299fc92f11ea1bc299ec4ed0a594cee1fa877d0a5921e63b68878a6731fd43cf505f8aca417a99bc64d0f093ece2ff8fb2a3af1e6c8eb5335910224f47fd53338b3a0492998c7d90f4d4bde356831d02fa4bda997d2f50c194cb632286cd20194cae2ce9162a6531e14474862aa64f3fec33e833aa64b1e1c991c8e312054c86135820ca1af0c7486b531f85320d3a806c6a720194c7636d9044a63723ec402520ba4163fea98cc31d0512243448c8786a62f48cc143919aa62b457c1ea83b90a594c4e2d087cea623077c0ce530f88460f72986c28710054c2e3ef9094a6131b3c1c4923ca60f0c541c390d5219343241d653058f2e1dec981c2910e914c0636786a509621bc297fc1e906754bf632182650de54bee0f28330a5bf1b3c3b1864d25be3fea831c4bd20c54bae39d82ca92034bac49d48e191c22402912d22512714be632692f78c1a4bd43c3460b8c9a182a97ac8e11231454e8a9891ea3ab431c8ea52f382364bc60518164a5df0a5c06982cca5db08ec11b818903ea0062975c8f50de54ba67ac87b4a5cf1d541b1879ea5cb400c3da460f878e183a971c13125c313b444651a98d8246a296fd0030de14b765148a270aea28c296dc4d709c202642525275a4ea0f520bfc2ab02fd02f605f80bd0e914a5621a86eb25292076453881ca5b31b9412d52d7a58a1fc2934c11124d14b5605480cc88df11bc3458466908f023c42384b4a5a70a7c0fe8354a5a3100c1db80cb25220f22967c62903494b36360861ea597023c964c84302bd4b1e31481a507d2229c42d4fb187b20f5435f8fb0a58b20ac06d4b3d8a9a155c0178b3d0cd94b0e04587f0a583184422e83d6a57f1a3434d846aa57b0b0c06b52bb8eba189295cc8a710694ade1db83c88947031c15582cf14dd127624e84a2a56b1b843eb48678ffa219c13952b38ba23d1a958c5cd1e8d49de93b8848a55f0f2444d8810a54f4a9c33652ad814a1382955c09f09bd4aa601992a7805e153a952c0db2547001c0d152a18dd209243ea529fa522032a94ec5bd0a99465608d9195251d4a6e20e83fca1cb1b9c87252998d0a1a4423552978a7a289294ac6c7238d49162ae9244a52703ec8675291913620a2947c11b0aa94a3644283ae9e971bbc7a5528b80720174944c807102601c2943c0330056137a3f6c03d0fd94a1620487fea5071a8c3aa83690f3d4a063bf86e5037218ea93fc68b0d3608ca93ec6c524f71d6c3d6430988b2118434e430186121cec18052798dd6128293bc853034948b6049922ca4eb153c25e83f6818303043a452738152032a0b7c16f033149c630b8198a4df1864337526d89120ff2935c0c900020162934c51b01d9499e17982e70e91203e428880ea4cb47c406552638c320f62930c0ab0195497e40c88d6a4bb121429383f6a4b720b441080caa4b3000402d52578152032c40f882b15dd49560c19253834e49464298848904f2144413524f85b605a40d352478072491a926d0ad102947f606491fd01b9492e1dc83d4a4930fd425f866ca48f01cc9238814907702b409180dd105e20ea923d0ad00b5491601d80592487048c41b8806a483010c049807a8f6f3d647bc87b6a47f1d1439b8306a47b1e4c39088fb10fe24ec3db47218e421c9c91dcffb24733da419d523783b606628fdd02b23f548d60ee8196a4670a1c18782aea46302847c5522f81f248640568817105e0372528c61907b92856528835d142928661b3835b143148b6021806ca45710d48ad5229963215d4587522789da14c2912c8e30f0d488e3388ffaa187430c30552218e460cea90fc0ad01b5487604180811c2d486e08a82bf0665486601e8072a42f023c0428d2aa42b10446565213822a0b42908c2eb01e1483e06280189f37105c7cd520d8ed64094895920b91c624e2904c16902fd481e10f819694170dac1af8369141548163cd82991ee5480e3998354a3db0a648f65201821a03c28ffc0c923fb208441651fb8dc61a728fcc68d06a947de14c8304a3eb07e48dc51f3872607e480e873b06ad47c64068824a3df0a241ad833ca3db0e3c8f5c1f906ad47a63b187b891bb0e4c46e51e783fe0d3a8f2c1b90615478e05d80eca3c30c3c14382e0a3bf07cc1ba834ea3bb1dec1c887d0a3b71a4c1ab492586be24928ecc6c50f4d475e14c8748a3ab05dc30651d38dc61df41fa8638a3a310a433751cf82fa1d5c30651cd8eb61e9a489c77b0dd2244a8e5c1ef046d47260f7825ea38f07bc34e51c5810e01828e1c17d055d470637483930fad46fe0c982d0a37b0dc48ddc29322d546e61b88fd4a36f0c543c4434986921d228dad02b0d39446e3ae911aa36707fc1aa51b18bfe1df43a451618dc645828d7c6bf235b) (q (ReplayFast.packedGroup 6 0x11cc1624fc5821e0bac0754f9b893a3e6ca4e8fc50dc61282a7fd0ad292153f622f806ca9f71ffc40b8070a58f01ec23892c6a8af0fdca2b83fa8183030c06054f988a653de01c807f00b5448e8918832a9eb086434e54f3876e5232a78c473291953be2e0855d0b2d53b60b481a2a9d7102c82b54df905a42b4a6f522f807a020407c922f10761614a4454e988e24862a73c117084a00d2a72c41b0069538e1f284712481538601e9448a9bf15cc02d54dda77e016aa6dc84102bd53662ee8164a9af106424483f6a9ab125492054d3914e009aa68c41f08be0f52a67c44900b5533682b94cb908a057aa5fc099297d53262419240a98f18a40d454c58a2e153294ed29d02bd442620d811b0a264422598c03b01162cc4a4b54c3889e50c2a60c5d50a9952fe244807a847710a4a5a423184621a3411d54bd89f2154aa5dd2b907cd52e63bf866aa96f3dd406d54b582361232a59c6190cd54dc69b88546a963137c7554fe583763f9431c54af8c6a06ea9b3d36702bd52b621183d8a95710842a954a9823a529e2148552a94b06f419954a3883e429aa50c03900e1527e00a83b501da13e41f1549d8772105c1ea549b88be1362a4cc4210a9d497e04284770b821574039925f0b35525e045845100b55256045949388a6016aa48c03b00b50bb607f82eca91f1de42d7943a858b22cc458888f215a0b14a46c40507c5522e2ae89e4a91303e485880dca90f079401a53eb823602540b2525b81ee496c9f5548588ee491aa41c039290301fc039547f817a03b2a3ec11d066151ee20d83f685db02a4a0542e585da0b943a4547983be3e7aa3bd0ad112651b2a3ac6e70fa951ce283940ea8e30794199546f884a17842aa546d88aa51ae1e482c5800a016a15ac2c5056a1d22a34c40508e612d2935d0ad24d5519e22a805aa8cb00a4a31c02d0aad51861dd83d6a8bf1094242851307ed51761db913ea8b707bc333545983ca19aa163c0d7056e0b1c3a454578dc618ea528c45f14a1515607f9260808f011c024869ca8a7145ca205451884a0444a27c5170a9d513630c83d6a89711dc03952638846498a9b0c1d326c1512623a8072a88f00ac019806d00220f52a22c10308222002a21c3b70c520f92a20c11123c5123604d80348907120c246869ca87f20ec091801b107a203402d543d8792224c44f543b8dce1f5aa1cc435286f1bac24d54358e9a1e7a3dbc38903d21eda862c5af218950ce3b7838b061e3d6c7fd527d86fa49f2589c3bd07b52bde57b8b13161615e45634af795ee2c4a24bc491092e1a72126c241049a1a72a18c0ab25a150be28180dc901f027c22c804900d9017e02f880f241150b605582ab01910176103805ca4df108c937542b8b9a42ce0af90b30a8d50a630b8fd8a84f044428b80eca84b005c00983d90062035aa11c0170331508607c80ad2162036aa0fc0ab166b040c0658b350a8d507629080bf01d9506e249804ea83302ec4045417892a0fda7bec02d1ef950560df81690305504e0f281dd0c3d504624a9112a81f03dc92b540d89be136435c846ca817057c7eb80caa813105c24a914c9f0702947c15407881a415aa02c03d00e134063ad8759033133d667a83a70742340267accf3073a33d2634d401074231a2a01c50317a93106a018c410756314aa01c3a7075230f2a00c3a7073a315a9ffc04b20154fe634b93f892eb25d44cf8387131125d61c4838b12e94f664ae838912e5303e9ec8c0f18a60ab45d553fd81022e529fdcf590f714fe611c93df046d4fde3778c00a7eb2e8c0818c02a2ef1b143979176a7e7192459053f188a2022c03053ef8552040406453ed81ee4fae05480daa7af09245c84a81884a155a53fc5fd0bfe29fc3248a80a7ab4f5464d840b195943469eb90d118414fa61569208a7cf1c2c3324bb7820e03fc5db53e585de06ea9f1c08727c300ec02c53df8bfa180c91b53dd822e155a9edc09101062e529ecd3d9175e0a9c5d253d985520aac60952138656484c19853d78396071460553d58826103c64a53d3810e023c5ba526b904249aa9e8c6ef10cd4e8e20d93a2a79f20c406e53cd8e1a44b243fc8fb10fe0d029e5c02b00520cca9e4c03100660cca96fc6a125bd4f1e23984ff15b54f16566864715954f0e07e8501217f037485f8546a78301649dfc12702bd4e4620287fa969f17f43019390969b2d345a5864d169d2d36323864916994ef67bc8868a7772f7c5ec82ab17414ee624483f8a76f181c5fe53b581f203729d9c89710614ec639b87430bfe18042998531090a0fe29d7ccb719661e0c63153ad885219aa9cfd3ab273e300a9d5c5cf0b9a32a29d4c5fd0c06077c0cc53a7891649029d2c5fd0c020f629d1c5ff0c02144c1fd53a184fe0794389539f8b9630029cecc2117760aac62f539b883e027c22f84e0867b24dc7b3833ca733317c1d58c4aa72f047401a81e103ba08d29cac09f09b14e4e42987f0a72307740cc4af18f5e2bac578538f97ea2fbc1558ba2989b302463183ab18994e3613c8712a71702d49c4c04520154e1e3ec904aa70b109c3869383814a137a9c0c38126ff1d643d6537d825e04ac00c537b8d9e1d8c7fd51a98eba46a2829c41d20a54de67ef8546a6ef3f649b093758d821872829c1d920a54dce1dc83d8a6e3225c460536f8222146c9b6c41b0aa5) (ReplayFast.packedGroup 6 0x451e2a9936d228d556612d955904b1579e08880eca5b306e496c51e58efe4792adad5b50ad13bb677d8dcf0a0e3bb2af2ced7073a389aaf1c0a50505578632d81db0c3d0f0e1e184f6925324a434d856cabbf0de49bf55dd84b641b413155db901214daaecc7650d9a192431688e90f0d083e353820eabaf114c16255d5a01a4c8cabb55d3802213da523c31d148d23e630f88f90c4957469918784a6bf18949af8194a6af0e2c9ab46f7a01a406447f460b8c9a1a84863886111ea182c10784510ded4756326874f0d4224049bd82651276475411955cf8d761c5a975c72b25d545960f89164ab9b0a440c495c4a5fb1b9412d92fd0c75572e0fc8fd4ab9302cc076510d8b4a4432ae3c76f1eb23de47fd867d20ed57160fb81b302e9452e9408f51083a423c7df856e867f438c4938f791eb21d4c354914b067e1c8c33e8ffaab871aa43a9860cab831934abb52238ec61d3444388850fea3d64911879eab5f56fc0f88295031205d41ca8243035a49fcad785690e62484aadfd5b926fa15ac2b684f52b7b111400c55bb836e05d2adcc4f3088615a2abbc7692aed3ffe21c8ffeab6f484c16555b58e861a72ad9c2932251183e267806b257e11bc30789069f0f13447c355b18d42193486388f50c16113c37855afab5e1d1c2b455af8ada15a439884f3059606249be55ad92021d8c1d295a4ab571b742cf84a0ab531aecad3c1f30465569632695a3a44a4deaad0c6b7120a1cac3d3487f8f2621fa480c6cf0d424dec3268900a77b0d6c0be92ff277a435aacfc6cf06ce09aca19559d8d6e1b14517559ba3ba1a4cabd507b8dca4a040dc864320f556661af879f124e3de41c4876f20ee19f47f855979fe24d76493867d26b956560f786bb0d39564e7a892812b2310741fb558f897a48aa995c4ed265548de3638707246e08daac6c6ab0d5a286a48ec7ab0d162472992d3250de5562e43189309fe33fc47fd50bb89a642ea97fc28906c24bfa9f9c64d27e5562618887690f0d2cf62148b3ca3f717fc8fd51b38f3646ca8f3c79b23cd3d8e2ff8f62865b1e3c196557d8d3255f29b8c40d26e129462128a50a857041ca1542c581160b12a2ec40328b9017e0df805e858f0454163540b81fe502a93ac41924e944ee3b8913aa5ef1d5c97b5249883a49220ffc79b03fd3fb63b78fec83eb0dec0fa553f882a54faa42c0872909549635195248f6f0d743db522f815a48baa44c0ad2911561e0e294c6a4bf00f492f55098ec65422a3bc08728ed56162e182ecab0703e40af52a788524a9a925c41f24951c8633c8720926b1a1c49a4fc983a63f22abfc28d2afd4d5e3679356aaeb1adcaba553b820254eaa8dc3812a3550b6080942ca9c30214a70405d81120172a24c0852891512e042944aa887103ca21542f81fa50ba9f4c1bf27d14e8635d93a098d30c34634558181fe032a923c07f248d4b3e0e292ce82ff07240bf512b8eca44aa9c0c6bf270155a604e9568aacb0444ab254b383be52caaa5c41d2a95550e0ef9542aa73109ca9c52c1884e4b02243c41d090d49ee1bf927aaa330dcca8c527183be49c2a37c11b28dd51462e99450a4df077c93750e783ca439aa26c423289952be0ec94aea41306fc904460b8d42182a9fcc68727f14af608a92bc92471b54491525d88324972903c1db240d4876042921ca42f024490b5211821e4842577c0f715dd241636d890491e7078447949158ef624529b9c41726e54cd621093a4a56b1ddc95a51878eba461a8a6c417229943d620c90f49fb7105c7ed4fed871a4cd47f6557f83d20e3419d432d8bee0cb4812557d8182014c09b557b87224c7aa99c2972a6555e6809908102520d52abbc3150f0d435e3a890d6a39709e48e5557587021f643d5557387021eaa9aecf79067507d63ae8193120e4d740fa81f100320a5c06982d0aae30e049bf51cd86fa473291dc6710cee48eaab7c77f0c8155b62148556a12f078484b556b87ae0044036556983b6087c1415567884e1c340f1866eaacb1474077552d8b9654b2ab1c41101221fc2ab0c4250aa5557e36187acaabb106424283fca967108ca59555b8dd64902aacc6eb2225555e07e87fea35b06548d68196aaab00cc01686df0505554e0e286072aa305a40c0554f87c60014039554d803206dc075554b8c6a0fe2aa4c0990916444aaa3c6dd0e2a1a2c25055458dd6127aaa1c619033155060558103019554fe0e881090ffd54f635d8714aa770aac0675145a28a1992a9cc45d0c220f72a7ec09f29f93e0e0f18f82aa6f014c028869c8c631124a4e44878c62121c1fc553588be5272a99c295003154c636e84352a5f1ae434e50a7821a429aa96c40b089e4dc69b883c8a2db1e6c8b6552b86d20c74871913722554c1e1ae9306aa5344a47db9527825a04a4805552584d6456480286f4aa4718042ff87430e6e14b4a90c41907f1547e4f189c50b1e27baa5bc7970dd21f3c39b869c84c3486405694b684b309843498258aa3b1cc43d6537f8d7a4dfaa8dd1df0d8a1ccc3d655199faa1d6ca8bc68d0f5954560c58174a307460c235446788ce11ac35f9372aa270a6488f5511812a444aa87c4ed0b5615a2a86cb170cb22c62a85c6b903c61c348308464aa131d3498b55078db218e292dc0a924b5541607b9272aa073f4ca0e8748aa03149c07642c5a8d2)))) (q (q (ReplayFast.packedGroup 6 0x56f6adc95bd0ad14c9e7ac8f79264d5cee09784450ae15ce6348973783665772b9ac6bb046d27662c889d8ab2f0a2491d959725cd2d2e3268b4aa34b0a248d292e6ae67025403d5731826244a2b97c0832809596614d9658ae5b1f9c3d5429da2ee1b143cc81ef2caa1b7c13c91c7046608dc14e8fd92482097214ed1770f321d640c58749053a4052b95c08102bd5ca61c4887aae4f543c348890cae4b3c54b91cf190f063b72b90d30f07ba107c38a571f8eb2187ab8ec7790e915b7eb6f8fab121921763db885cae371adc3ec87a4ae331b5cb73570d8d665c32b8bc41f09355c163e997050fad5c562d58f4cae271a6c2b7571182623db2b87cead07563b5ab86c6d7085e48f2b85c7ad0d16543ab84c31d21915c1e37493478ef24d1ab82c6db0fd1572608595c8ae070dccb80c75b20b55bfe1b99512a0b71ea482d87acadfb19648e956fb86be27d2b7cd30f07ba107c38856f783c2464ab7ac293026245aa390c78f0e41566691d95989ff31a9c7fc53fba7f6245a393c7931ece1c9ab30d06b2cc215bab79c13123d95bc636786a31fe15bbe1c096cc94fb1e6436f8fa6946f5bbc4ca472990fa28da390c7210e5242dc4408a3792724c9a390c6810e41284e5098a7d06ce28da509c36906d6284ab77c38913ed5bb64098074add727dc4f2859313755ba636f903eadcf1ac41b58ff0adcb108c9d255958dbe5652b71c4210aad5b8621c950eadbf1de42d587d2adbb1e5c3748fa6adb716b445456d98ad21ce43eb56d78d864112acdc3712b3541161bc87aa921b16ac82247278e4e2432b6ad35907224d2a11ec23d1c315b4e21c888d20d6598627984f52cc21a72b68c2932d9f0dc4b5e56cd84f240d2915c4bf245554a61bd829303e654a448381892af15b2e20f83dcad93173c76156c78dce4d628ffc0a901ee47fab62c3732d695afeb5f91b6ad870de4a8956c182360592afbc31d2bed55ee1bc81f32af5239eab6842911cd5afe9868916ad7b0e4c88f530d8ed24c32b5dc29101aa0c9c16656b98dc218e28e3c6c522ee471ab5bc42107b9597eb2f80dca1471fbc07b90a2aba31b3432487652ba118963ac86bd0c4957de1b38722a57757dc95d56b58726572a8dbc769236d5ace9e4912ead630e4ca8d56af899e45f2b56c1ef2392577492096aa826757740d98132ad5705ac11a56a9899e1ae4b53c43908d55a962fb86d5086623eab17c06b257e58bab51c65925015a8641188b2ad3f043c832511ba3521c2c88d569da93a1872b13c3152aee0eb432182650e293e06235962708d91dd61af878d070e0a343ba86758cea3e043cf569b8d2a1d22b4cc3712a255a5e1c2911ead2b17648ad514bab26452cadc47278d021c9c19d5693887e15b2b48c4a70bd15a3e91983ad02ee099411a52fd836a4bf2b46c89311615a2e30383caa24f0a4c893568988261ffab43c7310add5a1620984b48fdb1fb44575683875a0ec420981d1011e0414a664865a0fa4562139c27310ca20c2b40c17704ca079c119567f8d3608d2b04c6cd2c1159f63bc85a5238159ee09895b2a15f42bc25a567986ea45fab3bc16b060d59d61b8917eace70e448b356718d8218829c9c29905c70e448ef428f85c20b8c1479393034959be0989332acdb42d40af566b907e057ab34c0f9108d537601d808729b9599e35f861ca3ff47fc06d5367815603fc9b34fd79fae057ab32c6490eca1e1a8edc2990722476c9ac47f390b21fcaae2c29b2b89598e21f859f0ad959860fd81f7003145c686a91712aed597e0058830acbb1f7c504518789da1d2288dc37b0eba461c8d48193237e446ca0984230462019c7e5565b802e0f449af5659853a006286bc1e906b6083443790d6aba3574480655b58dd610fc2cf95bf03ee56d2b2bc6d12c7d5956375843f0d39594e1ad90d6aca30f64237564f83720c0ab26c1210ad9592e3bf81b9060d218e3268862ac931b0c93d5647874a0eac71b4cfb811e522267bccfb089e33dab22c03111cf00bc33748638d4e183447388db10c6240c10696438cfa1bca391c6a702fa193474e860d0e462392b20c6a10c9a1bc2b1fc4ab0de1238647086f0a06b07bc81a50c986ba432497f563d8cce57f2b1dc6432aed58e636686492ba958b60cf830d06051c1e035962d0e0d58de37087770c7558d605a80d6ac6710841ea56318b4256fab17c37b00d6241c0a9815503121794069901322b558b61bd816101aa583a383c69325321c1c0c78f86a877169ca1d562b84d64c1ab14c46f082e119ab12d57d01821a740fd8136aba7574c09b4f4d8dd20e547a6444b88961bd295dd2bb2c4a187ab13c4cb07b1589621183d4ac4712f4b10c43508d5587e7b39174ac3b005409b561b933a0d744ab51bf8eba46fab0cc68b0e29585e3be90caac2b02740364239827e08e2b09c0bb1f8958461dd8446ac1f01ac0ab516786de459ab06c4330ac1582e01580290661582632486f2948f0c5452356079be6157475156058e7215c2231c45b08c61a7297cc39323d53a7635092f89c473b4c74e83a91c4521ce4398916ac071a14b00c69108c957fe1dd83daabfb078419855fb88420f62afcc4230cdd545ea8b8354abef063400c5513871e544aafac3bb07a957ce01388b7096957c632181770c3d57be36287acabdb045c06b55eb87e60062af4c0330aa5) (ReplayFast.packedGroup 6 0x5434855575d8b42458a7d5c7cf1f561f4ab85c4bd0bd947f601891fcadfb0dfc8ea564d8fb644f2b20c75b06fe5c2ab1dc68b0f59567635093238c9a4cdc99186f0a3fb00a426d46f18da212b43785001807a20ea439c7dd10e52c4607b878a90e7169498e478b815247f2365c0b113dd13ee36884ad2c810df61c08edc86871df4bc040b18f160e34058937b06fa0d0c86589d0868713ec1a1838d0ed202c47fd86d70d964094800937b051a0c54588959d16322c2c2c88b012dfa1df41fa91d3162e1904321874f033e21ccabb559d8ed2161c2c58b0f15fe5bf43be83f5161a19043a7819f2c7621ce43982de96232c442c38b1a86871e2c05890010b020e343b48ffb0cfa4dec1be84fb087e567448e937f06861f7c3a78b22ab3b13ec21f878b016240042c0838d0ed23fec33e837d0f5e416c3a5834289f702c41c687691ff61b5c4da4343ac9a0d0a058c9371ece435427d878b06fa4dfc058874f145502c6058878b06fa1eb49bf8939126e3d9c86a84fb11c628acae0959c816324e443b838d051a1da418a82df05c224dc7b390d509f61e2c49e87f711c621b43a5875b2aee46dc5088415038a03f405850cb8d6e1f7c3d550b78b3a13b4bae87ac89f71e2c93e878b0d8a0df427d874b0f5902c61ad91ef075a0ebc39082b1016202344004c5586b60aba27dc93910ee0e341468769062a0b7c0cf88e305aa0cac3c586c504020df43d78793066a4dfc3d587ad0e5613ec3ef839718aa3b4c85b835b2f1513eeabb86430f5e1f9c37690cb062a5dfc8958a7109f62c62bbfca6f162e13ee1ad84fa8f17274c1af878aaef70ee41eb575f9df2173c716538d8d761b7c9c6560bac163e2ab8fc6dd093d597e8e989daac2f1e642ff86e51f4d46d636e91b4a17f03f485f55898d2211b28eac75b0f513da63a89588921f03f4b2f487d8f2607a435388fa895f12bc259937889bb47545374343871a0a343c9834309ba3da443e8679121d4cde3a79336ac03238c3944abf895a12c455f55c78b1a40c2accc7952ebd55fe0b0843f0b3e1b742628f7109364db42f3550d8d72133c21484212c024d3a93bc4c52ef51aae3a786ab0c19473636291cca3133dd4a024b03862a0b82572c1ef0dbe09e412d467b8cf615821bec35906fa274c3c5c7690f1528968c480cc8f171d34acc437d86fe0df231ec64912450df63c5835903d23fb4367863d06fa1d441bf8a72910305a493b81828c7b0dfc31e878b86fa1d44bc4463d86fa1d441ac838d051a1da439488e310ee07a4abf8fed11023de4369893d110a400418a83af05be067c31e858b0b8e1e2c321837f2f0d18f61ac838d051a1da4394887706fa1d2c3a7831505be067c983826503d23fb436b86d30d9618f4512950d0d6e1f7c86e4a2595c61964570463d8d6e1c4c38a87df162e2c6456f84bf0c7913ee3b4838d051a1c8439488e310ee0c54ae391b72aee0b8416f88850a7a071405783ad075e4ed4046827286fb0d641c6828d0ed21ca4471887710da0df4188958905620abcbc2878905c20b7c0e281690a7a289427d8aef1066216442881a522560602512c359071a0a343b4872910ee0df418882df033e238cac487892f0a14f443682af02ee190c35b971f144a0e0451592972256585c5164a2583d205f47f68b030da6585c590437d86b21da41c6828d0e421ca447188772efe5e2c1be84fb145e0c548db957705c20b7cb32864309fa067c5169773144913ee1ac8769071a0a3439084e30e52238c0f4957f1fda220436786d30dae24f45948ae5200246dc2c084fb0a724cec583578b8ed229cc18a91b72aee0b8416f96650c8613f40cf978794e25dcc534577f86fe5dfab1dc58b0b0e2bfc5878add2c76474abbfc3592f1655fc440893d20023de444281e91fda1b2cbc382010d6e0e3414687690e52238cbbf8a6b2c4e13142c38a6caf170dfcbc4c38114215e1e1ac8769071a0a3439084e306fe0d64abf8881127a40042c0820121da5dfabc2c3590ed20e3414687210e52238c43b886d06225624158878905c202a420a84fd16695dfe52f977f14215e0e090856aaf030fd429b577f83d21b5c7f647bd8dae164c3de51118ad615b43989110aefb045c0a7577b8b3e17b2accc28d071a5662bbcc1ef04b95ddebb8811d0bd55dd634586910e255dce3be86e50c755dc62f595610bd90fbe3be83ef0a59088610882210d395dbe26785ecad231b5c4e047858f0a1bc429c9690aedb019421d846aaecf1afc809976700315dae3be8530aed3042c077576787a21192bb2c4ed22c55d8e35a92bb8eba4aeabb0d23b1fe15d7e37591c6aebb1cac298569dad3a1e92b02c5ad087e5814b6d57458db25d12badc0d7005e0662bacc7310d1615baaf5d5eb0c815d5e0f08fca8c7b1ad432c863caeab10e4aaf969d8e6215a27b4c38d051a15a42b7858102423da43dc49058e56241231ed69d0c795d4e088956ca5fb07dc97e574d821e03baba2c6b52e893db627685a92e9a3db2ba8c43f2b295d3e7c4825a9ed33da41a1574d8efa0fd499d94190a6d5d2e324862aa09b1d8c82657498bfe199465b485f90be43ba48ac7d9122948162769204ae8f01bc13148df9ef2237a3d3c75b06fe1e9aba2c6590e255b4e36f87990d725b4aba1c693046d187635a861cae830a24390573f8d7608d2b9ec1b30605)) (q (ReplayFast.packedGroup 6 0x1aa43978a8d1f4e287c54790050de12a36545959d2a4a0b04bdc97c70c9a18b4354874b2b5e5f6c49788f50de2570454655af923e23d437897d6ab3b5494bdc97c70c5a0b0439787670a7a567450f8add2dba5f5a545d5252f725f1c326874b15163f9c56dc9190fea5f6a545c75b058218b43768aab15162bfa546cadd151a5c5456d55258c5a272a555c7e921892a3ebdc97db2f8d2a2e376862d05821d6c395887d8fd25b6a401c64d1206238c7f3857915565b8454f462daf8e5ee435497e905821d2c398872b2f16200c43e8aad2eba16849898a9f156612ac368862d2a4a50d450b83592b5e5eda43ec8032f725f1c35482c10e560d7ca1a862d13924c4c4e8462d925a238c49788f52f725e2cbe386a905821d2c39888fd2b8218b4bae85a1151518b6bdc892f11ea5f1c32686a92f161b443798265125a238c3a595c1201a200c1608a8f144e0e540f7862d25b22c3a401d7b92f1611c4be386a90f1a5fa416085f50e9610cc374898f06be50d4497892d218e23d447188030c9a1b4443e88fd0de65704ae188fb1292268c132897b02ee079cbf648038e965ee4be386a905825fa4395898f06be50d4493892d10ee1e342fa89d12fde21cc3b48387051a5e444e38b0309fa200abf7c9d112f61f741ca90ccafdb1b1c11a83952482097abc5d7e9131e5ee416097c70e961cac4da85a720d21f747a689d12f1625ea545cf4d15155fae3b383e10daa4ca2bf4d6d105813f9e3b38fe691fb1b4447e42c185822752bf3c41d07f1472e35d91caafcb10e423257e3ac9619aabf0c69b08c95f7e1af838920515f461af83891fe14ca63239328af071b3c3b1892f125a249c47a88e31eb21bcc3c3839f26f55c661c59718ac7f2abc0588a9091fb1934b1f42c191fa0b044e548fd91fa162c2c69783136a3dc44e35783858223f44e4860f8b0e272a160d7b90c1e0b044d1833f8aee2722160c2c12cea263a160d7b905825f1c47e85810e620d7cbc1833eab5b01dc24e475d939216444e342c187120b02307c75b13a623f42c087632f8e1d2c354860f06be0e247f886cf0dae27444da875d2fa1183e39782c10c1e1b3c36b89d10d72263c4da84352dd10b0647e97c7070a1ecc1c5898f12f60b04a89864706b218b4871460faf8e1aa447e85810e62458c3b1874b2fbe3fc4b738ffb06b256b449d89d1218e183c5138593143d5f7ebe386a911fa16043b1875d0e963fc4b7395ad2fa22acc3838a2eaf8723d4be14aa786be2a9abeed7dd0bbe178473157dd9e86178c72b57d9a0a60c1a7ffc7631ffd5f5e55d857915bd5c4e1c291f4a37b10ccabf8937202e158409091bcacf704c4b899126ab5710fcad548fd8ec65f1cbdc88fd1fff0d7c87189271eb25f5a47ec98f0eb623f44e9470786e21c1a47ec3712f8e1aa447e87630e96272cb3a89c90aee268c383894922b20dac49393171eb21b4c3dc838b058123f6bec87632f8e1d6c3a5872f2cf60c541c595a511fa274449c893713a6263c47187f5225615e48ac8575139e268c4a489c90db23ffab3dd7b92fb21d2cbee89370fea45644c78575129259ec4e457ddafb241c44c782c192f60b044e757d9af8e1d6cbec89370fea274cbedc35f21c55f663b197d787121ee2beac38b11f95f4e1c49220afa310d436e84cf0d72126c9b99062a4431eec3dc867d24415d4e2d6843f026215c21a1c3432ea6474a989c7dd26255f3e016803102c95f362c99030abb71cc439595db0a595f2e1c4833e9edb40cc7b6487d8bea0d9443e892f21c55f262d59162ac5b029426d462d925a238c49788ef0eca1d2c399872b0c5a58b43c357c78eba2732b27c64103b218e2383c6c70e0d0b061c795130582593abe2c41d03be19bab27c7330e56593a381c7030d391c1e3839528af870e9437953138db64c4a572cae50d7609e40d787130e2e109c33557c1862a5efe91183aeaaff1b5c2c987b4a4ef55fc93b52258ec6489482657bd8dda1f82bddcb230c8e2ca27f4cfe90ac15ee63ad89d2af6f1cc439585a10ad21a443eb57b58dce126abd9c41b07f55ec621f85ad0ad15ebe0508282af5b012c09b5487884e521abd5c31d0ea21e1abd4c7630f695e9e35b87a4a5b7107c96d57a583ee5952bd1c7150e321adc3f152a5905e215c95257a18842025c84b50b58102560c85a9404a2a744ac3239152abe31d4443688e3246657c47b4579f87463b9a512c10301562892bcec51909395e6e04e8282af330d9c76e5797886a12fc232517383f245cabc2c6b92f095e3e0548800a1ab0d7cbc7486590ca4352bcac43111f55e4e05889d4af231d348db89192f1f3d9c3fa90770cee1e7abc5c35f2b8244dc8714881837e2202ba4c5fd2e915ba63cd96e8ad17103cb454fa78f323e9ab2dc6bf2cb559563cc9654ab571314ad551c78f2a471aaddc29b2b75473e35691ceab431f64ad0563b8fb65e2a48dc37902620d54399963b1235128e18684a2a58f071496348e58d5a473c0be88e4a5eb1ab432391cf25ea44aabc6c0ff10015e2e2d0978b0f4a5a74395869126255e2e2d086850d164c4c39c8568a70f1cac9c35789884a1362ab9c6c52ae55ae63bb96b8a69f133c235846f253210dca56934eaee706c4bb9578788721b0cb4e5785899e1c5aa85c6b90e22542c38b578183be0b22bbfc4a708d55436267976f0bce) (q (ReplayFast.packedGroup 6 0x1024052870f0bbe324c26f847109122e4403a92a5102d613e18693df062a613ac39c5fd0bfe1004c389865193561c62009851081261bec138c92a7bf1d14397980d059a4f7ac27cbb10202070c0cf8c1702d20aac0d1885510a6212cc278a9b27ae1fc43288c9ab0db325c2f18c9ca7af17f42ff93e7193948fe3148c9a9537070c91f8c1702d22a6c429831503452a6e424923f182e0c7454d9209179a08041348c4330da2ff41d0808127ae321ac36c07d061a17f4086986d1722021464a956719361e0c0b285e1192d61b608685fd11ee61b45b8808b192a559c2f085e5275d61b6c34922d097a490291fd23f1886023404483a517fa2dc4c35c14918d948fe18687450bfa180c397980d240e4f7c6368b71059a0e9c0458bfd193a325408985e511ed2a6e186819f01b248fc18a831d182e613c904820104d2310c54d8c9501162dc4c348085172161a634a868730cf11949164a9b8bfa17fcab38c9b0c8e193464e870f153561960f1870b0cd1618e07f80c8b0c34fdc1008058b0bf4d8cc2d8c5929030eac6215401807217fc300944b2902325423884792a42324a634c1c305b6068a5c5c081011a2e2a629d40118d2314ac2ec1d92ffd2ea65d583ab1751616e2ff860303aa06eac2cc75310c9615e3018601009602d400c4bcf8bfe180c0ec81ba97872f0c5ea8629179d0ca60188033065130ce6198c9ea42b485420a84131951485690a8cb0986732b43148c32b0ab11241ed585380624e92c28c40f082a325ac27cc17282a30ba9b1c5ff0c064d8ac26d81515ed306664986071831612e343872f0f5960b62ef855685031a1c34b868f006a0a04a9e982d046561260f095e2b08f32dc64e86071845607634b874530394f362fe85ff084e4f3246fd1cf11be4bfac22c4293081313634786870e261c5c626984383ca5ffac20c1e3247160fe343872f0f494fde2fe860327ed60f65b88453192960d61118143306960ee2bb8ad2b0732d845f9820717dd60de5ee8bdf07562f5aa95c7652a5560d68f68382a41f1d0c34b87450d0e180c30082350296018c0a1920eb06710a491c5831805600bc0b2582f8d1e1a1c38985e50e2960b634b8687046e063cc15c09f006960a62fe860303b6426c0cb58278bfe180428d83fa9817302c3038c2eb04b15e4569427d84fa00d2c11c385075d608620f93a4b03f191c596581daa4e0d52c0dc7370e8a0c14121923ea76f4edc5f740658d2a1a1c03258158c061804c0a581985120d8c15758178d0e1cbc0a487ac977b308c63182ab17795f9e2ff86012fcd60569be906ab0274e6460358118e6e1d1412482450605603e6208bf917ea0e945f9580d8bfa180c10e93f783b6065a877cc0727ee2fca437c2890eae07a40be90ef10de0abac05c6950bfa1a1c300841f301311ac1ed5807800256029ffc0bb27fd601628d849ab0075194c00c42509bd5ffe2139238affb1a343498712aff716943e957f98c922812bfbc4252176155a84cc42521315fd67048ce3040e387abf9c6b1286906de00b81b707f15fc62e785cd1e7d3dceb2c8f72af4f5e9c26d57ef897a127279ccd5508f23cd26abcf431e7211d46ab56db887e5b6abf6c6e7086a1292bd4c6d72f515fa63228998af87106c212849aaf071d3435186cf0ec65e0cbe1839907364c92be1d7830e9a1a8c367876326f6568cbe1893aaf071a8c3a6978328695f1e4cd97c72fd259bc50489f30b1a5c444e057e9af8e2824bf489df0b1627cabf4d7c7133604c4504966313be16544e05117a22e01cabedc78105361d22be3c99b07265f1abebc1312cc55f1ebe3899aaf93171471d57c78b024102be2c45308ee491abdcc0fd10755ede1d483a31e113f3e20c8fcf09b611fc34e579185b6069a8d5c0b323555d1e0cf9746af171f9cab946b387124bfa196c6d303d21acc19657618832136a901c6c506ee07cc90187acaebb56ec30b863aadb71b9c252560d89ca583293cc43524f15a6e4368728ab8710641fd471f8e3e1e7a317c7710c5d57063cc969b0ae156be39c85650f9d55be0db956e951f13cc27a868b151d1bde35386f680cb019423647f98ff20d02acec381239548e62ff85fd0cd524ce0f4836507121c76499871d0e3e48e238ecffb0e3a24caa92c6a30f3d4d76320863b077e5642197c1e5065d0a7e0ef819683fb0a7c0fe8356a5770b0416882cd03ba464a33dcf59118e13942c8867b10f118be36a862ea3331e8c8cc86f2a30f1e648c3523b8dda1f9a828c389200b48ecbb0935d0f3d2bce5758af29fcf1afc3374f638a1e1532555c4351ec52a3e222843925752a367e386412f8a18ea545c5c91e35200e3ee904a8c5b1b6c82842c18c5a272c54582c12f7254943adc57913450b0639897c705825ee4a92880313925f243a5835f21c624b447189c71fce5f1c32386430eb625ec94089ce943f0d7cbc8475baf7254943ad874b10060a343b4835f070e219486a83152f2221d444383ad075e0b7c2a18545011a0704433487d8c8e248a401d7e9131d1d6e31697c72f721aa4bf482c10eb61d2c39586ed0c9a549450f8a8d155a200c378887d15492a36a928a8b8aea5ee250fd7b92a4a15d4a9297b92f8e1934376862d0d520b043ad874b1392287c1b290e3125e24b447a88e30de23f9c4da8aab138d287e545952505821ba4bdc97c70c9a) (ReplayFast.packedGroup 6 0x29c80552358e8a1cbc08c8f9320c944265a78281014a0b4c03b88210e6e1d0c00d808700fe03245fe8b91014e02a408c954900962f3447b807b01da1784244852c969f0b4c1528b4f182e0ab46369109010e449609e8bfca2130a9403b90ad22120164000906500ee208407a80caa2130a041ffc20107fd0b4e91a910917fa01dc8568be505a62dc48928c43023202ac14088210192040c64b85e111ed48d603b90ad17ca0b4c5b89125246a310a892c089224a4f8291ad10917fa0a9408c9064a2132f941698b71050201dc85693e30402449462183ff83c20294141870f19390b4e5f280ab050201dc41083ff17fa03fc06482a5169e305c88482d3038e072c62193cd1935442614085ff0c02100400f9843193661c42049391192620c41fc881908e2122490c8b9087ff0ffc621910930d602ac03b882101920a941568b4f182d442608c8281013e01dc425810301ee325c5e684251f5a429c61781dd182e0524636820527d10ffe14080ab00ee20840f083ff0192040c07b8c97179a109485343ff8c0617f49038c17055a61aa169c28117ca02ac03b882117fa03fc06482a5169e305c1568c6d05a6310c479870f065660fcc1a42d397fa03fc5f2808d0ffe205ca7d8bfd01fe02343ff88430502031c3a187450c0618040218019018a043c9d38c9902be16f42e38a81192d0a0603b884b050230bc9f382d31886070491a8bfd01fe325488483ff0ffe205c43383a9040244946368b710d2a1a1c2328143245a2f94a7dd4051721531e2298060a46b0b4c621807710960a0461793e7104242b434a8687246a2dc409d8be5302e1194835954130da2bda91ac057224a60f403051258bfa180c1008207246a305a169c07710960a0461793e7215a44945c882d316e200e4a7d8bfd00b208049fb94c7182d53ee8928b9105a62dc401c807710960a0461793e707fe325485680ff30c2305ca7b81bf0ffe210c40b80730952057a169d125172201dc4258281185e4f9c1ff85fd0c06481c60b81bf05a6050c5f2803d02922ff407f94fa85a7180c2fe9207182e44940f08281185e01dc4258821018e1a3c34b87450e5e31b416882ad27d20804c14804517ca02ac06480f7179a0b4c13158298d2a1a1c2329614b00b02acc3157ff855a03229ebc6950d0e088cc335125850230bc03b884b27ce49ac1ff93d717fa03fc60b81bf0492321c89282d505ba2f34b7bc10f2bf949ae0f08077215a17f43018b4f032e481c152820116e249ac9f080f717ca4ffc5e653d780ee212c1408c2f182e4f5c5b894c7a98e31b410593e8a98f2dc403b884b050230bc9f390ad027a2f94c1e9490a7af0524c3493d718d94f9e64a85fd0c060244042808b011e310c5c88b7117fa0524903986918da305c9ebc20127d10a061ff8c95050202440428c43048a2e421ffc40107fd0a06140936305de2f3407b82d520ae20c49f642818bfa180c140883110324f5c62182451722528403a8b7108e211d49038c93182e5f9c0e58c9aa7af4d8c1748c870bfa071c60b8fd9057a0e6c6364077905a01dc140d87326c501de4168c2f050201dc5e680f727ae4e443fd93e72dee32529f3c077179a02a49f3882d084a1064a638c96adef02440478c432dee2ff29f3c077179a20b405487370e8a1cf42ff872f27ce325c9d89105298f50bc64953e780ee2f34416811d15de13e4c3a8c990ba6153a9c8cbcd0bfe180420083ff3086326c2048c9307f613e457743ff8bfa17fc9f3407780ee0ffc6214815902a406e03f94a080ef043c1408c2f0d1e1a5c2ff860104ca070412e80f101d60034a63901b005a01dc04a809907f22ff464a8c9301fe4e4280dc281021e1a5c347826504ba03c4075800d298e30bc0e085fd0bfe406c5fe80ff0ff61004c3c501b821e0a0434b868f04ca0974075800d00f603c4a638c2f03821cdc0b285a32ffe325c80d810309121fec2088c94afff168c34786950bc26012a63c73700fa0244046807b192a2ff4245848902ca178480d53e7a8b24f52884c5fd0bfe1bb4377866519350ffe08795fd050330bc42a87370d1e17f4343860305aa6194175810f07fe1f5c64e9109193661c40e281a90c52324c0d18169182e2d3c0ee8197057a45dc3f087e3050242ec20d8c950e2a325c903810316e2022c3fd512d811e057a884c68f193a1a5c2fe85ff27ce096a1ffc2d510aa17f42ff83ff004203fc0818bfd192e442464994c7193610a4a2c43ff85d6321c16a88550bfa180c9eb912d193661c4c2781a302d2305c5a781dd032e0af48b38c6d07fe2e44041807f30510ffe2ff860127fe2f9419b89990c52324c24a852707fd44b6896810f05aa2154c3b81e50bfa180c01a97ff080232543fd808b012260a65b8920718854f5e0e081c518864f5c64d512d821e17f42ff802d30f606fc0e081c5182e310c64d9829225961ee03e802d0bfa17fc3fd9879b0e2516464d5877a9da305ac32c2d5105a6192c3ac4f90bfe18042808507192e5ecc649587385de0b54c32d3ed1799613e0e287fa9537327454d80f5020a04245fe8c970bc623da54dca9b309e61940e185fd0c0644949fb920704022dc43fd87f1215a214c0d1800300b1449660b81692249613ec2782d505b646ac5e65865838617f42ff8401193a61cc5e682db30ca61cc5e68023003e100464d93d530a2))))) (q (q (q (ReplayFast.packedGroup 6 0x41c14085bd00aa2ec4c2b8141027e2e446368b71010201dc01c93c09937176464e4b4f992e2a845fe8107050216f402a8bb1192a023c5a78be530ae04fc5c88b71307a4efca7b4b4f8d0e1a54232874300aa2ec4090856f169e052cc258c2f93460cfc4e94b4f85022a845fe8c97020e16f45b8983d29b92a86140805517621a543a186970e8a1a1c0a28139028e15bc2368be518da612c1aa8b4f307a26c464e85dd193215741af8aa0969f2d3c1404c1789f2140c104428180aa2ec414080b30216605491f428199360a0439b86950e861a1c3978bcd0a66605460b87ad15ee11947dc93b0982f0a0464b80551762326cc0a83ff17fa173427c814102962f945b8873d810e5222140c05517621cf4c0a83ff17fa045c91f80d327224e8c64986950d0e17fc60b912515ee30bc2368c5902960a0260bc0551762326c39e8517179a60541ff8bfd24524e447c78c1687ff1a54343872f07fd48fe343900b01ae019493d8af6a453326c39e8517179a605402a8bb1022e1a54343872f24521eb49354c2fa6c6439c91f8c2ea7231a1c64d873d0a2e2f3439782d524521eb4c0a80551762045c34a926b95ee2a042325229993613e402a8bb1028e05040a58bfd17ca2dc407c8087015a00ec06d942129be20ea892d22916553e3e343927b2d65326e2a6981500aa2ec434a86870e5e326c5fe83ff828a051c1ff4c9b992e321e2e689ca87ff11b41ff4c1798b20b6cc2f8c2e979f1c3c9564b4d822e10942aa4b418bfa17fc5a64ab78166402a54dc0b3284d28d638486648e7b326439e8be50aba1a543a1856900aa2ec42fe86870c061cbc54d917724f61eb40cd8147182e2ff42e18a3495371a543438a9b08da1d0c53dc56915ed28d65a08a7b02fa28d254dcc990e7a2f942ae86950e8615a402a8bb10d2e1d14343872f028a052c5fe8c6d06aa1eb42e18ab706be2d0a39ec05517621cf409f8b708e7b01545d886950e8615a4343872f00ae11b40a083ff8f5a2bda169c5c32b050a061d38c6c8413324c06fc5ff0c02570a03bc2010416082460b93f71885015602a807718b2031c0e681c918864f7c60b405580aa325403b8c5902020a045e680a905a62dc41ff80c9104a037c427809127ce310c617981b30b50ffe03b8c590bfa180c15282ab0552305c636822903350b4e1408bcd0152015464a807718b2040406385fd0c06022c06f80c9054a0aac60b93df2752066c6218c9b27aa2a6a06fc0a9192a01dc62c81010bfe180440f88251056415c20093d5080a324c1fd84f901be0b5416d8bcf185d0a0602a8c9500ee316408082d307fe209439e828117221fec8568c87182e0aaca1680c917ca029c9c48f8e990f015464a873d05a601dc62c810105022e443fd90ad07fe20943018601190e0a9406480a7015600645f280451f1f2dc4c1e94f6990f01dc06393df1886316408085fd0c064ea40cd8c9b153708049e8428180aa325439e83ff104a0b4c03b8c59020217f43018c8718862a6c60b93ff17ca02ac06482a505523f649d4819b18da30bc64d82010452613c5b890ad05012a6e1ff882500ee2a6c62c4c8780ee316406393df182e2a6ea1693ff17c91cf603b8c59012202146218b9115361cf21ffc055192a213c1ff8091010a4f9c6218b910e7b091461743ff80aa3254169807718b2040482b42d388021044202986f192d015603b8c590202031c3a2872f05a62f940558055054a0b3c06493df103e310c40983ff2e5e2e421ffc077018e1d143978055059e4f7c62182cd18b217f4301809907562ff464e85e502ca0dec017819680ab01dc62c83ff17fa52041ff8bfd00ee316439e805517211cf61d08249190d01561ff8bfd05a62f94055807718b2040402a80c9103e204c334c08128090ffe03b8c5901460ffc54d8c2f30b6606c0868b4f02c90ffe3348c1705a62f94055807718b2040402a80c9104a203462183ff16e2081c14043ff988601dc62c814907fd19a61698be5015601dc62c810100aa0324412880d018e17f430193df0336310c100828116e208a41ffc3a518d90a0601d808900b101561698be500ee31641408101018e1cdc3a187450e7a17f42ff86030c021cbc15582a9182e31b49ef81992752066c1148c430066326c1008b7101124f8440587ff250a61c464993b900a90b4e03b8c5905a62ff41ff82a9027a31b21ffc077018e1d1439783ff16e23e3c60b82cf0cd231b49fc820b14213e3e1698bfd07fe01dc06386970bfa1a1c30193df1f1e066c09e82369f1f01dc3a280c70e5e0b34334c2d322490ffe169813b17f90b4e03b8c5907420eac6438c4304862a6c61742818bfa17fc0de81d1039a326c621870d084e19a203bcc9d07fe0b4c5fe82810bfa17fc7c78c9b00ee325c2e692359632191c58b4077850201dc5e6810f150101de03b9109904254121ffcc9d0b7a0ffc62182d317fa023407f82810bfe3e3c2ef8c9b192e073cc28978f26f220045e684f90746029c08780ef05d6321a169c3ff18860b4c1408077215a1a543a186870e5e04f409d8c6d16e211b43d682090112016401c8b912a9215a457b8b4f8bca32721ffc2d300ee20842fe860307fe2dc402292070286305c63682ad02764e421ffc28100ee42b48848b4f172200e41ff8058969f44245a782d300ee2084935804b246a4e465fe80ff0192) (ReplayFast.packedGroup 6 0x536424d4a218086012c0aa484d8bfe29fc323864d150901be02f83d700de01545c887370e8628842f285e30bba2e545a78b972fde2e6429693c7172512de05690be80bf01bc02a85fd0c022e14a569821180e2a845f781cb0bfe180c6008413096e4cd4601805f17e643bc554809115c62134aab8bbf0166402c021983915ce075c9f24ae797e248241528fe295c702444599335180617f430085cb30aa12ea02fd3351806301c02f878317e9017e25b86010c06300402f808b16c2010c00c80b3177e4cd46018aa117de09145f88169012e301c20981e11f96105c5ff8503258d017e5508bef048a2fc425b93351806615c6038c010826072c301860100be2d840218019014e02cc5df80fd15cd017e5eb8c071802104c5f781cb0bfa180401d805f0ff642b4a6783da80bf2f5c01d8bf1266a300c08480fd17ea2efc5c884491fc60a9415f805f04162fe225bcc071802104c5d184b716c2022c5718afb0202040c5fa97a118052bee5508bef180e072c2fe86010ff642b457d8bd730aa524257dc24517e2180c300804b27fe00645df80a715cf4b5c16e824917f52b8e60084b716c2022c5d18c0708262a845f781cb30722b8c9ff8bbf01ee17f43009855219d2b8e5b08ba317ae4f844058ae30ffd12de5d184b715c7040c57144b78c02180c0218019014e2e8c6008c0715422fbc2fe8ae701222fcc1228bf102d2092457d8afd0192207c42992cf096d2bf6152969f271d2bee5fd8bef048a2fc40538ba30e861d145df80c505ba050c9628bf9103e5ffa573c6010bfa0f6c6038aa117de072c60084130ffe22cc2249335082617f42ff8c030b964fcc25d4ae3a66a300a554cbf50f06301a550cc0715422fd499a878318052a86c1085fd0c0607740cb8a658d2a456c5c843d787ae3022531c1e51f950f5e02a933507ad288e2448fda87af0154b72805507ae4e9453193a500661a543a285fd0d0e180c300872f07b611ac8ad81971f210f5ec10805480ef1a3c2fe86870bfe1994c20871680df015434a87450bfa1a1c2ff86030c021cbc03784711fb60f5c9d283db295a4cd4019841f00ee2a8451185dd1f0229948ad8149032e0b44531d3c9275d288e02a8a21af9e4e92457ccad08ea32923f6c4710b1a5baa1ebc5ff08e23f6c5ff847515cd01be02a85fd07ae01bc25bd37317fd01be02a982100aa17f430094ad14c601bc34786950d2e1d142fe85ff169e127c65288af1722112409d806b0292605c5f38c7106aa1fb425b8afd13320d9451147ed95f628841b28aa8896f104c04286450fda12da531c5fd26e6327a1ebc05507ae2b9cc108a6314cb05144574a63adca6084656840907be1a3c0378697176a2b8c5318a6504c6616c16a82ef24b62f42532c06f0d1e1a5c12f4a6399161a541ef868f00de127c62d8a63073e311a531cc5b176a32b43a285fd0bfe1cbc9ef8c1b059e0aac532864714c52b8e5da86950d1e01bc24f8beb048630cc2ff8ae297d732b40378c4727b6073c5f593351952040c5f2880117a2029c7e24beba66a316c656878319512f9607b978e9037216440d4bcd8aba141c41d4bb1821a0592525c5fd0bfe292a573d8211801292e386902690470bbc9b143d78d2a0f7c2538405010a0154343882307ae22bc09d814517422e44bb6915b15ba4e92507ca4b14ce0d945074add8bfa180c30080330846108400c819717da2fac0538bd902062a9e0e58800915f1a542fe86870c0260221ebcbd7115e021425386950bfa1a1c300846b16c20f5c01c845300b610844088c03116e172c25a48af8d2a1a3c03784a7093e1a1c39781430f5a270c0688bbf027e2e8c34a868f00de129c24f80850c0618049be88af0aee15d4a8296a1096922be0a18bf92a4e2a9a411c69507be1a3c03784a7093e1d0c090856f115e208c2ba8adc904722bc2e585c10b7a1a541ef868f00de129c24f8687172211ac573803d0d0e1cbc3d698170296300c6028ba3084251240558817104654140658bbf01ea513a5c8c5fd0c020f6a457c5fd0c0261542028085096a22bc40994e096e31aa43a99028969f17f49b94af19eea2bba574cae915e12a8665584751945082608691e281a302ec9c4407788ee11e464f405580aa2ec40688be500ee04e45fe4077841232640688be515422e4402a8bb10102050409f8c6d16e201dc01c94010503493402c420980aa2ec40688be5027e2f32068c0d105022d3c068828104122a845c88c990aba1d0c34a81210ade1a3c64a84a108ee26e25e6cb7115422e4406882810ba64e8c64a983d192611d49234aa1850203445508c99169f175464e4aa1969e32545e6808f15412f366218bcd30ea01545d8985717ca0a042de948915432a845fe4c43969e325402a8bb101a20a042de80b31536402c64c803700862dc4c1e808b00b6204445b94691926305e20d9826969f034414082098bbe3272068c0551762180c3008aa117fa48a40a58c6d04122f3460b808d0102310c5c8804300320e9c06880d320ca3162104c055176248a41408b4f0166402c0218b9119362a845fe80811f1e2f9414085bd192e041c0af883f102648642388b4f1932548c23c8208a45301545d88aa11f1e1d0c5fe8b71010e305c5e68fe30d2a1a1c236856f24f630ba60bcf8f17ca2d3c5508bfd192e0a042de8c1729113e3e64b8aa117fa)) (q (ReplayFast.packedGroup 6 0x493c5c645f3b0b6425cc0d45058036007c5b0433980aa01bc5258081007e2e6c30185fd240e2e1c303807d01be10640208485173217f47b8833901a22e0c2ae8b0c86731cdc3a185fd170214c484b981b171a616c5c482db130500fe01f80e58912010201fc68700de00fc0a1872f0f5a01549c587430d2a55242b480d10242010c80580a7048a292c30185fd240e020400d87370bfe14dc0728471067214145cf8bb9174a2e9c5d986070c52141c59d45058036007c02a85fd0196207c412889d112e14145868b250aee0f3a282c055078e3064a218c0a86732f546108afd177632046528507055a1e2a072c06f008641b201fc04300de00fc83640418bfe1804a90403f970a010c80580a700de091452586030bfa481c00d801f003a015439b868f0be611c42458489172203946528bd518722fb46108b57076e2adc124816917761f5c64789d50f621ecc65b870f172a032440f8825113a20dc3f5884f07c6010401f8f8d282a14142c888fb0c1202e419c8804972b2eec30185fd240e3084156939d11e63202072c60300de17f4903847109120394122805517b62f645f3944302d2229442c92ce81cb180c03785fd240e292c5c28471091612245c887450e5e1cdc3a195c1048a007402a83c70d1e1a5c2ff8b9504921f5c1ab89d501ca302c3038c192886305431488a5133221641c681a881cb1224245804320161cdc3a185fd13ce16442c389db13e214b407284bd213209d49164b9580aa17f42ff8bc11786181c5a3c55d168d2e46037824500aa17f42ff8c37183e328c65a86070c5227e2525c42714952d865b080dc97170edc1f14b8580de010c80587430e8a03640628249170a029c0378245003601f49da80db09f2037c5c582dd05b6322462b942f03c2045484c8c8c9717029c6168c3105b250bc6138c3503c2539a5c2c06f0492052c12286030bfa481c00e883310b22e145c58c2d073a30aa5c5c6030bfa481c00e807d05ba0b6c60a8c5702d207849e68115034a00d464784190c5232225c2c859170a0e7460a94ed18592e1661594ed18252d9e89180da96c320c445083e280df02345c5806f011e311c5b080d900aa0f1c39b87430d0e05744e592411ede418c2458489139248b44d18c49188a14dc2bb91770a0e2c225b0c7370e861d143978bc501a24e9c5ee95c118922d3e2ae89c895fb2fb45cd9549196928d62fe85ff14692bee8568821300e016a573d1f129212996055940a9463101482b405f8812415a02ac055266a017a515ccb103963072512d4ff0ff5283e0558800917f000c0d148af83ca4182426cb35283e029c9c48bec87af104425a909f0a8d017e02a85fd0c0252b402a982100bd01be046808716cd017e02f80550bfa1a1c301860100de041c5db80f917a602cc00c976d07b501be457805f02b222fc2f885e900aa2b9c51283d714ca29fc42692150e6e1a3c34a8743141e43440e581cf26c63034c0a93a505de00b420b8283093e14cc0374a0f80be4eaca6648af80be0f5c53f805527562e6c658810702be20fc40993a500ea105c45748bf80be4eac4e543d780be213402a8b4f141e4e940188ae7144a4eac0ac86950bfa18041ed915b139617a42c083d68d5b1f24a1d924087af272c30080550bfa0f6c02f868f0d0e17fc39783d7145a2c8435693f316521c5498587dd1656092419989d523ea3ffc4cc46ada42a32c46568c21020e023c96581790ffd0f5e30080550bfa0f6c186921500be17fc3568a2b14622c8c9f98cb1195a041c04792cb117e1ffc2a390d110460f5a518ca310bfa1cbc98587dd164a27541b586d32a1128c62fe872f0d4e1ac4591930b16491ab63a791530d5a1aa43508a310fbe28ba507d3ab02b21a3c34385f10e222d0465b484d941e21349d74ae780664e92512c6950bfa180c300819722b60f6a507c05f14fe2b9c90a93ab141e2e6c5128b8c941f017c5078ae7820e2b760828c5c941f283c02f8a7f242a4eac02a86950bfa1a1c3008ae715ba04fcc044ae795c6017a56ecbed17be28960e894cc941f017c53f92152756015434a85fd0d0e180c5c88bb708d6456cbb693a526e600cc0cb8aa915c62b9c5078add1741283e3a2872f059e1a1c02a8b912eda402c053869522b611ac02f8a7f2a4e050c3d68a2526ca283a573cc0f02864eea571d66d28092aa65cd8b9715431e0c5c64a7f811e4ff2512c7fb21a2314c1218c40941f1a54347849f16fe2ecc5d78bb508ea283a426c05f00aa1a542fe8603274a00c40198a7f1722602c8ad8197109a4ffc5128159275617f42ff93f3246a1a3c34385e92482168c0789811150b1c544e84a25a42a32c462f8bed195a2eec610939d011e0724512484d80aa1a1c5c8976d2016029c3a2872f0c0617f49d280330d2a456c0cb82cf30162d3c90a805f27561d0c0628143181e2a144268cb117760f5c59a4a8580be1a3c34387150492314a53fc055274a00cc5a7805f2756056434786950bfa1a1c300985707b611ac8ad814b150a60747f18a7f1542314c1248715155217a45a04aa99fc61cdc3a283070f920e5a550cbed195a2f541eb8cfa94ff1cdc3a285ff0c0606ec12a830487af32c4a018ca480df1f742dd405f80aa0f5c02f8a7f00dd2a163a285fd0c061cbc16593a50066065a53fc0950d1e1a542fe9853274a4dcc20f980b2482) (q (ReplayFast.packedGroup 6 0x4d727c7c6032fb531763a78c5c9f1b0b047c94f7781ee4b525c5c40317152e261608b889eeb0dacbf94b59871e2d627abc1bf29d929fe2d58a7e96e71f645b94ebb8ef25fea74ec5ad2db5391616096ba9c830b048c74d93858245b267dc2c125dd32a6160930485970b0416542d185820b42166c2c105991d7e160875e99470b04938472d8e5a1cbc398872b058d32763a896be9937003cb564c9988124b1a64bc6b9269d325635a911a8e471d4439148638e9e218a649c08728d9323e9d28fb0991b0b047ab4c8b85823e4262ac28918a932263a895f698eb1a9c9904c718ea24c32636c74f1d39317e3b195a298bb1d8cad24c5b8d2a55f262cc3b924e9315e21481e321552e0e22887ff1016016c0028b8298a70ef4a564c49988a311e31a9104988b0b04a144c4385de44ca518c08f1461310607b80a90a0e2f149e74c39ac360d7c1b58942986f38e41d08edc986b1fd47b3828925ce19dc19d4c31872a1ba48e44c2d8eda414209ac30b060602fc8444133826a1a4421f8132985710d4aa24c1f815203dc9684c1d8e561cc42994c198d7a49ea60ac107020a1e22606c5cb1cad302e4a9894707c2252a5fec4bd221e1274aad929897f712fc35c843508ca0f1c02a96e896c7044420d8b6285ef0bdc3a44bf18932124c34e42cf85820b3a5f7c51723392fae9e5816497cf272c29e89c68a53043ca0e926701d603c429480bc97bf3f7481e465f8cbe436a5eec40d0ffd013687b807b09be136402686df2a5d2f6e23887ed2dd616144f74bd9850608049454bd78a0e52225e9c09700f610d4126405d840e0174001818097a302045324ae381022b8a5e7ccff1a2e1e0c6894bc590322284aa74bc3876e100c1e64bc183ba1d2415a92710c2e19bca2c86d92add2ee603f87f0976b0c740674bb3822e52aa5d7c1172dc52e9e08d8ba58bae155a5d0c02d005619b25cfc59513ad2e762128bce9733021ca484b278816104c79248e58d421d9c29e932290bf2c9c144885f066a2c9c0be86432ca621a47bc92ff12ea4a04c0f485f8eae0d840f4885f11ca0e7c46f4b978e82420481f4b77850e0c445bb4b95972a39041cf8e2c972b0eacbcf4b93881a0f2214bc2c1052e0b425c8c13d021a02ec075820900960254a89807b1ee204da5c6c0fd01b92e261b98f76970f1b14118823702da06625c2cf8722b52e0e228840b227d2e061c2904e96ff3acc678820b1cd52de614c830a96ef1d5c8e140e581ca3b6c1568d8896e71adc36d871296df0aa46b94b6d88a63aea5b4c2ab1b01039615380e496cb1db42c593168e3b0d9438e4af9850e2be25b1c51b0a9d2d861c5826b1eb64d5a379c6cf0de52d7e367900c96bb0e249de4b5b860a090c1834b59a3da0a6481981b90efe42325abc38b062a0eb25a6c58d2f512d062c686d7262d2cee2ef855495fb0c749924af98bea42e255bc53d0ece1e22554c45129ed2a867038e590c0e391254cc1f9123529fe3bc9226850300e403f8281294129163a7932893f30fe429b485fa39e0d8442f49db8f020b04148918691f70d6cba048f3a9ee11d485747b381321eca411c4172ef51ece20c848909b51ec6413942c8f1712245119773229918260a78151045e01b21f1c77b20d103961558d9280df1a54343846c807f007c02a8087010201bc01f93d316b2292c1228b7b16ca03945b983b70c520f8c5ae860916be02b43c587b107ce4ae49da47b181ca2dcc27c85070a062de45bb85d316991e2e01f808707c62d7400f93d301022d64037824516ca292c5bd80e516e618a402a83b700fa1d142ff872f16b617cc2818b77084a425c9ef8b69059e606c5b182ab05b62912304c05501ca2dcc1db98572a922d6c5bc85070be752ec57743e3810e00fc0408b5927fe00fc043806f01022d641228b6527a6292c5bd80e516e618a434b87450bfe2d7c1f18b6d06aa266419b824916dd0f8e01f808700de02045ac824516ca4f4c5258b7b01ca2dcc3148055301a2d8c30385fd0bfe27e201fc08f007e01bc02a8a7f078e4f5c63a8249073a322a19cc50101b900fe301806f0bfa481c0408055149600fc5cd8b870c0e0ce41f18b970be618244118aa08c132e5c5c987370e8617f43048b808be7020401f83e300de292c55481e10c0617f4903868f0d2e1d143978b9d0e1e23ccc24921322ee098c1ca87e087c7020401f8339172601540378a4b1736180c2fe9207170e181c03e85ff084a0f8c5c085f3171218a484b981b171a0b6c54c43e3884a0f8c02a8081007e0ce45c983b700de292c5cd86030bfa481c5c38607003e01f439b85ff0222425c01a8b8d03aa2e243148af909462264b458449272a136ca288803114a2e644ea859507cd128e0b4801d10b221440d3831128290f8e040803f067201bc30185fd240e2e1c3478695094a0f8ca28803f0c0601bc2fe920701022e1c19c83e308e22e4c02a8a4b1736181c00f807d0e8a1cbc3d8878b171207544118035171a042c2518b7e8f1701541db86070f16510a3d8c4c10986020401f8b9700de292c5cd85cd16810f8e2388081172601540378a4b1736181c39b87430bfa2e041f18425172e1826299850313b50f8e0408b8100aa0edc0378a4b1736181c00f8609172e140c1f1878b913e224c1e6460981022e0402a806f003a01f42f98b89288618a44528859212e) (ReplayFast.packedGroup 6 0x40407f80f71b5d33f67058e0c99f3102c1e649f199fa017c67c4981929e27d44ca89f130b22602697ce1f1d660e9c7534ced99da3d142048f3499db104c2028f3a997f32fc043808f19d932fe66a808b1c2d32f665e8d2b00fe335265dccbf197634ba6bbc4b1095a268265dc08b010a32ea697ccdb00fe34ba65fc087011e020465f4cc7998e35d26b4ce9f07423ad268fc55d0af53476763805f1d7d346670b8e1d1b5a104c5f24cc99d4a0e8475b4cc7874235da662c45329092a9e0548413154d32e607c918680eb14e403a8cc9198a3464be28d6880eb3b142de815f107e21044218813215a32e4a2480751a3a4f3468f4075807201d46638477199532e60388cb92926347a762c10501f235726bfc5cf05d935ee2e785c31d89358604980349a3735846bd8d1b24be35fa90bc0811aa934fe90e92171a7d2d2e3248b4a957f193455f54df8b9a5b226fac41f305532f60438081197936a66f58d611bea36a490b82eca9b305840b18034a8e7173c76450c39d4e387c1d08eb897a33b046c08dc728e63b3a34cce1f1d92173c6a18e1f1b022f446fc46898d121a642354753a1c61d4c861510184ca44041d483a51c59533e77c83ab1cb552ee0418d2ea95b117ca2654a1882e00d29e1c0ad2785526e1bf87e8a9331e5c07687c30179334ea638cd2a9031df47c4546d92264672a35c083011232eaa30c00d00d9513e07f8fd7019d512669180391999511e30186870e8a46b41674cf399e60a046a25443874a38c26b6c0bb01dd332666485e10bc6367a664cd670bbe35b2663cccf198e177c6645429813e1382a02c3a91db50146028825ca807149c0795245815a4912a00cd6b17ca36da9ffc6b92f2d4ff60888554a7f3046ca4c53f79f12098a9f4c03d02452cc62058b30a7cb102c9f253e780764f961db91f0a7c711d4a70881d17154f6e7148e1b074a38d2741c2c105761d2273ec21f2c2939ee73e8e7b039e07047414e7b9cfa39ec0e28ea49cfb070c0e881cd1cf94f5e74281c11d4d382e0e281d11c15383670681c31c554f4e175974ca7a30c2403653cf8d3a159cb125291a5222f0a9e6c1d12d110c6620c863885c30c6417080fd0f114d7e7a89593229a005c9af42f78a220bda620c47918814f1e0808800a78311544d1536588f24d92795cf2b08a6113c6834f2b9e56115468853bb9a8611d47604d519aae11dc2398d50a773330c23a8d0aa0c707240e68e6a99cb102c5c14b7f96fe33948314b61862a2d8238fc5a728e90cee1b281e90d621c7c19d53b1aa3a3dba9d7c53d19394eae16085ff0efe4c0a9d4c5eb0bce4e9608c80a3290d4e760f793918bfa1b0434e4b978e8a2e5a38ec1e90e394e2e2b994f6a7131b948e3536580fe31029b1c44f0816022c25a88b311622254856946a843308649aec16d03294d4620884b6a69f07440809284a6531a54347849ea64711d4a70881d07c9427628180fd01164b0c84e889d0c920fa2990c09f083e526a859c10721654c3604c930b823a521a982c0a50e1a109c26d4fc782d6091c21186191f8e08848099460a5df02a49da52eda70a152c7c152e7817a4d328d2c78d234930b6144835b0eaa30b28c0c2c123014b5e0b981ba93ef025c01a49d9a59627644fb52d583b200d24f2c8232e2e0f723f6c5bd0fd9131e26384c1006927664ec89e4a5674acc7a14ab59bf2380c3778e0490bf29dc519885f15694b2e96589ef0b06278a965c58b0b0e275a5a2cd5520363442575c5c90b8e3cfa46fc76f05bd191632288de95d32bac5744af3802a005c15147ed8fda161c4dc4ae995d22bcc5a252c784a643dc34e52af85820a4c1b99516a54b1d8cbd54295852a065a91ec7df26a147e63a788db11c618343c38177061a0b2a188c3110ed21e225acc7a90f561ccc8fc444b8d9e07a4135838906ba1edc42e923d11fe112a1c7c6e503f20e3c0dc91ed16b257740258262a32300c48c8528b9f8e19647c4527583be07941674b338b16161c59946598cb21872938c58b0b222d0a935c1f12a2948fe05493eea453022482b5227812a504290ac08b2921484e3b185870f6947d61aa92d30e8a0a848da4c3586c630d243cc6cf10f256c449d51f1a92e114495751cf815a048a8e4c16b2b7d04ce0fc91ed071e04ca8e1c291059546fe07f808d0fe12d9e0e092a5102e01c4000800316cd463e08b9498867302b419c518780fe59b480d517383b60b2a42ec1e90d9e09ac42e820ea2db1a143e7515b80ae053a8a9c7db13a5448e27792eca2371e5436c86b70d394416023806ca1b7109c270436f8fe63d5a11cc36f2b6607cc14991bf0d82064c11c46338c663e22868c7912f2942e605293852272137a84fc09f09b5422620f84daa0ff47f42f44d9386e2364a33bc67725cd41b621a886e9d530e2c8124ceb816e57b23b8c2db23fd14263b883e10daa163c21984e50a1211ea5b6cceb08aa2db2675cced089e33aa69eceab1d5211d469e50639a06081c73a505180a6111a6c9d81d1b2540fe3cb971ca07b0dc41655033884a41fa0c8c03308be511c0c883dca04f03f4281847507ad2fae08c8bea80bb071c02e4afb810e2bea169c08705a53ffe08988f691fb1a8447e4af38b7a2bca7d8c74f2fd52c0e3b48b0290df1e6c8b9436186c221ba7c9c75530311ab63e086ac8fdb1ebc3f64f918d22)))) (q (q (ReplayFast.packedGroup 6 0x457c1ea95f523523d341ba8af303de1b043cb82352722186c3df8748842f085c03586ed0a9a088c2148553005e47442ea8e67042e086c3cb822f0dc21a7411487db2bea4614398856b185d0eee2bb89a28447085c0358217045e086c11482230a9a1f6c2f185df0b7a1e5c1bd814b07765adc3af83fb0f7e1f0c3bb877b0d3a4fcc72b8aa1087a00c40888cc914f110f62a9936d080210f476394cd01fe331a21ecd63268a38ac7258df11ca20404a6143fb87765adc3ed875f0baa178c2ef87970a7233543e38f330d3a336401880f5023a2a8453c83fb2d7218dc2488d3f0f5e2a9c68d43fb8fb616f43d793f31d8e057c41f884511a6336c238843d1b760fec5938a31108e113c7924cdba482354a53cc5d50bc6177c3d78a792d7218dc24896631a1d29e69f98a791a6a12441fe4cd98baa178c2ef85bd0aa64db48a3840127924fcc5508d5b14f23b1ca664a799ab6358c53c8ee51c9533562ea85e30bbe1ebca1d92b524824fcc69a8cd5023a332266ac55327923c8a1ddc7970c4210841ea83bb0dd24e421e9c02d0052154a10bc54d0fb6178c2ef8e4f07a6085c2148e9e87a71d7c36092bf08de0f4c30d8553046a045c6b842178a9a1f6c727875f0d821754398856b0582178c2ef85bd04021e5c0a781171fc6035c2a9936d080210849e48621042e087465f8ea50f8e1a7487f849d19aa36140af884304aa39ec3ff4cd5997e16f47e682c519b633646d686ef2896113c9498cd49d4b17547944e4f8a9a178c2ef8e4f08de108474fd77d0aa5399e214866d1cc300bc2a94e4f8a9a393c2ea87390ad61f6c6174e4f8a9a178c3cb8e4e9a1f4acc6878d349caf0474af4947c9c9f0dec675814e9c8756e4a734db3822235b26c4ce43219d35fe12182492c6e532a6b3c22521bd2a866bf8d891cce072c7524a799542393c6b38e571b66141c53c4e598c021a546d84da383c627da115c22b042e05ac8fd4d9da7464ca2695ce9f2885348e7588edb07523a92687c6ef1a5533360438d0e998b33346d18d23198a3672718ce130dde38c2670c68b233d0b167308ce11cb20b1472850a98d0a5d0a56ac64d0c922b52852d1490c6d356e6d48d5a9f7b106c1fe4f41842e4632799c111293134d66f88e591a6a497c7304f29a56a1ba47a6974e9e471bb43328f07a7e633225cdcb9b196a2fb492f8cac9dcb113c72894311be118de3cb96372d723ef431b4e818d8e11aa43fc1e910fd39ce350874f265e4cda737c6e904b9127e815849e9c0f1ba48904def872247da6e4cdc91da60b74740422d845a53d26f5c68b2cfd363e20784091e45360e6f58ee1073a3b526b4d3451ad20eac1d18ee096df2dbc6f78d8f055639ca6b8c14f044605426b3ce071acd331e6c18cc696df37bc15482a71ae12d4e5a990a506be5fa2072cee501ca2dbc7374ee586d22d4a736c6a3267e382a5a9c6490c9a2d4a703ce250556381a507c0ff141d382e3aa95249bdf39b46c382ad1da936de00794ba858b36dc22982c4997f32fca7d4ded8caa2c9c79984031e5137ae1d083a71e0d35be0e681c71add356e7058d5b01f635926e9cd771351332666483a307563b92337c4290cde451401790a89aa737ac6a94db187f65ed2162c507058936166d88d849aff36246bf4db181f204146e186ef1ba533666f68cd91c9249146d84cdbafba37bc66d92451b65354ea4293f307fa354c7a08f3308f2501265fc08d197d53ee65f80910112336aa76c44729cf0044b0e434b8b9e170c7a042f587563bd2151c34b0e9105ce0b982f50545532e24e841b290942a620d90a8964f101459354bb802604daa49c68d2fc1361607c81051b9935e6062900a9aeb35ac6bc8d751b094acebee8e251bde3aae2ae831d12cd380604780f929d6532a6ddce011b763d026d6cdad0dde36da6ddc55d0b3535aea828dba9a3334646b14aa787562a9c6b58d869d3f3aac76a83a91d3d3eee4a389b912c209ac18e96069bd7501425589ac9a5737ac695925f1c3534667dd8fcd1a324acaa21ce1728863892a42c6e70942127421e83fa9f63023c0af8843108a1ffc5188b26935b26b44d58fb1134950164e189bf12c254ac4de4ec7811a023c7634d3f811a34faa00d2b50dd23d348904d639ac6359a77bcef71a7d3b1604780811a91360e1d583a31b0536ee6dd80ce9b5303fc7624d1b9af6346c5328da8a6ef1f6c1c183458f2e1f0c1a287489def0244a5d4d89839e071c0e68d891cdd39a61d58ef69be71ffc405845528ce001489f4d7f9b1235fa6c6d537003136260de93771cf535fe0e481d11cd135d61d28d8c9ad73ba46e68ef7081e073c5f24d639ac61bbc6b54d19894e50043778d18954f35d4705944b011e35fc0a18aa70dde5012553cdc31cce2a9c7524d759aea1bbc6c44d7fa896023c7058df30dde35fc6e94df3811e399c7528df30396104c507544b9c221bbc7154eab874e0eac7554eb1ac8e0e9c7585449825a00629e6c2ab0ee14ace7dd8be51b65487642581829b7b075401a4dbb9b7a36ec1568dc89ae735cc6c481cb1add35ce0e481d11ae536f615482ab1b792ec604a8bb0a42f478c6fc405180a204da575caeb25652e0e22894971706202c3278895079d47c608081031dfd3afe045807f1aa93ade3739624957f2afc5a54eb58072512a70ec08f242d383620591f09c17) (q (ReplayFast.packedGroup 6 0x45c2a983d30a7201d42aa854d0b4e4524214842102960a0c10e96712ae60dec3af8d0f26ea501479589ac9a1f47cc1c14b6d9542045ca53854d00ea336c89e8aa12b92175c2de86ed0aaa2ad41fd96b72436052c5b64cdb8a9a33162d08c2e96db323c0c68d8529ba3314a678b6c998b3cac2e794dc991f33c468b86ef1a212cee2e794cc858b0b146c04aa18dda2a842a683fb0bae2cea467c08f29d6113c467857e9677053c6b8979a954315342d08c2f0a9a175c2d385bd07a60fec376855500ea44f4b5b91d1156a06340a796fd2ae649047f5819d00da34fc008800d28f6579c6f68da9299a29946b946c98bae4a3a2aac4250ba613868c88554858b369c3778d9e857b36e47cc8e2d1c1e4f34704422b884a1382111d0590245084ea678ec8831b3e7470f407580ea045c1628075022e084c37386ed044602d40a0818d26da127424d804b087e40e409b418d857a169c3f4407580ea177c2a6407587a60af41118aa104261b9c03a87970dda1fa41fd85e3050608ac7218c8f00963d3472b8cc50f86095412986c921f6336c0c646c9886a443cbe197b328ae3f9c7d9418d991e012c721879721f60e0ca9982cf167658c4ada818d0d912cee37397ad18b6030cbe18b3a998b3d3472186e7256a421cbd981370936004c34d81bb2ab1323e373879726d6128487294cb0d161a543bb90fb19b65892115c07507a61bb41098aa104460fec14182bd0fd2178ca2086e70f2e4d6472b91c1072640e40fc95591e521cac3bb8e670376050c00b822b197e58cc3118f071a312cee3cb87491f2a3962111cb3b057a2a8429c8222967740ec550c213068b169c2a642c5884a2cea15ec7db0a9908ae23792bf086a108464783b90935084e03a85390a9a0fec1e98213022e00d48a487db139e25244e9874d2ba1084e2a683fb07a6084c088803508421f6c2f185df298201d4a2080ed01e2476c00680bf045601b40a88af319520e0a115c213288215342f1814e84270f4c10991130a9a08ac03a86430fb60d12115c213298208acb5c9149256a0fdcadc839329cd08aea60822b04260af403a854d07a643e47de86ed07f60a0c2f185df29820b121e0c6bf0c3e599c10c8462858b050c3ed879728021f1c5508d2b1a461bbc4da894913a60dac69e42bd9f7a01d42a683d30dda0fec14185e30bbe16f4a608cbf02ae0f047f5811d057a0a9416080350842188c9f982c5198a16f4a2743c18a9a178c03a83d30dda0fec141821329820f0266dc2c107050f061e087c328010f060ab87db0f2e50043e3834707063d341608b2700a1084e2a6853904261ddc66d42138a9a178c3ed814f02a201d41098643068b26d44a489d30da21d349a442138a9a53043ed807507a6177c3cb853919b617fcb5c9149256a0fdc0088015002e0f0403697670ebe1d249bb83450522084a66dc7db136a274c4e387bf139d33661358948842f03ec10b405180a209740fb95be954343bc77b8aa11a32118c1a68c3880a3097402886970181335699a8af299a73bdc68c443b88de004421d9182999b02dc15d81970e92005c27b4b9b809e15c2593cf8925ae0b3a57dcafb29b52bce343869508c92a9e1cf8e12852b0a541664aa19c6238da14ac29505912a56b5c90a5229a524a53dc7450e8635e253cd533059926ee32489991656287c54a493581665da23dfc74d227501d603a854d0fb6530429c9039044508ae7a68e56844b35dc6e984ab1375085e16d8b6680eb1ebc37680750c0217fc2fe86952f66399c10b82250456177cbda93f3028649045cd422b8dda01d411285ff1cce085c8bb86950e8601ac53d42258dda01d42ff8e67042e17548bb806b028641ac57b421780ea53042ff86012f6601542fe82170b7a177c9f98cb516f632b4652847326c5085e03a868f0e6e53043eb85ff0c025ecc8bb93350d2a1d0c34386ed1efa4aa41bd8569126a09247bd980108d22bda03ac2170282050c2a682170baa177c37680750d8e3a04b11846f084208941158e670eee4ad431bc2431f2108ae2a685d50a72177c10b807508de10841128f4d043a3a0421b83d90fb64b3439591c1042508962378e81086e0f6436392bf0f2e08d430d818b202603043e18f2880eb153410b87db0baa1bb429c80751cce4ad41a382239e9a084e4e9897b143e263a03ac54d0baa01d4109963704864ad2109c54d0baa085c1ba83fb06f63fac03a821d1e9a36cc112879704261ba434e843d1c8659c42f18d5b0bbe16f410093f32f6637b41628223011e3332111d4cd02be35cc42090ad05da334c6f040758a9a0fec1bd8feb06ea085c3ed85d50bc6177c2de8cbf044601d41158e432ce21d7c3df94411ab6346455086368f7f1b84b5c9637256a51ec12a84a08c6f18dc37397c31b6118de7de8a78845701d43cb86e91e8101d61bd83d30d161a6c03a93c9272d01d610b854d0bc6177c65f82231bd6510434d868b0f2e34643df91492d7258dc31b84910456029c2f185df197e175403a85bd28151efe2a685df0bc632fc111821706ea37aca208d191ab617542de87bf087e47247de8e7b14f337b4a6647bf997e34646ad80530d361a2c2de879729da3d347c487bf1cf639bc24b815f1f6221147348d1c8f7f16f43cb8f891cf639bc24b8fb11b1e533221ec4212be90fee0198e60844715342ea84212d6e) (ReplayFast.packedGroup 6 0x40ac9358bd1135a1bbc31b49ad9e321b261d28f0489a3087404d813b2d8216f42f0807500d245743768e6709670874920807500d245747de82c50c362ad40558bd109661bbc0e68f04896733b46b1861b09a212cc400424f9e32353c71c8d951bb23c5c786824f0102310232ad70b0a9918de5a98f108c3733b46aa8f351bc63d0c7648083188113466a895f307c702140488d42868b3df404f85ec843b0874088834507c5087610e86370dda01d4034915d07c6399c2a683fb07a617b414190551226442c11f86c71f560924a5b872b08ae599c224915d0dda4fcc7328d591a2e02045ec421d8c6e1bb403a806922ba0f8c733854d07f6053c8ae85bd0bda12f426891130c365ddcbb880f520aa244c7d5873922c636dc4d68e7b043a53349b491870caa345a31bc3e3023651bc6c743e38c6e0f8c03a806922ba1bb436488a928ea1b9c3958739158610949568f6f0492055c0a783471c865ecc252868b0f4a30ba561c24929952a26376854d0bda26ee212962c8c6f1bb431b84e107c601d4034915d0a721b2445494750ef6399cbbb8157029e0d1c4dd8a89227a4fca560c64d12a126ee4dd8a899e0a441c76844e1884a1382364c6ed0c6e10941e984da8c6f01d41f1844180d217b42a643e380ea01a48ae85390dda046ca3783fb1cce154c9b6842107c65ebc82a891322160924ab9919d1afe18dc7958d5115862a7450f8a8887c7046c2a9936d0dda01d4034915d1cce0fec8ca946f058a2b04a3a86e729960f8cbe1919d28fa110421f905504aa39ec36480a7015202ac09b8daa958301d4a3786ed00d2457473382c502360f4c9b683fb1582544403d8913156a003c8ce947d015626b473d86c8958351bc03a86ed00d2457473391950236154c210936d0b7a2b0465ec91324012b0664786371e5635449b18ac10c923cc2364cc8f058a33b43648cbb8112022c76446c997ca4f1c6ea40e581ca4382337c09909b518de6768de31a22367c79a8f4326ca355230dcd5319790aee37684d7044a3b22127c40f08123c9a034c069049e04fc15d824f08c7045c1a2c5532ac2186a15ec42508dd0aee1278069016a045c06b80750282475466d416f8576077c0b7424f857a093c1a29240849f1bb403a80690cde10a436482bd28a616043cb854d07f60f4ca548e670b7a16842d385d32472474482786e10eee050c31b84490d7e01ac1418cbb049e11947df8d2b1ab6118c7eb8d6b1aea36046cc8d6f28b9118e7cc8db91ca6307c726424f88c64534127864099771afc93786172926119406093cf078642043a446378dda19bc73387770dc201d482783fb23a215342d383d300d20af43cb90f91976085431b9390997719bca548069057a01d40a184290d922a8262dd35d0d392686a9982d08cdf0af4376866f07f65e6c034854d0ba6175c2de945300ea2682337c66f00d60af2337c069057a011433783d300d92686695818d058a0bb469e466f80ea15342d08555aae630ba15ec069057a15342d38cd4857b155403480750dda0af42148e670d92413c0ab834711f2399c3bb86e10bfe1e5c2378a950cde26842d3914c952b11bc35f86152d4e589215ec2bd11f3174c2a642bd80ea155422482bd11f215342de846f0b4e4534b5c8cbb19da4fcc7a28d171ab223cc79d48f98d92186e210846e857b1554224806928a6160403a86bf0a9a0fec1e985bd0b42169c2eb85d3152a055c95f929908de11ac7a784210aa6047447c87cb068e316c6db861b057a26b648981ba857b33b407a8cbb0dda26b415e828302be080441f8841108a204c85688a3168a47149dc84b491f31bb43e889130e564fdc47c49ad831a39ec69f455580d21bb4662854d0b42169ca73947b19b659342aa89a1885245122aac0690dda15542a685a10b4e3314a738cdb2c9a01d4a3d85392d7258cc79589ad134133162a685d702ae0de46624cd587a6444a666cce308a6396a151c7cb05452d9e040808719851f362b295d2843b387c69b8da91b722d9c70742058dd21f42034c21d0a9a16842d385d300d2045c6bc87cb0f9a529c08b80750f2e1bb41fd83d326da451c2a98cd5084211bc0a5806b200e0a0c6d8875f27e633ac66682049b631afc31091af032a004caf642059da23c6473c82051e7536b604e806b050534fe6768d3f1c3a53326d4ce2d1b720b6c7074d798a9a01a408b85d30bae169c10e8d792482363ea55846e9af31bb403a904f1cce572408b85bd0aa61084b0187d10e5644e46b8d3f31ab2381473290b51bd101a603a821d0a9a16f42eb85d31af2169c92083fb0dda01acbcd80690b02363c6d48111006a10a46b84da98dda01ac2de924107f65e6c03a8d712952356c66c8f971bf22b8c6a14d71956a063416280ff15c635546b88d429b1f01d410e854d1af2169c92083fb0dda01acbcd904f1226381a231d33508c5361623786c3227a11ac21b83d89af315342eb814e9ae31bbc6ac4d6381ee04046ea4d359a6a3b426a9c08d28d508de36382369a7f03e40828dd49a7b37a46e386ef1bc534d673f86291d8134be34295889a5734fc77b4d1d85ba0b6c7734d1b9bb6370416b8dd4843b01d410e854d07a616842eb815102a6045c6878c2e9a33087cb384d0fadfa55cca3080d69817070c7444205840a302a5b6c7cd0d392a868808d2e843b1bb45b683fb1542))) (q (ReplayFast.packedGroup 6 0x210441590ad24b203720c6c0ad276905cec1f984c808f05cc02385fd0bfe1bb49f9974882e7084c28b811104be011c8cb956d02e6063212fc213043304445404213a32e0aec32182f704be0864023956d023a084c4e58225096243144d8978313650aee17b825f0432011c0c68d3d01f213e4a328af70ab213b47b882bb156a15bc41d8225009e00f46aa42bb9a7a050416282bb16220894a6782a52d650bde12f8219008e1bb489e88e7008e0dfcb59866f0286052c66d869884bf465c376804705ee0d2c214821928ca55b4473802f022e19b43be83c10d7e4a6495f8689029e588454a9113068e097a1a5d13d11cd0bde10c804705ee0d2c1e0c14325c2338a1a5c0471a7a06342248cbf08de10842ab8117023a0b1407c84f9139605cc57794730a2627c217bc18d06fe5acc4e5947307565d7a10cc2190dda600c17acf7119c5086621280470dda13e41c0837f227a5acc10c91973006155c8e9802f022e06749f9822916a5086633291d1250e07648114173915201462e189ca808f011c376949b2d665194b6085ff0dda17f433293f33025011e37680470f3213b47b8949b0fce1de4a8797070b5651943488125009e2b0c0958131207e05cc0284047a32e011c10c86ed0fce523ca4d89cb2d6626d42568d68808f1bb43f3949b04321f243e38ac30fd21e8c17b8797070251943bc8ceb06f258940a79105008e5acc37689cb05ea10a4ab688e7005e596c3368aab1f760d2c8818f63036a2cf21a5c4ad0ef240fc29b914f2a9618dc2c289c885eb0e04a328ceb06f258940a7910507820bd217bc7790f2e044417b42f593965acca328ccd08ca10d40278cd3069635ec37782f4878344e48d083c084331bb4212949b0fce1e5c3bc8557300600bc08b811b2322523c2d786e7086a0e1456187e906f20e043d19625258e1a740a797ed04324e6c1fa92490c46273c4b1898f129219144e642f7817a0bdc07547ed97b65bac3f689c499cb022c67241358e8e04d2479c40511e529163b28a449aeb022ca634d718f225a923a9c6a90ea50ce6083833888971a9422546f18d461bc25cfc593173d35be0df924e9ad70d7cbe544a19b3a12826b1c77b1bdd355e2ff911a9aa706fcaa84b9d8bbe2e726a8c7592331351607e93789a7f4254bd34ae58dbe2b92512c087144923ce04588f29a571e64b304d198efa57aa686c6c72a5133de34d957899c7272c4e4857513a52da62e1948a96a739ac5a98b691d4d0bd62e182f51af5336e1c0922c99ab045cb71846e999b57ec9b984ef0a6d33168af949d0a6d3106b1f8b1e97b31a14346825c97a33ae46e382d91d4d2e565ca90c296a7371c5888d809693127486c84a18d2a1a3c2504ae788360fe2561c7a10fd10d263cd834893e320b441890ad04de09ac1d591c513e12066418881920352a2601e91ce94cf333469b924719c529962e7912c8d33063455a8d2b0d320b14a6785cf14c92986b31804f0ad919be3378a539e5626b623789a2928f022c57348e196662d22454cf431e963b3a337d13d08423614b5b465591c2183231bcef51d26366c73b93cd1bbd187e7fe90030de5186e67b845308aa3ba212dc6850d1a096a181d361229e0c0a304d44b1c49142613b827500691386042807f1a1912ce09885b488c70e841ce8d448883076c1274345a5ca1bd214ac6a10d4e2542127c295033908a68838f0480eb338c22a8e4c80db052c550406980ea01a403681170a9a5dc403681450452118c03642298a9a01a403a806d022e5dc4036807500d204e40a3821d185e15ac2b68739208d08763d487ab0e5645b2072c4250cdd031605185e1300101b603a946d018a01d403482290caa08a4034807511521ce4bd8872b043a039404e806d028643e48ec8c2e80db0394034807504520314376824f00da17b2127c4e10c6d08a610e80e5018a01d40348229068a093c2f643458452087407286ed255236b2127c45908c2442c11f94b6845301d403480e5018a2a22072c0c500ea01a40728655043a0314072824f00d201d445487392f621cac03681430f5230ba036c06900ea22a439b86e728ea087406283450f2e01b40218609258d01b60348075115203140a886ed09c216f4212872b0dce08741a2915d217a01b430482291cce187c6b8424f80d201d445487392f6245742f694cb245a55cc57b40e580ea01a410e80c522ba14e43768fbd01ca399c22084a708be01ac92084b30286401c1279055187112ce8ae935b096609ac5e844b39296254c4a385091299110603a844081cb01d4034821d018a0d1437680e5084a136a072c21d248201d4034915d1f7a031437685ed254e089430d82c4818b087437680c500d603941fd97ae81cb087404d811b018a5b042f0807500d203941fd855328fa10843bd96030f9d0396062821d01365b042f085bd023604ec03a806922ba1bb473384b326da2ff2062c075018a0fec489947c818b087404d96c10bc201d403480c501ca18de8ae8ac328e90396376807500d2046c10e809b02925b0409d80c52ad217848ae8fbd25420fec73385532f36108482a89132ae634647d584d10e7215ac16480e514ce294c2bb8a6089a3354479c8d56818b046c9b6821d029201a403a84d111521cec1668739013604ec062872b0f525b042f0915d299648b4a3a82550dce4154376849b1cce) (q (ReplayFast.packedGroup 6 0x1c6c2b08a2926fe416c58d82c114da322458b471b8ac24dfc35b905b163e1d8c8c0874b0f1e2c2c5808a6d162e28a427283670bea1c6ca898a908ac34dfcaf7920324fa1b140f9873302425cb48b78b1f0ec60e145858b0114da2c5c272867b0b220c7448b87b9225624dc58c90170ac2355a1cdc39b2bde49f43a58b1f0ec62c2c5578b0114da13941c488fa847f45fc2d8823d047e0e6e9bf905b163e0b045578a6d162e2d74514423fabde49f4362872b0e625cb414e8c40847b16c411e8727047e5cb436186c50d1a1a2c342937f0f2a16d458a86fd0736289c957812d259627e449985cd119108fe2d887270d6e1eac96585b5047e2f9c72e4a2790464b6a499ce5d07520e9c37e8ecb30923bea464c5bf1c924f0466f439ba3220e6c0a981570252035a1cdc9f9285200341cd4727a2fe08f22b3c28906b61c9a11ec23d0ace16d43f388e08acf16c411e972d0d861b1434686850f2a416c3f387310582284c4649191025e04ac06b89f902ad0e6e016803101ae43ea11ec9c7047a16d496585b10d6e1eac11f853d1cb908fe5f38f1307522ef437e423d93aa16c44e3905b0e62232435b874b0e661cac3ca893317ce162c3b68e331cba16e42b386dd0d3a08fc1c2839b12ea08f4846423f8f7238f449c823f11c638641d287889267162c3b686b70f56416c3a587310e562f9c51397550b7212fc4998af4944f2f9c2c5876d119224cc57a870f163a2ab4789809f144e43e2499c3a7073a4fec3c448c98ade15ac21f85b88b6316c44e547e58d461b3c49945b18b6245fc46487e516a630e446487e511c216e42d8879913a62d4c1af8579252a2a7a59bc99d06b625c2599c6d315d31ac449948c99192272a19dd043126e3d9c3fa833a919316c48bf8ae88dfb232437e4b1596f22c52574c7e315d230e45a94b1d8b9a5c3a57ac5cd0b9e3c3a574c5b10f322ba436f827903de472caca927f13b249048e4825c95d316c4513c799144d2ab63cc812b058e055a513d7510b710e66513839b07323842513ce23074a3852509d7f11cbe172c72d46fd8dfa303472e49d98f3240b2470cb75167d23262df85c30b82395237ec5cd0b9e3cf22d8c6fd0b621f945a245b195ee276455686fd0fc62fec2d88f168dfb1bf455688c90fca284c4708af708921e6c100903700d61b1c0a984b3025a27645e98e631e8e34545b38107277e4712509c6fd1639232657b88c92d9a23861b592dc91931bf457b8b3716a21db49388b4309ca2ab44648a13166646f457a48c9a45601ac57a8153024210cc464957e8f7b10cc46487bc8dfb2ab437e8b530fca23845998af691c32ba42d88b148dfb2ab447086fd16ea2cfc2ba836b15ee12cc0a9806b144d1bf657b88e106d20dac3f28575155a289c37e8a6a977b1c3c76546fda06e1bf468648e1977a23843f285b5167d2ef63f188e1155a2cfc2d88bfb15ed2cfe9588e628ac310b42b04b338d7241b2470cb3311c22cfa5bcc5bf0b8638ca58ace350b9a3c4a470c58311c12ab659e8aad16121f8c58a8b758b7e170c72f4b158fc614f42da8f46955b2cf443dc575155a15d458a857515fe0d7c2c5887a96a73c545a5c5cd1c712d26040966d243121ee1c4904310f624dc0908f670fea054c19d8af700d64b72571cae31a9d2cf659e87e3168b27642da8f16967b5bec4ca4b2f81622cba59cc68b0d221c5a578c055078e308c61d8bbd308e5052561d79d16912afe02a8455089e2dd203bc68f0d0e01dc3884aab80aa0f1c035806e952b1d8c1c482892c023d72533c29914ce0c12026c0990099299e08e832b27964f247d68b7893f3027c9e849f19b6e539c05d8d8c93631ac40f487f884b31b7425241ad84b21b7c0da81ad2241260621484250e31239e0d6825c857b108415e48a980aa103c2018ca48fa71b4cbe847c7848605d23a0c431065909f613d827c893309fc84d44658dba586424d42f5935e12a44e04047808e0bd48bb898085eb011c34a868705ea01541e384650bfa17fc37684990fd25d248628abf195d12662fe85ff0dda1f9465787d32e9111ae027824c808f126402386ed07021a6221bc43708d5188e1c4895c8a2b53dc926901a8933011c47388a90dda188ca4787e50f8e145424c8493048a145c4c083751ace1d04648830b12e9260602386ed0d31239e31187c70b52144c17a88e68f8f188c454948f0dda1f9402387c705ea1a22454c0470c460bd445485130b520924473cc2b15ed22a617a8623008e1bac124936b24f22bda3e9cb4b09622b52337c63b13f1188e37687e90fa619bc17a84ed0ab2011c3e384f9044a396c45485171bc603e43118097222a013c2b746239bc635548008e030286050431148a9808e1f1c344c68913951f4e57b866f808e1f1c17a86ed09f2338c27696e108724b8cbb2917d0ade1f9428b85130706050c88a814113b65a9c35f89810c46173c33747c7823623da34cc66728ca41cc2ab4437886e5942344c6891cb6170c7a146898b82173c731466f9cb6450c53346378ef21f4a17ac6ed008e10949c192ad086a0bd431b85568c8b08fc125869c8c6f566433342f58dda011c21282f52705188e6cf8b4515e2378a2f9c4050be5161620293228457026411543c1876e100c1f3434b96724bba1a3c5c902bd0bde8159436857722741f3425f95de2f144184213907e) (ReplayFast.packedGroup 6 0x1a1c2ff8a0f02963f8c55f82351b262b445658acd153e1d943a6958d0fa5283e50c805517562ea40138801141e226c00498370792034455f462b961618ac61d85d9099e1a543a18569185d2bfe2fe85ff27892b1622784ba942b13e4859462b961616f402a87370e8617f42ff866515fe18ac2ec8a1501be010427c8531021631f42638c07196206f401f840d020e31e250acb0b0c56176457f85bd00aa0f1c34a85fd0d0e18045628f811556019409f814b2016034c50a4ac58bfe17f43328c7d0a5918ae2ff85fd0cca01541e38af3158a0f7c63e8c07195a113c5688acb159a2b3c3a686a90eca1b3431588eb11da1fd4481879f07525822562c0550bfe17f433285bd18fa301c6588cad194a2b14083844f076e13e49b84ac580aa0f1c9ea8af30bfe301c6568ca5007e113c1db8acd158a0f241f088931162338257fc5ff0bfa199458585bd00aa2edc6578c7d196230ec2ec8cb515fe329429683b709fe11249b84aff80aa103401f80df09f250aa296ccb50d2a1d0c2b48cb10e6e14b465284ff158a2bfc2bb8b08987701541e38af3302a30ba585d8150be2327c2678c2e8e8327542ff8a37155e2b245858a290e822c62578c055181232dc61d8af1007e2eac207884b309d309e7a6832a984b0294212909697e72fcc61281cd184d32be63e8c06993f31f4ba44c81807e533263ec5fd0bfe4fcc2fe85ff2f7531e69bc8cb0987b113c6574c138bfa29bc02a8c130c0e32025fac0550806102c64f4ba397464b445ff4bab81fe04145d54bf38386070461e4be38b9a32c25e5c52701e1286601f8c0101222fca50ac6970e8a0d5402a8fe3141631e45f18bcb18fa10349e14a0b9416286450a4add97ea2b746014bb7976e4fd26e9c1df05952fd6084810717e9346e6e98978978f153411e4bbf8d6e4cc2381c1d9060d1be637c8bf501f62efa37cc0f9020a2f1a17ac77b1fa1089617a822485bb1be438142d99a360b6416e4dd3931a02c44e24dcf8dae26fa17ec39705fa5de26e4c7991f51333666693d69b7f16dc97085b896db1e6c1a68b6c9b7714f44be4db98ed21d8c4c44905920a5c6a68ec0a31f452c767468d1d1bb52c6e78a85cb1e2127ceb4387a491cf2c7458d88e71c4d089611289f2808f011c0344db7928625646dac0b1128136c67dc83f89b5b094c5f84dab9366262c05889769413261450480b1133536a63b1920b0f1136366c68f3e9b3b071402f4d91abc600ccb164d8f8b8a3be216ec2dd1d090b5e16b8dc91bae0b6c7434d8d8dde3d22346c68d21a535fe203840d1e4d302e0e88c0a9af710442098efc85af372416c82d71b7d35e60b896aa88b7116cb084d77876e100ca1e83e69abb04240808d909aaf04541974d558a5e14c43be83f8845f086c117869c9a6f1cac3988530947f0c7451f4d318a324362670c4b50822338258ec1071639338620584131e591f1eab487c698b745dc62d4a3f862a28fa62dc1f30d8a42a4670869c94830c545204a9d9c5216fc7134a43a622077c35f8c5a8eaf1d8c18e828907124c9c946437786ee290a188c7510621195635086548e471d5c18e856086170c74391430586160c149e48fac948756641a7902a93cb1aecb13462f863a0c54521447d8daa0f8445588ef08fa5d1c31748e9886610c454e486b8242587a3bac6b70fbe1e92393c64d1ce513f64749664885b4c2437a8057085a5dfa275c24303c658da274c1f70e4d0d061c38340877f57fc4f243418e9a0a341a08a1e86df1b940da864086831dd486a84fd10ea2c0a0f6c3bf20a107ae32487650bee1e4c3a8831d05125eac69595d9123213a42758f6710d60d0415781ed03d60dba695c75126312bf63a88afc9a2b3c546ec85011e2d33ae36c877f0cba54f420c950699b71d548d247bb8dbe09e4ae7433d87120cf43dd4c37986e3c221d3c3a727b5085e041821699a71a2c3488710874f0e9c76c83ab1d5d2c062df8b00999b070c0e68e7e99672d9c03f8d3682db05b46514c91839a020c9e34c4193a2263c4a4962b12f52cde9a5856e8f9b464497840c381861f32575c943070e25020cac1dd03292a9e59b835f06d2257217acd7705e9198e3318aeb154d198e5758e5e8cc3198c33080349857107c8af4c23883e57d2606cfad28ad2fe602181b300312ef635b87aa970f108c96a4b7981fa040c0848d5c96eb0a44166475b8eb6274a5aed4bf0022535a1d3c3a9074e3a8a5a9c0a50e1a436a349c68d0d261c52553ce630b8a396a1ccc3991c5e2a9c7104b51af6e3acc1ce8eb8968b2a249a99218968702a485f4b3f87ba0f6c01994228ff31d5414487f8888308842204b3d843e110258ec0fd16392c7e9bf927d170d2c760848dae9637041407c8dce96033b2c2e68e1a944f537c5138e1695eb10e421f84d6955b42e426b4a918dd64e72513c5cb1c310e364c2838d133521ee43d85cb0b9a38ea4fcc2c1260524ce499808d01023502499ce19010634c247dc09f21f1239e07d8db491931b7c695487b9e36173c71e4727836a097238dc1f711cd15863b192e90f0d0e6e3a78786847b08f4c0e8561073608f439786870f5a2cf22d8caab15ed0e6e11e981d047a1cbc34387ad0ac216c41cd887b2c3516c611e8aab047a1cbc34387ad15ee1586c0a823c873731e42e68bf8847f32cc2e68c08847b16c411e823f0736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fe3b482e0846b101484e419b8f3647d20bcc0ff176905ce20e8c4881bf0214813406f884a34fa032c75b139501560ac8d22808f1ac438e403f807e01541e386950d0e1cbc032806f0236037c02381730f5a605c09e846d28ca468c2ab823529ca5fdc2008cad16f632949f38bec82e700fc037811b00ca2a0461d404780de019401f8055078e1a1c397817315e630ec3d6983f302e1f9c55f8047159d05ce01f806f0236019454040df807e01bc08d80652ad901be032803f00aa0f1c34a85fd0d0e180c397981502f2037c11f817300de45dc3d6983f24f60de4c0b971b0e1e066c23682350e8232c46108c4b16f610342a28089038e37ca037c23f02f2037cc0a8065007e01541e386950bfa1a1c2ff860115ee4494224806f27fe04ec6d8827d064248d213ec05519622eec5f68ca5020650c20b9c06500aa0f1c579823502e508fe032803f00aa0f1c34a868718fa05cc11f981708da1f3211fcc9f00ca1fa20b9c17901be32c4c0a806500aa0f1c5798cad15ee172c0b94179b02a019401f8055078e0ffa06fc5ff0bfa199401f815900aa0f1c34a86870e5e037c3d6983f24f60de4c0b971b06b228d42368abf13aa29543ab8a9e81bf6054032803f00aa0f1c3a285fd0c062bdc2d88af300de0a7cc2181491916303c5368a7501a315d45354077821a4bc2032c03f00aa1a3c343807700ca034406f8077007e01540bc8afe81bf190c01f81610e8a17f42ff8603028a052463e982f240e322c8328c0f14e2191c53740d180ee015411f80d127822dea068c055047e32c420680770b7a00fcc0b814517760344426844f09f232b406f85db0a5908fe03b98150bfa17fc39786650eea30ba0bcc455157e17945be40d180ee1cdc3a187450bfa17fc5668acb15a21d943a7952b14aa32346c9830d153e2b6c3c34077807e01541e38af30bca133c64f40658bc617840328711187a09f2032c5ff0bfa199401f85e30bc210a403b404185761fc201fc04100aa0f1c2fe86870c0603440bc8af3084a2aac9ee803f2346155cc1991ad023a301ca2393b7271e29ba01fc17900aa0f1c0328aab01a22bcc212806f0892010434386030e5e00fc8d185570c8646b408e8111288e29eca9381430f5a303c5058c12807f00fc02a91a30aae60cc0888bbb17aa561460f8cb5274632920bcc04102f208d62fe85ff046905e606880410a9a51948d19833180e05e465684252f12155c7b8811d15ee60fc5ce939882f3015422785cf1591034602a83c7047e01bc22480410bfe17f40bc9235273e034434386030c021cbc63e84cd27fe0fe419691770f5a49ec032814b0336402c5db80a7089a00fc2e68ca114565172226cba300a90cb602085ff0bfa05e491a9815224a0c8632390a1164908fe02085ff0bfa05e411ad23515fe15ccc0a8b0d0c8e2c3a0bcc0d1008201542fe8c07196200fc5f1840d020e2c5cc0a81730b624b74a6685fd0c0606f40bc8197184105ce2ff8b190eca17f458b868722ee49ec51492f714d903460208055078e17f42ff86010cca03442248af3099a4ffc51a8a4b308661741fc823f15ba2fcc58c8adf194e0edca2e83e1007e4dc460140d18082034451a817281a3010402a939f15921134c2685ff16322b242fe86650d0e1cbc8bb87ad2e3628a41bc8a3713aa0cb455740418b7a17f42ff872f008260fc3ba866501a217642ef8c7d00aa301c658803f081a08d450a80de846b0154658840d007e32d465284ff21650346020983f0e5e1dd42de80d10baa31f42ff85fd0cca01541e393d515e61a3c34a8c07195a00fc11a84710936305c34b42358bfe18045738055089e17fc2fe86650941034602a83c715e60104c1f87db13aa17fc2fe872f0eea19943ce85bd0bd2160463e8c07196232b4083844f119e2b3c565874f06424892020c62b01a2177c604823501a218ac30384c5008222a42ef86870d1e1c4c61285bd0df242ec0de8c63020a320237cc7370e8a045c08893df16b6616c57846078bbe327a13ec6072e9108d606885ff0bfa199431585df308a3132068c62b0b7a1a3c34385ff0c0208d406897b30836305c1fc854b0df209f460346f988e21a3c343869704fb31f413e87148d2f01541e393d5195a2f5422796688c0f17fc2fe8ad515ae191c56c44a180aa17f42ff84a115aa329465a83b728d25a341e440d18d2a1a3c34b849b0e8615a42f6823500aa18ac39b85fd0d0e17fc30186f918fa1f7438a89d50fa62afc227809d240e32ac60d86071166152c2a485371b7a03446198b4717d122ce5768b0c8fa708d434b8055078e2bcc57f86f98d2a1a3c24d8055078e2bcc6568ca5196a113c2398aba8d2f08d434786870c5617543888c9e894301542fe85ff089e2b1456b8ad91166191c44a92b7194908d602a83c715e618ac2de868f0d2a1d0c2fe86870bfe611433284290e2e286437687dd28b248e42ea89d5037a15a411a8c01180a102c2278ac51166223c3ff86f9182e126c5ff83b708e653c42c88abc846b18ac34785ff0bfa199434398450e2e10a491c81df0fba2754a2c8055078e2bcc29c823507be305cbf384a1301e483c9168abf0bfa17fc5658acd0da6291211ac62b085248e40ef81bd005e1a3c2ff85fd0cca1a1cc2287170fba27542ea945917ea1d0c39b85530a6e603c02a83c715e61cdc3a186970bfa) (ReplayFast.packedGroup 6 0x23da11ac375206e07cc483818b00d611a406b9425006211bc9c180df8e1e55cc671406187a2003c0f9837525a611a43638acd0c0e1d5c81b879b13b60d3c483816b0316005c8bf806b0892037cb078fe301ae0454a1295ed08de133cb22803100c20fdc8d390f480c303d42de8201072608d42ec852f136e0ca41ff8061215a21040af8cfd1b110ffe043807f1a650ca66608cdf1a0a339c6848081170a517211ac5bd040217ac2dd84f9046a341c68b8ce91a1618a46bb423587fe0184856884102be447206fc37503e6241c1e88acd0eae0d3c36392d3001e40dc3cd89db02d6005c0ed917f00d6058409c94d91f0e11bc931839306ea5b340b1816106ea07cc483903703b601ac23794a1057a10042de844908d20804a89832901d608d4aaf9573183a17744db8b0111e603dc05480df170a2e742708800973b28fc6a540df9d1e3a4c74b80df1a7108d62de87e10bce16ec27c8235173e3a4474c8d3b1d2a037c6e04235973a08d46af4b9f838607147824235973a36646d38d251b42367c667847504692e768f88b9d1a22330c68993b9010a0f5a5cecebf219d2e160e181c51e012b361ba83d1206e092c1a74aad849640da1e8c3d108d30a84094912887a30dd467b90370d8e1e6c1e8864506a50f46035837503e648dc5668cf7206e1b1c3cd812d00325b3438e864507a2447c234873315592b361ba8cf71fe607cc483903703b601ac5c281611a5e054c1e88acc970704f481c4b7da70e2efa5b6cfe313e2053a479cd2919a237744798dde9603365c6658d9b11e6348257cc45329b92b2e00f815e9593423c2b548bf9026214c45f8070958f1bac3728fda958310a401a81e52f0129661358ac094ab1b9cb0295af2f61289605e8808943701a42f54323982a0c8c1d749af884a60b248dc5f10bd6109c24584da90ff02f4079478f88960ec23b6cdbf26b51ca67bc8f5906be164cbe9472190c223d458046d58d4a595a2a0c6d50bee10cc3c986b103d221fc2af931a89cf09ac4a241cb83962db44d2876d09ce2df47fe8939039615040f9891b24fa1db43c78ac714aa139457c95df159515060e595df134a1db42738b7d1ffa24ec47a8a1b16be193456544e783962df44d289af06f21adc3b68bbd23021f7c564858b0f7224e44718f5f14a9072e4c584e7039649ec35b89ae89cf262c0e58b7d134a1db47fe893b126e24f443088f51ece1fdc2a083b109cd1bd61bf97008a8326943b68b7d1ffa24ec47a898b03962d7c273d27d14350ec636786a706ba07a4190826b22ea31d41d686f507620724209810514490ac63218649250229620e5c95f16fa26943b6835b05124c9c442872911c621b41968751063a5eac26696530a8214fc39083ad056202340e584e710012df61c4838b16da262a5bdc6430c9215125b6d6c312ed2d6e3a687632de119c618783690eaa50cc1d686712672221a341c5f50c9a1a0a5a3c6491cd9206e40d901a966f1ac43cf4b258716250258cc6d120312a0e52b844b15052c5e172832a961f0c544c24b0d8ea22c2e18e8da8960331d40bb8d5095ff117422b860295e73f6c25e949c95e3021423a8bc4911b338c446806495db03f492b4ae78a0614047774adfa3fe369256ed5c902992a560eb9558936f547c54a951f173e16444db4adb858256da56cc6450e2d2b5e35d862a8b1f26d42c789c695ab021c8594aaf92c22abc4b24659882a42ca024c733239609e436f86bb24820124bbc8fd91f82196496b42f789e206d417b4ad18e2643dc8494acf871625fa46fc3711c810c4e18981c511bd2b360949448957f1b8c8b0933b07ea55bc278902a957b1da48f04abb8c8626f4b2f93f2955f474c4b64aab9226250254fcf5b26f52a565cf89b894fb095c5144a7b8132444a01fc03f1b9129d601f8dac94e300fc5b642dd807e0b72521c03f148529b601f8d30845f00fc1174a6b807e3a0a525c03f2f49276601f89d893f300fc4fc4441807e11024f8c03f13e1191601f8644869300fc1a44a45807e51fa520c03f1acd08b601f822c946f00fc7a04a35807e3ada515c03f27a128a601f92c6943300fc9734a0f807e3f1a4f4c03f220914a601f852893b700fc5e94929807e2fc2437c03f10dd233e01f8bde844300fc110404d807e0132459c03f178122a601f926690bb00fc4ed484d807e3f3a3fcc03f1ee51f4e01f91b48eaf00fc8104749807e5ba23a2c03f24091d0e01f8a7c8e8300fca9b4737807e3e9a397c03f2db91c7601f92948e2b00fcb2a4713807e565237fc03f2a61120e01f8482849b00fc12640c1807e030224bc03f092d1be601f94c8856b00fc15a42e5807e0b92163c03f058d1a7601f95028d2f00fc37f452b807e14aa05ec03f01791a5601f91d68d1f00fc6544309807e0c2205bc03f016d1a1e01f8fdc8a1b00fc286462b807e3eda303c03f1f85180e01f869c8c0300fc3a445ff876e0f9a2fec0bb22824cf407642a3807e1e5c15145b193d20e3c4bf44fd89fa1d942d8446b807e025c23545b18d9a5d2a2a2d281133114b634884452a9a18ea274c31d148113361ad875689430d8c3fc446d8a722c0222dcb37125101be2ef806e889b1f6cb2e43ff80ae32ca1e3c35f2e510cb61ad8a9486430d7442e41358e7204d2024c04908b50b8637284e885771784979429f88ae308a13ec40b1705)) (q (ReplayFast.packedGroup 6 0x16f409d951119e211c409c8cbb1b0203dc05482ad1d82101422984b52d42032a156c13b2a2212441568ebd082e0014233949c855b04e46c080a901ee001476485bd055a04ec9b18cf0855b11c4a888d4301cb017c004d26529f100162de85db0bc23b3c76680fd0a02001475e840d278637e485f800926e2115402fc13b19e100162ed8ecf0bc23b34280800515da3602002c0050bc23b342ed8ecf014616f408994a100be04e45118df9278610549b9865b1da1017e2ed8ecf0bc23b3428080fd1a8604e46fc855d200100162ed8ecf0bc23b342de8ec1080e00146c081390bb63b3c2f08ecd01b214bc2808df90aba0a7c2b689d6800b14045a140039c3e000c00285d300be3b3475e851f0e7a23cc7608d810a062bb2002c0050be1017e0018e1f01f216f42e98ecd081a017c6a1808105da057c85994cd1b02210428181bd120e3b046788419013e04fc7e58df91d4e0c5ca10405f8006174c7668e1f2a92122c6fc8521248233c2001ce1f01f216f476785eb0bda000c0728d430132017c75e82531b02045c09f8141213233c40de808705a61154a668841081e100c8568ed11d82471412bd47916fd094e02580f924e6207c4158aef0a0e52fc760405f81ca350c12b85bd00be094c1a58d8084af13e42838ec10772535a129c29f009603e4627815f05a633c40a1845f29fa2d44b5b82530c0e4e4202fc0e51a8603e408b813f213233c40de808705a6211412b8ec10a0e017c109806d1da1095e57993730cb61e2a072c0f901020a9c41f8841102642b40728cf1007253dca419467089211e4111cebd293a3b02072c081027e56146c040059c3e03e476485ed14ca20fc420882b215a20840028df901ca350ca7c8cf1027e050c6c08eb301523ddc9f693ef054a0ab416a8ea71cd604747a940e581f2299442288a31082232c04785bd112e03949208cf108a6084c25d84f900d216ec2ac857a81cb225c07c8a65108a228c04785bd08e212d42298cf1027e0bb46c040059c3e03e476485ed0b7a048457c800519e2156407290b51a86024c91692412836566461740e59c3e03e47648a65108a228c41f8813011e17b42de844901ca11c425a9219112e350a072ce1f0b7a42d49208d42800b387c07c80031d92299441f88370b7a37e4047942115f233c42f68a890172350c920859f0b4e1b2a001cdf9015a387c2e98ecf0aba000c67882d30076088a001cdf90ba63b3c2ae8e1f000600149ad976f097a27ac03489b6800b16f470f8df9084a174c7678005098a157400180f901ca057c5eb9421107e3b0441b83fd159202e48ae80b12a3d039670f8c4f010213846a140058aba427c238800517ae2d1476084891a85001605680f90102350c3d98ec10a0e2f3400285048007027c2e98ecf01f216f462784f90a9652240c6922f10762384419882d106a350c01b800310b220e444180b90b2e166423883891d72094c12a82571cfe0c245158c6901ca4e8475349db997600ec48dc4530d3b490c02d45258aba00ecbdc445d989e02cc0858fe3058211748d582910d3911767f196fd0582042c0598c4f0bd6179c09c918b028a051c20f8fd305223acc98a89f9236630e422e91228a3f168c2ce84f90b7a313c2ed8e1f020e246c00f8415080e18540af8ed11d82371c41f83b90a4a147c57694891056552c24392c11b0237e40708e7f0e8202d416a82db026e3a9c6c98d569237176c70f891b19e249046a180812855246e2ed8e1f0b7a2b52479c5cd11e633c409f8df90e7a3b042038503096d23ce2e681070a4237e4aa488f28a43041c2e6808702be21044838ebd104220fc41595411b0214846e380ad291250bc27c8ec10e7b12148a64521a35657243c085210e79241e206947691e7461c6a148e1811e020476490991a85225e208840508163b347608ebd092a144c8a64757811e021c0408ec919e24e9c6a1473d989e46ac396c9f91fc5185620684071d7a3b041dc925c8c23313c083810501f203fc7668ea71b8e36048d580b32b920bcc173872d0a221802303c08104ae350a270d0f70e2648b221bc02f006253621ffc0f701522f9406581bd104a3e7ca5088971da23af432983ce857307947cf42a78b865caa036c44903c6079475381df1cd6076473f8159054e3af422a8cf10296213c412806d2a7636020a5d22d040205a40a5817f1b010a9e224803305720ffc30283dc829748b40a582011d660a9c90442b983c607947538c4f03be39ac017802b0066213c428882507ba18543088661086e0ae46c082ab285a3ddc6fc8dc72bea52741ea911328a6390ca1b81f909050ae60f18c4f03ca00bc01981592c6652acab6915f002a13e42de80d71542052c0a082b919e237e4300873d0a3a371a21bc1e303ca3a9c08281bd00560564766891b21b63b24208808f0ff90ffe0f181e51d4e077c73581d91cfe05a40de802f005605640c0818304020a94155922d1b0233c41ff8207170e108c02b8da3115e2dfc70f8e7f1d4e05040828df91fc6035c6e38015014e0b6c1ea92c50892201c5cc43ff9c120ffc73588af075639c21ffc1e320c10f465738eec869f16dc47043298ba23bea11ac5c90b8e3bca06fc37522fe0f44566875700c208d481b806b0652055c06f908286530dd48bf83d1159a1d5c0f986c700c208d4483818b206e01ac0ab84370062) (q (ReplayFast.packedGroup 6 0x3a9c6c080b301ca00140768e1f020a3a9c0018dc701fe360405993d31fc60afc5a840ed80be37e42eb8ecf0aba17847648005004603d40018dc70b7a03b427c93330a363b042398597137223545fe888f29e6527cb198ebc81db017c6fc8ecf0aba001407a80031b8e03b407880a7017e15ac0d4405f82da017c70f416d8c220012072c51d018f1444163405f800a000c6e38139172204ec6c08d4319e2040c76694530bc23b3cbe28ec8800b000c6e380c71d9a017c6fc94531d9e001470f85bd0bda01b46a1972b107e234c409889d108a020405d811123c649a427c8ec108f22f14a418b8b0b2e10246788ebd0ab23b440a1845f185e54e43d5406d8176026487b804b22265104a0c8fef026e12f4b618c2e80bf031c76680031b8e044402f85bd000a387c2e98ecf04462d246a19099037a02642ae8121189e05b453084bd0912269c760806d1da21024a66855501c9088e0638ecd00be174c767855d0242001470f80031b8e16f4627847102da350c01e972b08f220fc760883724d2029c091416d82220264920807b001a579c4048fd3029e1444396405f800a387c0638ecd0006371c2de8ec90bda2be428b8cf100be11c408880ed24820054a3d93ba80bf001470f8ec914ca20fc40985bd15f233c404785ed0242031c76680031b8e313c90c8d430126506c44b8a9b2ab6211c0a88449045e48b2002c0c71d9a178476485d71d9e000c6e3816d0a363b0423984050a9216f4002855d1bf20c24a888d4307c6017c25a95f3116206f485694b529f233c2002c0c71d9a000c6e3816d0a3613e400282231bf10c265c8849c8447178476485d71d9e3b0423984050006371c08885bd0b2e235446b888f15e253cca4f8d431d7a025488994392c6500160638ecd0bc23b242eb8ecf0006371c0b6851b1d8211cc202854909f20444090933329de26e446a8bfd111e53cc002416d818e3b342eb8ecf0bc2000c6e38111041237e42ae816d1b0202ac9a680f1002656fc0d4c0031b8e02fc7648c4f13b633c40a48eb30352259c16088a919f506a61b38369129a55cc4f6416d800657246e340c78006371c0638d812b92000c6e380c71b0205b429c84f9035216f41848547081a088a184c0031b8e04e46fc8ecf0aba16f445e88cb0af6051467884550447117475e41a98006371c0638d8102da04e46fc85bd2b92176c27c8ec9082205142a38cf1117a114c65d94fe82db14e40018dc70b7a387c2f585f10eae185450a80031b8e031cae48d808297109c96a40c78a72000c6e385bd018e043c0a58e1f0bd617c43ab8615281650ac05582228297031c29c80031b8e16f40a58ecf0bce4ea4768841502da13e4a0f85471bf2230c45e80bb10b220848998c4305aa39fc0e292a3019505b676884150146000c6e385bd041237e4a0f84ff1d821064087934d01e200541798c0c8297000c6e380c7021e16f462785db0a523b24208814b1bf25504055941f103e208418484f910a633c4908934d01e2004c16a82ef1cfe05b4400984f037e3b446518e6a82db39fc627801d07c6096c92094d51eae06a44948e6b02da34d20a5c5db1d92000c6e380c721160d2c2d183fe818f3a9c06395411bf20f540a543ffaa220f8a1eac0cf055204f4759434b8006371c10484f9021a02ec2de85db2a02168c764951127760f5c02fc45300bd052e0638ea70a72000c6e385bd1c3e17ac2f887570c2a033c18f94cc818f14e42de88211082031c70f85eb0eae057a063cea7069633c43c18ed1104a213c0018dc7021a026c063814b084e429c96a81bd03be39fc73582ab282a501c90486051d7a080422f956a8297031c0018dc7021a3a9c2de8829118a1e0c7688825189e3b24208854709f24d340789057199a418c17d8c4505fe1a1a063cea7069633c404d80031b8e04342de8829118a1e0c76888d1104a213c40f8853106e031c29c801f0a8e13e41048df90156052c76485e707c65354760934d01e20524a61801305aa2dd475e9543170e39ac7ab8e7e8297026c0018dc7021a16f421385db214e4b5476781df1cfe157468f8e6b0892052c9f48d42869716f441488c50f06208442088d1104a213c40683090696007c043807f0a8e387c6a184f90bb62d7476784ff1d810d2e768842700ae000c6e385bd02be387c08685db0146429c1a592d51d9e077c6fc8e7f0aba39ac68f93e10afa0aaca0a845504161d4a1a5c427021a028c85392d503be39fc73582ab241204f45bf430990522314412880d0a72000c6e385bd1d9217c42088453021a151c90a822389f2485a002d49f00090396043808119e248b46a1400587aa3af2001c0030b7a0014072834b1d9a179c1118d8104fa3b2420884b71bf109f6764841101fa37e427c85031d8205146788cbb0076114c02d88071022204c45b8309096a12ec75e84711c1a09f41da95911da10ff601981bd07ee0ed489f434b844636040728df9015a001476485d71d9e15744ed814519e1088e0728df901ee02b40028ec90b7a032c40f8825102620341118ecd0bce104459a84f90a063b041848ebd089e4854678809b29aa0f8c21b83fe861350248a68d4307c653a2111c0f701ca37e405680cb105223440028ec90b7a175c767940f1a3e141c224844f0445039607282ad82723602072c0051d920ab46a180f701520392156c0051d92) (ReplayFast.packedGroup 6 0x7ac2af8d2a896f12b4194c4a513a106a62d789b512c61d4418e83291212248425289d10da213ecb328ff9139a273c4a4875907024e048ec89a30f921a940d444a58fb2244a194c5bd19c61de42d583952e0908d611a83291de9126e24d8f1f0ba23c7224dc5c7151511b636d8602868b1b3c1a2446781f2041c6f2445f8f5e0e5a22ec6c3054d10de3b19004885b3a2c16d8edc882f1edc47f8b5e87ff1bbc6e143438b6e408c2da42598dae2ba2128c9eb0c9a279a0dac3ff0686474cab684f120461b8c128849b036a40aa128c4f10e7e474c81184170e021c34128825905c240aa128c2510905105e39f91d320461b8cb229191086a1afc25282510c050ffe8e98429204607642a584c72b5a00d21ead1d32046076407384c7157d0db62368ecb0b863862188d649149909c6160860084df159c4438919075e0eb4191831104de09c429f94cc86a30b04a99860086434aa4a3e43098d7609e4bbc816b04650b266228600857b10fcad5824d21b90aa621a886e854f1b3c353826b03d21edc1ae832111fe10b213ec4392d2a458a134c75106ce45a212ac3871335094e1348d44846f289428e919c84471b3c1c4878f201906a63c0907b03723d4437292fd03f60fcc68c965901d2479209bc0bb2315031e295853480bf18646298a6a808b02cc0779565018d00de94880ca800b101459d4003808a387c0028dc7026e3b3407e805f035236041298ecf04aa140c76080031bf204ec9138cf1046e0a9a001c0451c3e00146e381371d9a03f402f81a91b02032c40f8837102609542818ec109f2094c7678003044616cc2ac8123151200dcb998d42844712541114255835236040228e1f026e3b340028aed1b8d094e0d48d81026e3b340228e1f000a371c2808aec8353000c0228e1f022606a41294237808a387c05180051b8e000c27c85031d821064242873d1f7e50320d4c0451c3e04e46fc81371d9a00146e384a70b9606a49a8827d1d9d04de0228e1f0236000c9788255008a387c0018137046e3b242e08ecf08a60aa428982bd1a864eec92342bd808a387c00193ea8553011470f825500063e2c0018f7c84ab3a9c15e8eb3008a387c08d80051b8e000c1648d81055248fc8ff8771104a2f4473f880d06123b2412a8cf10697026cb604255a9f209546a14309808a387c00192f08593011470f805f1d4e0b240028dc701f608dc08d8003189e051409c8cf11bf200ec184855d0ae63b3c2a784f901ba20b4856938b00b6350c0728cba8613000c0228e1f028a33c409c8df90076017c0028dc701f6046c41d812309f220f48c7880d1d7a525c12942c9808a387c0028dc701f61094210842908363b2475e8ed11d82113c0e88c1f1b0205146728cf0857b011470f80051b8e3a9c07d80451c3e046c001814702924bc49f58d8119e2017c153cec90012350a11bc0451c3e046c001823704a74bc476442378006011470f811b000a371c1298ea7054e3acc11b809b028a360415491ff0ee225a416a8e7f05922b041668f8903a63f8439d94e50c7108de75984a7008a387c0018cf108a626a495f9007046e27d44a7836d06ca25a44ca8e410272449a153c4a7008a387c001805f027a05246fc8cf113b6114c2ac89a9057a36146714253808a387c08d800328c63e2a09bccf101363e2a022c00302b20c24766804519e204dc764825328e6114c4d48cd502ad094e09b9473069637e40a08d81026e3b240228cf1010e18442298afa826f0c247668425026e170c7678c4f000603946a1804519e214540228cf106123b34001844908aa019475e913d2d6d04de00189ca808b0d2c6fc83091d9a0a9c920813f1b0201147b894411b8e04dcaa482531d9d04de1848ecd069637e41539241008a3dc4a208dc7027e36047649473011e0bb2022c34b1bf204fc6c08143008a0c2476683511d9251cc047940b014e02a409b8dc72a2650621a8c34b1bf20a9c001954900a23b3a153c3091d9a000c6a182a708e20f541a88ecf08ee11e45ed8ec91d82457421292ab263a3ef21eac2a708e20d2c6fc81431d6604fc1848ecd000604c409583d5084a4e54035900718710f566c08d4301020c247668ec928e64eec93482ed1b8d0a9e1a58df9027e36046a180810c220f5476782a70b8620fc40980730002502a1eac34b1bf204fc6a183091d9a514c6e38d810102184493996ed103d0d461a58df9027e36041848ecd28a6371c05481431a8602040ac8003281651cc212835122622a821a5c34b011e020476483d51a850d2e1848ecd0696045c1848ecd0006272c540947287c7045cae491ab01663f8c7e9851113f10f561848ecd0242000c627842521ee0394767856d16d10d2e6c080ab28aa502c40f881306950d461848ecd09f2145ca078dc686970c247668003189e51cc2e184251d9e03943348d428613000c64342b781663f12156c8351056231441f8acb0a8d08c695c818c845f0b6c07c921e8447350c238848524320f8c76441a98a0217149a8416d854a2c42076c40329990396245804c80bf00146e380ad01520ab46fc400580062ec46a1810d00060594978807d01363b246788039251253e2001c0031b8e00140728ecd0206360405981091d4e041c70f805f01ea035c95e8145028e5bf415b82311f8a3acc1a88c3881cb00140018dc7189e03b470f810501fe)))) (q (q (ReplayFast.packedGroup 6 0x55c482289d501be07cc23486ed0f2a1bacacc902b2bfe067c0e580f30ec61a940f885dd0baa124c247836f0cca066c1198c5b04ca09d69f9861e8467019c09f87c7023e1c6c01a41f193aa00fc36780630162546c1c28381033e1d8c7fd893911c624ec47a80df03961a94ab8959908d240ac37595ef0e961ccc395920303e61bb40d7813b0f8e403c7ec825d092219049f98784835f00fca8d83850ec61a941c095ef0e5655c43ca8c5b04ca090c30f86430c764fca0cfc06308d2566481586eb070257bc39992032a365b0c0f9803f0dda1b143ca85a32bb6125c1f6847f033e316c13a850929b2152c2f4419f80ce04ec3e385e90e36152ca72419b898210ac2ea849c80c7018c0cd89cb033e00fa031c06313a902c6058803e833f067c1be419b8fb655ca058c6ed2f15018e03180b12ae645e43988763007e1ebc37683810d8a5e2c9d8827d1346066c826937b0b020e141c595bf0ad25cec4bd81f12e71066e326893b127223d447188fd07360c7452f40b1807e1b3c1c086c51392018c2fa86a10c9a1d3c18880b11276431c47a90d10c1a5a0437940b18a264dea031c03f2ae22ac453780b107121d4418e8a9318be190c94093f2809329cc591817b156500fe01f89d10702432c4e5403f93a21b7c01f89d1271a00fc02489d10b7a1b143ca87d900c609fcbd1819b145206bcbbc419b8fb216f413f82332f45018e4e8803f0b7a066c031429d866e263a119c79515a1066eb7787d907021b143ca81ef04f208ccbd184e10612147a031d59d13a100fe02489d10b7a0e04362819b0e1600fc2a691a32ada04443c0811d053a018c58f429d83e20a6cb3b823280c7018c035854d0f02468c881829d060e1ccc8bc430787021b143ca8601060e1d6465190532e4249fc1e2429da2061e043ca96590ff20c1c3ac90531ea24eb201fd27d13a2066c3ec8049053a00fc2de838106860ddc8e598310702019c0b295712bde00c439997e286ef16f45e343438f020e04af795710e665f6460e403f8e161c243ec85bd17d64f249e58a63007e0e0436281ef046657bcab886fd188a0d0ca2c403f8b7a0e0436291790e561cc43ac81510dfa2f1ca2c812b007e14cc1f99084853b2744024838106ee45e4395873105390dde4e8819b0e1616f41c08377021a059403381ef2e690dde3ca86c51fc60ddc4f8838102a108d611a8e271c4a17147144377ad8601220cdc9d107022ef2024c50b0f5e27442de83810d8a1e5436f81ef238e472c2908a9908d249f40248377033640ac09d83092bde2f1c53a84912bb50dde1c082790dbe471c93f91cb03de490412e95711fb1012613c86df238e49fc0f783770092447a290c38104f21b7c8e3927f03de1b141cb90491f8205ac28fcd0122f1142e4e8957513a9063e192818f23850ec63c089f8816f02dc06b419f833e258a188c9a306221bb43d787e70d865924b6b913d07620a9c26eca4d19122ac21d8c6ed0f5e0c443f389a32ae65b5cb248a1714220e241d843119346142c28f83110a4249f4526838903de1b0c9c0838109b90c4636182a706211486b248a108a3f144c1d8d37b127a1fdc49b8f67127623d4430831d0ea2317c324864318ba268c1d892810a3e2a1c558959f2702285a28fc6c3054e02c46da938115250ec64d1899916420ec49c08a2c8a270e244c7450babbe142c36191810a2629bc1bc955f12021cccb4b45138ea20c743b186cf00c20a54992864d1399142eaef826b0d864604030895114221d3c32696c3063a2c9462f4505a0ce2fac70c44fda3fa17c220bc6cf082d12de1bf91f882f71d3c3b1838906b60a2418e84cd065a4ef499384b7020e221448b817b075a5eac046865110cd13ee34693a52ff9131e36d8ad689771b7c14982c12a2607e43cd86bb15ae09e48e595a722ca40ac80892410c02520412e439187221dec373943b0fd247721d2c6a30e9a18f41f088eb11da13f43fa89032a4a0e94b0442f58a161e2406c830d05e912de144838906b65a6c62a40618e0e01821eac3f50b4612041ea852e8963221c1d744818b4606d2235c0f9216203820dac3f5036910d63a695248603044481941a98a9a1bf20cfc6ed0b7a1f9c1528751063a067c4a48367191209ac4e687590d7a10d40d4897b188258e4af88379139e222474d955f2bc20eb41d9869920ea5ebc1c295e50ba2360a0d4c94904d61e542de86ed0ef606a45f3854d2ba23a844e7866703720e545228300886b1af43ac85bd06565acc9e493cb20ce504c16a81a921823f2c5f38d7d24b637120cfc6ed0b7a1f9c4b1831d0ea21ba40f791c7086a0cac9e493cb03520e547a6941b1f7e098c7a8819f2bb2273a21ac6ed0b7a1f9c37491c707021b14100831d0f2a5ac44c7835b090210d4035903508d633ca240c5bd0dda268c2588ed509ae46443e689af09022a7476b85c71db10df625b8963063a1d44376891312f60cac25d8777203a263c620835b06f912ee37689cf2c7219244a48f0507023e1433244b7a39a1bb448996c518810ca635b87d90f4e1de43ec8963035225ec1958329203a263a194c751063a1f641ad8edd070225248b893070c8609945b941a98652258c0d4898f2af6252464481ebabbe27320d4c96305aa1e4c1ad8f4d2e2a16042d789c9136a10cc25b86d1035222b423d83df1ea2273c2fb87650c92) (ReplayFast.packedGroup 6 0x17d40b98c6b141e470c6088fe3175a1fec155921c82e7011463b8407001617e42fa802711360f3207dc1d905de314417f82fb05f22d5411b81c9039a1cc405f8c11187e05ac507824718d608840b980fb1f920c0c0cb810b0c263e0c12290f1093e233c3018a8f21f908860228c77001617e427c80e71f0654b463940fb844240541e140458222011407d83ed18520bbc6288b7503a207240e68c7f182230fc21492d504ee4d821f6c0fb16aa070c0df81c507da31446088c7f0f02144428d82e7085222ca1f6c1c3038a0bce62894a918fd03ee17980fb008a0e7ea20815085e703ec16a85fb0bee0bcc61481a710b6229c02285f909f2145c28d8c7b18de53c41f58c7308e211e45c7924114f6053207dc2d50bf617dc1798c29034e216c4538b550bf203ec27c85170a36038c63d8c6f18fe53c41f5842918e611c423c85e1009a2e3a07dc2d50bf617dc1798c29034e21544108045175a082407d8be085e70bbc17d8c5118ce0bcc5fb83ed04122f8408885f90bee0e7c61f8c83014207542f194e520662ec46378c730b0a2e3a1f6c2f317ee0bec63382ef18a217e42fb84f90a3631bc1f68c6b08060f9c44f889300b50fb62108373074f0e7c61f437383aa42aa1a3c51b18de002c071840929a50bce17d8c6705de0e8462842c9811e02346398c3f03aa40ca11bcb55038607440e48c2918fe304417c82ff059103ee005926081c717e42fb84f90a3631bc20483e680b717e42fa83cd19f22f0c2008c7318de178428d928e808b2d541f140238742319a010c08f068d002e2fd85f70042002c5fb80ff020a03e45d68c511792011416a82ef1fc630a49298022808b002c5fb80f9179203fc5d6810518a2041c63b80f516aa0112005c00b00b604dc5e480f702722eb202dc00b00b6314408080fb175a46ac5e4405b97c2016c5d680f71792040c63b800b16aa038c160823681c7002c195405b8016006c2fd85f9028a2dac01d91ab179203f40568c770fd6201ca33805b18d6114c5d785e118e5008e2fd85f501c5002e00d80210bf617dc16a800b18ee040c07e8109175a2f24628813901660bbc1798be11852069c42a90ad0045038e15282c306e5008e5aa814516d600ec02d94670892114c6358c7318560b1a005c023179203dc5d682d5003617ec2fc8139028a2f845b580ad00761fac00588071062519c0718c6b09f22eca1cdc03b070305145b5437d807a0dde09c8be086e7060c608402385aa00842fd85f90bee0dcc5c78023014e02ec0598be1175a00f408087ef18a2215417781a71851008e16a8023004203d45aa85fb0bf217dc9a692691fa613e42888c6f13f20f9c4528859034e0dda1b9c023004203d45aa85f90bee02541b9934d24d23f4c27c851118de27e41f388a510b20d0c1bbcc2905de31447f1810117590dce011802101ea17ec2fc85f7002a003407480b300f62eb4238810118a20bbc1798c29034a216c45383e518de106c15c8c0c868717ec2fb81a4824f049c53242a98d7e0aa219bc6cd26490c7e01d808b12350c463a88389063a317a184c38903d20d74b8643078f2210cc58c420d873e083213fc387061e5a3a13ec5a309024cea13ac3752b51086e22686b70e21080e368868283e357140d9902f04b907ae0f881eb05820dcc35b87ac83d707ac4e841f183d6274410189d506f2544c4e490cb1396161c51f832b03f2080c3ca81f10b6e3b644b1820b807e0d9c4a441f18dfe07c2101c1eb06f200fc4e887d9122a28fc19589632f3225220f5c03f03d507c60cd89a283d707ac0f8821b146609d416083732abe2b4c3a7864d04061aac46d90c71206247c9969577165a0e3c54b420383e2086c51989c904ea0dcc14982c12abe2b4c37685f52a320e1413e92af0c9a10c4135879102ee080c10582cb17121bdc09f80d50d9a2cb41c7963d25f633ba13ec64d04d61a84431817705960c341d6888b11ea590c3054275991229da10dc21b1396092e3ed837911b9086e0f885bd043628cc644970314ed086e4e4821b0b7a066a10dc6e913461b0c1bc8b972d7907c64e4821b03e108ce4e7838f12f5086e2de86cf0f5e1bb43f392130c9a24ec47a93012dae268a0f8c6a113921d8c3268cd90de6240c10d874f03e20c4210dc373052647e20f8c6cf0ec6193443c8963129205f463686550e4e042418f84ae83db1d443a78a6e835f208cafc9150833f13b4b9d8350833715cc4e540f389ba285a058c74d26824562031c21b257d00fe362927b007d015617491c2807f018cb58806301be2a641c086c50f2a02c482295712bde546c90180f30336067c2ee85d5007e316c0ab86451fc607b460e403f8d8a018c1c0957101e6546c1c295ef0e56480c01f89d501be2a643ca805504ca1914125824303da19043b182750d4a268a02ac063016203cc920803f0d8a0e04ab8819b033e41142ee96c3201e3f647d08054833f018c901951b070257bcb6180df08d22a6401f86c50f2a576c0f693890c8a43ac02ac6ed0cca0cac51f93f300aa38aa0cdc0f300c6546c1c095ef0e56480cb61832b0d8a00fcab889d501be2a643ca81cb136e16ec3b1819b02760e9c352838504ca191412582430c3e07b432093f28337018c06f89d50396546c1c0879518b6092c0d740f380c602c4a8d8385070257bc399872b24065b0c19586c5007e)) (q (ReplayFast.packedGroup 6 0x3be450804517ee033c639801d187e17e42fb8c77082203bc63783ab07ce314427c934281df033c6398c770822213c45180e3008a46ac5d6801d187e024407784f9229a4d0c2388c51097207343c182f90dda31fc9378c1081df31dc5d6941f17c1038e022801d187e033c6398091001604dc89a94190aa22fdc6288c7709f217440e684111fbe069a067c045019e31dc0718bf7026e20248d5801529a20552071c0cf18ee107c07185bd27fa033c63b85170b8631ea071c10b18de007461f808d019e31dc08880450016057c41f889d10a6514463d80e301de35b417f801517c2534401d8b6a81c704442fc85f709f2038c1f383eb18fe009423c8343171e30a40ec90988217033c63b81110a363162067c41f003a30fc0858bf7019e053408780f0808317e42fb84070081053602291ab006a407c04f814c81f70ee424392c1295e18d40b890f50c0503c61d58c50819f06f4017802b02162fdc20f801d187e01142fd85f9203e03ac07891ab17c2003405384f9175a033c62888af1f5a31fc614841501f646fc5c7803d0fd5042e20f801d187e011400585fb0bf204348538137014606f45f09201231646ac27c800d014e033c62888af1f5a31fc614841501f62e3c041803d1efd03ee2fd94bf193231ba067cbad0bee17d43c18c7f03be052c60881bf1851008e4109540803b008c20f80cf18a200745fb810d1f0631fc08580fa835746ac5d6410b821651ba00ec023019e3144022801d126a2eb40d58c77060236cc0de81db17c209b460841ab8046033c6288045003a24d45d681ab1822320c387878324de31fa13bc55117c106ae0e482f9104e54ea00ec023019e314420f810b18ee173400e410b814a04441808f831b7a06f40ed8c7f185206ac60840cf83c20b9a00ec023083e042c27c801d034e10540678c7e834f002c2a340cf861a2eb4011800b16aa00942038c6f07724b040678c1105f2212c420972b053e09345c740cf8772121c30c944d08ae110200ec5390046107c0858bad09f22d5446188bb10a222743c18c7f1f061c3400e8025080e0be46378c110772121ca26945b15fd00765d680230bf217dc06783e7003a021c63782f916d60ee4a568c108217029408597571f0600d46de8c5118fe06f40ed8c29182206ac07dc78318ed033e63b800b175a151c45e88c11042415c18d80ce8047069c5fb8c7304ee31dc2e8808f001617ec2fc8023171e03ec05380bb17c200f417540fb834e2fdc639827718ee1744208808f01f6314400592c900162d54a9f87ff18fe07240e18c11141e30a2011c1a717ee03ec628824900450bfe2fd85f901de029c175c7eb2cd509de0d38bf701f631446398111084209dc63f81e31b4641845c7809d16d6154c2fc84f90a2e146c63d8c6f1d6a2074a7842778222023c022800b0bf617e40e8841304ee30440ed803513ee02745c78b6b258600e41a387eb014e03ba13bc1d1008a0d1c6d9893517c22eb4136c7b105f1069e07d8c51008a17dc2fa81a718ee108462b90ab06e631fc60581db185230440d58935175a06fe1558880835717dc2fa80e3068e128c45241a78142043407d8c51034e00d40f18220834f108c11040fbadee0116005804518ee03ec6148277021e06ac63581a7037a07140e08c7f187e41847c180a1012e02746398bf7171e2dac2e89186834f06ac6358277021e03ec614804518ee0b5400585fb0bf217dc0d3885b10a6216445381bf03ba09b461f82e718e6104496187fd16d601f404294a1171e538c63742e7883e0294860426d84ee06fc0ee82d50bf617dc07d8c29034e214c0d58c6b05d6319c0228c770016558c639841f214e0e8c5fb41bf85aa17ec2fb80fb1852069c42a884b035631ac13b810f008a31dc2fa8c111aa606fc208841518e631fc7c181e5187e37d41038b6a80bb212c85685f52a6a52745b5844900b906fe16a85fb0bee03ec61481a710aa212c2fa8c111aa609dc17381bf05a2216c46c8859035631ac087800b0ffa01f44578c7f0cae09b4b4f8c3e837f09dc07d8c2905aa17ec2fb85f501663f8c95e82a5182206fc92a41ab808a31dc20680fb18520b542fd85f702e6226442c81aa84ef03ec614804518ee0b542fd85f718a2070c0d38855112609dc1238c6a84ef314407d8c2903860b542fd85f7034e21544258277175a0be46088b75008a31dc3c18c7f08461864aa1801707b10be62fd85f50556060a13bc04518ee314407d8c2903861e0c63f8b5504ee31ac7f1805f8846470c02f81df0c3252e213bc2d50bf617dc07d8c29034e2154449804518ee091e2fc85f5046f10341e640fb85de31440228c7701f608863c18c7e82e717e42fa83cc81f70bec63382ef18a20e9c11080e901ce3e0c63980fb0a4613bc6378173010a022c5c78bf916d503ee0228c770442039c7c18c73082213e407d81d905f6319c1778c5105fe0be45aa85fb0bf217dc2fa83b10c023f8c6228bad18220aac0c18849113a0f9c63783a11f3e02845fb422181f60bec63382ef18a20bfc17c804518ee2d542fd85f5044218044fc8c451fc630445d682ab0306213c41283a117ee0824aa08be084430bfc17c8b550e6202fc110817318de1074623422185fe2d541108c73011e28645fb422183b2109c8538bf7010209145c74173808a31dc20380fb05de31440058b550bf6) (q (ReplayFast.packedGroup 6 0x3c60228c6b01de31dc2108c73003a2f2400585fb0bf2046c0858be1015a03c45b5808b00761fbc3f5880702962e3c04a8035037a1fec20294910c6231ba0a5c01d179202b40b940f181e205145d640f1808a31ac0778c77084252d40858be10236052c5d2804518d603bc63b842118e600745e48c7b15de03c441a8c6f11060ee49b994ef08e251ec7ed850f0a322b1c32d81b10cdd052e08d804518d61084a5e410b808a31ac0778c77084200745e4810b09f24a3c2eb8c7b0a0e31bc9b9949d229a1afc09d9620821700745e4804518d604e45d680a918e617ec2fc8aef105a1fbc0788c6f26e6527435f813b16d6588401c9511171d03c62fc85f70be503be0778bf718e6042c5d6801d179203c4056837681e331cc0778bf702162eb40a58b8f01e2060409c839b17c103c600e8bc90a0203c463d4181803a2f242fd85f9121d052e63980ef17ee052c0b9c085008a31ac00e8bc9001617ec2fc87ef029a20b4238847501ba31bc27c914c8297042c1be8bac82170114635801d179202a40858c7b029613e428180f118de2e3c8a6808508e2053401c803d16d604ec5f0414d8bf617e488b414b803a2f242088aef106a23142e581a6821700745e480a9082214042e290be81df31cc04785d101de2eb400e82ed179103c60228c6b003a2f2427c8503281231ba077cc730ba2023c208804518d600745e4800b02be20fc44e805b18de5274224884708e2453427c94890426042c5f0405b8bf217dc28183e6808b016c63b85f50bf2011411b40cfa85e4ae40a640998fde205202dc09918e6109402d8bf70236033a070cc5105f2304202dc01d1792016c5d680a9008a17e42fa80e10b7a502c00f83cc81c30264639842501c244bc62840e180b62eb4022801d179217e42fa83cd1786496ca07840f18de0b5416d84f918fe3e946144099808a17e42fa8cf880b701142fc85f5022e016c63f840f0796038c04c405b822e10a40708c731f0630fc02d8c510756033c5fb405b81c231cc2fc85f5008a016c1e58117290e027c22a8b6a81c726bc64140e18bea17e4022805b089e0f2a04cc44f18e5016e08b85fb0bea0094205840318e631bc7c18c3f01322fdc02d80a310aa51e44258c110302081c1c04099822e3e0c61f8099171e4c340784099822e3e0c61f8429003a2f2404c8a6325aa314410b8c28813317ec2fb809f16d60264614881b0349026604f8b6b003a2f240058635013213245d040998c6a552c7de801709f252bc16a881901c1011644c8891113621644098829008a1004012840d0816103c63b8c7318fe038c5d680ef0132027c5c7901b16d5038e41580e281df00745e485fb0bee045c53192d518a25e4461440e3803a2f249f68f7705aa0a9418790e718a101160228bf7112220ac00e8bc901de31dc0d58bad022e038c046808f0592052c61f8c7318522f84612822f18a1038e0d58bad113603bc63b800b004e06f40718c3f039a071c6288c1105863faa071c00b1136009c0de80ef18ee06ac5d68117112640cc63980e3171e27dc2148c7f309e05ca071c0ef18ee06ac5d68117112a202c448889d037e31bc071809d15522daa0dfc5f90bee11d41f241ab913620a400e8bc9001649ca0b9c245185105c60e681cf05e503be0228bf7113620a400e8bc901de2eb40549580829b140c1e0414b810e042e09f8b6a81df22440228bf701de2f840228bf7112a23344498841003a2f2433f86730e4a04fc5b585cd08aa0b4c2bf857b1fd250d2077c82b003a2f242fd85f9031a02b419c85030fd631ec637803d00762e3ca6a8b6a81c7226c44c800b0bee17d420d94e5037a009c0488c3f1b7a425c0ed8c2918a2128c60840cf8bc2155a02dc01d179217dc206840b081e100c63b8c7318fe31bc08d80a302964e94a3c8c2918a235bc6084045913620a400e8bc9008a54145d64045912200745e485fb0bf2051409c8b6b17c200ec05687ea803b01140d58045019e04dc5f080ab003a31ac00585f7240213e402d889f078231bc28d8c77253e091a02dc0cf003a31ac449824700b631da067cbf7008a46ac0678c7728320542067c0cf008a46ac5d6801d18d6002c20681731126226c45e88290a8e515427c8276819f01148d58bad003a31ac2fb80cf18ee10342e3817318f6224444d889d10525154ac08be1014e1544a0184f90bfe31ba067c0cf18e616f410c40cf808a038a00ec045019e31cc077801d17ee038e2e885c918ee2fbc63d401d81c62f8402291ab175a007461f8b55021a48048c58015002600340858c7f029a06fc6288a79109e550c41281708217011490084f9021a03bc00e8c3f019e31cc04885f90bee17d40e784130dde0d1c32b8c7711e2171444e8c7b07ce2f2c63740ef808a46ac0678c73003a30fc2fb85f501de0434900918b021622d442781bf18fe073c20986ef0cad06fe0068013002a2eb45aa814d18a229e40e682f92a863042085c04501de462c0068013002a480408680e317c246ac5d68b55104a042c63f814d18a229e4aa18171a85a30420a6c4f1065e0a5c15a877d2965042e412804501de48040718be123562eb400e8c3f019e31cc04881cf068e550463b40ef81c62f8402291ab175a007461f8bf701de2094c0283ab054a0cac62840ef819e31cc02285f9114203bc8ce8bef09f2146c63d94f118dd) (ReplayFast.packedGroup 6 0x3c4421481df29c200d41d58d4f012e3aca078c02328a637f40778d951c7203fc07180c502be20fc422881328a252a47888f1929c228c46ce81cf1a9e3a2c1228eb281df038cae4402381c6572478a84071c72041c07180c51b2a03b48458dfd02be008c42040ed9b2a03b478a40999dba072404c40ed9c723b741d58eb3020e03b482b882502f103b676e81c31d16090c61b4099813239d2071c5171e2a149c78684071c7213e4a1580c5811e021c0408f111a064e9c6a740bd87623f8a059c411009a017692e8f10804f03f42818f0b1e3210240628eb300ba2f0c448889b113a0f04314864b1d16038c013405d9e323c2c28180fd018a3acc1db8409017a227432987f1010e38e4059805c81c7091403f8d4e818b102404481cf0ff61fc4449889d178602f632383c0816703f478581391bfa115405683c92766037202ec0b30a063654b9181e100b902ce29c81192e49024e91680bd0d0a1b04920848b077e49042458f171e16024c71c813b1bfa5a4c5a74093817a4904059800300863ebc73a81c7245a1aec049848b1e2e1ecc786800307563b7406289cb0456171c78a40c5800602342de84c101da03d407c80ff1f5a37646ca82b704b502f691681ef190a1be2059d22d0402010c0498c851cfa08541138e7509064c1413c82451e3242243d98e8b1e163c340b4955324a24b3a050c45908c2093204ccedd190a070c0e681d11d163acc0788f1880bf3214045807f1e2203946a7405b88e211d4a888d4e809b101c2068f0d07723c2a022cc4503b632140508c571e2a01346ca80451dba046415c8f0d00b602f46ec850300bb05b4199405b85e218ca026cc571e2a028408980b3016a51e47c18dd91bfa3c3478882450a064f8c6a7404598ae3c54084830d081a029c006801502d6076c6ca8a7926c2066410f86051a06115494f83ce8083104c2088f1918ae3c5200ec94724c100464e485771655002e0e7808d17c9001600e8bc900822eb4054800518ee03bc5c6882d003a2f2402091091759001602080050022055a002c00b00b62e3c0228c6b000a107c5aa85e10099002e002805b171e002c637801d179201045d685f90bee11c42458c7b0a0e0fac453883515dd016e2fc85fb003a2f240208bad015200445b580390131002e0088b6b003a2f240208bad0152011463585fb0bf20ee402d947b09f2002c5c780392145002e02e804518d60ee40088b6b000a517c63d805b28f613e49258449001501760088b6b000a0114635805b16aa021c044807f24962fdc61f8b8f08ae03141208696801701045d6801d1792002c5778213105a0b4c8568bf7292254445f0405b803a2f240208bad015200142388489171e01fc01c814c802301045d6801d17920044453883515de00140228c6b2a6a31bc00e8bc909f2141c47c8c7a8023011463580052a6a31bca68801100b631fc204801d179217e42fb83e707ca141c2388c7b0ba64c8202dc005008a31aca7e8201013e01045d6801d17922944608805b109e20947bb82ab2616314202dc041175a17ec2fa8d5302fe30a47da8c508083010408b80e30009010663b805b00822daa02dc0ef000a0114635801d179254d40a2813f18de2fdc5f084070462016a020c005008a31ac02b80411822017c0ee805c80bf015c0208c1101f60114635801d17922d542fd85f718a2042c3c18c7f24c6186400b83bd077205bcbad8ca318de180402f840700b618cc4528c2910b25e42085c04518d60054931822081f700140228c6b16aa06f402e8c5103a207340e18c7f187e30a4078d263002a283a02ec115257a02d4a518152808301146358005083e01040e381c9187e31440529756808301042e68bf7027203c45f0404181de002c0208c7f082a1e0c628805d1182151a02ec04518d6001420f800b20ae48a403e9757187d0106002804518d600745e485fb0bf217dc02e8c5100822fdc051811302722e1c5f08c29015a00ec3f98d6e808303bc002804518d600745e4800b16aa021c020846b18de0b5416d80fb18510176077804518d6001420f800b022a4e945318f8317ee01f461f804102be31bc02e884081e303bc00e8bc90bf617e4056803b121d03be27c8005008a31ac00e8bc90a02140c63d873d18dd0386a5e9488804b1df42a94005800a2dac63980f117ee023c0228c6b01de31dc210801d1792002c2298a650426055c27c81170aa5001663980f117ee042c0228c6b024e173c0778c77027e2eb400e8bc90152023c0058a65107e2104422882b1096228c9da93ed09f2001463783b9229a52742388449108e5a140128c7f24c652a4070412782162e3c0938bad003a2f2405480f117ee2e3c639804518d603bc63b84210016299441f889d10564ed427c814b18de45347cd854d0baa320a0a5c405037d049e0788bf718e6002c09f8b6b024e53e2085cc73003a2f245f080ad02162e3c01e8172821703c45fb801d17922f84639808f008a31ac00586790d02042c01d8b6b029620e42e7948914ca508427c883f11a600146379409229a31ec238855d0b363fb405c400598e603c45fb800b011e011463580ef18ee108400e8005037a05c46b08c3f023a092412282d6829703c45fb801d179202b4639808f01de31dc0058841105a4ed427c929c821700745e480ad0bf617e43f7884101e22fdc639800b14c9))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2a00fc5eb001a345478a8e391e2e00346ec80f900460ab47888b8d031a00046fe813f1a060b4c0438841042642cc856844908aa105402680591e163c64a268b5316fd007601c8e38801b003471c801d1e2e170c4e5800d003a007c2f640219ac210a478c401f80423c54088801f2ac100e604780391e210086006801d0a7217ac4e5401f803a3c5c0068e39003e3c542e38020803f044400f800d1c72007478b80210b9200f65408f108043272c00fc00d1c7201146ca80ff003a00f42f7851b1e1a3c442de84f9080a007c0068e39003a3c5c0108847107e112444e94f3291a3c2c1da9632808b00f400e800d0bde32141f1403d801a00742f584f9190a146c2a48f0d07c6013c0068e39190a0f8c6ca80ff022200e42de801f02be01b40ab883f108221146a7809f113a204c4108bc500e600d45c5840900023c2c78c80c90322521c870401f803e003401e801d0bd5007e00f804500a211c400e8f170a363c3423c8d4f248229ec0aa4051807a003400e85eb003e00341cf404f801a0542022c00d007a007478b8f110bde11cc9b78f0c807b003471c801d00a23c5a01ccc85011a021c0408eb31a06353c05080928047023c20890b2803f003471c801d1e2e321400f85c707c63c5200fcc852b9211c400e8f17003e3c440118d4f08f23c342918096804700349208a7b02a5007eae4800d003a3c5c25384731e1a146c2f789ca801b007478b800d1e2a007c0118f110b8a00e409c803d08e211cc23b8f0d1a9e148c04a804f0ae246ac48985e72dd500f601c81391bfa003478a80231e22104400e8f170b8a05146818453011642bca484039801a3c546ca810300463c44208801d1e2e171400f84f90a8e22f485680391bfa04ec5c88d0329f2353a01ccf151b2a13e478884111e2e1714a0f402380ee007c27c800d1e2a043400e80231bfa04e48a08d950276040c681803913461154785841f262900e62de84491f0e12f426581bd2a22353ca7b807f10162f749bc8f0b082a101c02683d91e323c3432d83f88047007478b8023003d00de0a28d02804704840928b4e803f007400f8f16801b007478b800d003f08246fe855d269a02fc2b589c8801b007c2f08f110b7a043400e8f1709f2152428d8f0d080a11cc00689110006024401b809b091a3eb40f28e8b1e321bbc31484b922ae0fa2006cedd0a2214746428039002a00341a880228073007478b801f0b7a178478884f90a363c3464280371dba144408680eb02760ec46fe81251d5500deaeb8d028047007478b80e9017637f4092855d0c5d007e00e8f171396170415d8f10803b008c01e8edd007237f400e85d70a2e2a6ca138d95020251447888037003e0d2c68140379dba070c0e681d1039202647458eb31e3239d40228f0a803f2cc49fc8f0a803b008c00e801f1a06022c01b401f803a016c00f8f0c80b7008c08694d52a02353c00a808500b9007e00f8f0b004600f476e8039028a37f46ca8f150212530c01bc0371e21007e011803d1dba00e400e81451bfa36540558f15003e3acc08680371e2202143c18d4f1e32108c6d140378bb601da00fcd95003e32440488d4f1e2228842459732803b3c54011801d1a06051401c8dfd1b2a02ac01e8edd0212016c7868407100207340e480991d6639d47858b3d0c0a00da02dc0391bfa02ac011809b007a3b74084810d016620040de81d11f3e3c6200ec03d1dba3c5408480391bfa008c086805b1e1a149c05995012b9200540538d9524ba3c4400e84511e160264400405b807237f401e8edd1e2a0424011810d283a3214203805b20ae209404b95411b29025eae480bd2355016e01c8dfd007600f476e8023021a07340e880991d663c640628f831e2100e601e8edd00460824a29813909f2149c6ae8f0d0276340c5c88d4f007201fc04b80771e2a3c4458d845300b60f5a04bcf15080e3b746ae85bd0bb64de47888099018900f6011810d190a025c01e8e8a812f14a4160872b05de075c6218bcb065e004c7f2403d812e353c0718dfd007a008c07a8c850a520b0408680ef00e2205c07682d517de46ac1978f151b2a3c6408184150ffd03b604b8d4f01c637f401e802301ea01c440b885701de321429480ed1a0605146ca80ab01e23c6445f881f2a82561c78a8f0d0bae2d8a07ac083010a3acc78885db246103c66ca93a503ca08ec7888f15010a5112077c023190a14a4160810d038a51c478c40ed85820a0480d8201102e215c7ab8e7526aa065430b81671e3207140d140e3812e353c0118c850a520b040868209026e514c09c813b0a4e0b541778f151b2a340c7868e8b0206101ca52807f1772200442992a2812f008c04a941b190a14a41608b911bfa025c9a695c92402004c0068d9505aa0bbcb9986eb1d16038c2eb81551e2a550440f88531eae39d4116819481c72ec401140978046025c5d840c5a7ca3c2a04bc02317223214294872b021a50742d192412e66055400682c6804738e401180970b9a3c5204bc0230b7a5312011c0231e1a4dbc71c80e3012e422c6fe80231e1a3c540838ae3092a490456e409780463c3404b8f15016638e407180c52b9203b204bce391dba04140118f0d01c6514c6fe8ae30836505c00a9426804703c476e802328a637f40778d951c7203fc08880c526ce057c870883f1086204c9a794511e32) (ReplayFast.packedGroup 6 0x3c540068dd90036140c7868d15002202140418f111d66176c20c848512224e14b924007800e0552008c02100222c6c00880211e2a014400880211e2a2d2c00885bd0046009c786841900423c540068dd9000e365405480f7190a028c68e84d90d72112400d84f90a7645341fb955d1f7e3c2c1da86d907fa44fc1e48603006a226c08c88291dba03340e681d1054a43847598f190422290a013c0211e2a00346ec85030035008e0118d4f00423c540068dd9000e36542388027006e3c34281825e806f00440108f15090a0142013c01100423c540038d95001a009c6ec402380423c54011800d1a2a37640038aed1b29009e29d940e8047004401080231e1a2c6c0108f15001a37642de8c85091649040728d03083e109c0134023802216f4642802308320392011c01100422c6a008c01b00423c540068dd9000e365405480f709f234542818f0d019620940119445280e00447884023801a37640038d95004638e492d81bd05aa0c5c8c98edc8043008401b8e39007216f401140378042175c78b85e11e22046c0068dd9000e365407b8037103e2094415883711a6203457793ed0a0e3c3420d816329b206f401d813b1a06022c6ba90570826010412b8f1880770b5478b85bd000e00346ec8dfd02aa157454480b91a9e0cd49208471070e166c22f8f08806f00346ec80072a0a3652011c00d1bb2001c1768d948043153427c801b800e3654006940f1bb1001e003803d001a376405680370042006c785402180423c440118007001a376401d8f15171a50bc68a873d1e1900ee2f0918e8037001c0a28d03007600dc0068dd9015a008478880230036201c41b81230aba3c5c02280211e22001c2ed81451a0611540518023022600346ec80fd285e10347868419090a00d402f83fc803711540108f11004600346ec946729ee006c0448d4f01b63acc0278f15285e2d74786404f80423c44003800d1bb210946128373085900de0108f110046001c01b8045a8de3c5201bc82d107200346ec80451a9e013c7858893015a00847888037084e106478c8f0d019e191c5e14037905a20e40068dd901fa01146a7804f1e16103402c8831000e008478880a3022600d401b81bd20ad01660108f11000e00346ec85bd0bb64f0c78b40379072001c01b800d1bb202b401d805f0246157478b404f801a376405680211e22001c642841f028a340c01d81230aba3c5c2ed80e4808b001c8c4807f006d008601084a70046001c02285d7028a463c529404d9e56268a022c00d1bb201146fe80ad000e3c5c2ae8145063e340a010c0211e2a1044681808b08a6129c58d80451bfa524440888b7096a11c40068dd9101620bc0568023285e3c348a689ac8047001c09c804d1e16013c78a840d001a37646fe80231e2e4f0c0278f15004601462df8f16804737f40268f0b009e3c54206800d1bb203f427c800700a216f42a38021117a340c856802280a300346ec8dfd015a013c0268f0b09f2001c0288f0d028a340c01d8f15081a00346ec8b8d217e20b458d90ad0832017ca3340519bfa0034027804d1e160edc6ec80ad1e2a13e400381451a0611545c693b31725013e0278549005a001c0898164809f001c09c8dfd009a3c2c27c800d1bb205146818455009e2e9c78b404f807602b42ae943e809b13e4003800d1bb2013409c8dfd015a013c2de85e10bae3c4478b80510a323c3423994ef11aa235c447882f114653c406e83b5003658cc224946880a3001c02681391bfa108402785d71e2e15740068dd90bc23c440568cc5028a1124681803b01161a72027cbaf009b001c01b800d009a3c5c78a84f9000e376409c85251bf901360068dd91e2a03f427c80070042340c02685bd0bb63c442088547117a42b4011803c809b00846818f1509f2001c4e58b1b007a107c0068dd901fa32140568b8d105a42b40728d4f27164002022c139000d00f609c8dfc804700ec2ed94951e2100860a2800680231cf47854007800e00346ec8e3901f2004478a80211bfa008c2de8039291250840af84f90a0621044228f0d215a224c2f8873d08323c2c2068c93280e0c5c68181bd1dba027c7e540239c7200446438f148043004478a8e39190e38e42de8011000e00346ec85f12a92353c09f8cb91a0500460088f0b084200f471c80390b7a045c0068dd9004203846fe402180223c2c210803d022e154c00385d31e2204fc68184531c7200e42de84f90045004671c803d007216f40068dd9002213e4a448dfd027e0112008c007007a174c788844f081638e401c85bd022e00346ec80f9008a057c4238e01108221140de8893114600445628f0d076e11d41e58d4f0c9e0082022c007007a174c7888e39007216f46818153089e102c0068dd901f2057c4238e011082211423890ad11464fc4a7c8ac51a9e099c88a8eb2807b272c08b8e390b9e00f2003ce391e2e170c00389ca804700346ec80f902be52241098dfd027e340a00fc41b004a5eca003c01f000e13e478b800d1bb2141c7868011822e4db2003c00d1bb238e407c803902be2104856883f1056007c08b948908d64ed46fe80a70002001c09f85ed1a06519c1098f0b089258cc06b8c2b2b720a945d98449293a3c34b5b8f850c0a58cc00b88411096210c00685370efa0044011928503063c64a598e7480470b540de81a10376)) (q (ReplayFast.packedGroup 6 0x23c4e4897b12c6382c3c6800509ca31c44934001a3c6239c0ea8143025a04a41ba803d05064d84762815f107e204c016805b07ee00641b78ba11af653346b9940b05da00040388d26801b59f400680291e9a15443ee839300524ad481c83592cfa028cb6887db006217a4253807f008a2c145838b0914d21b345a34045808a3bb46e884ff1b9500c6b3e80308097139464e403180d20302014c0a32cfa00342d391130052478c6b1802b005a17643569115197e07e41c986e9009616843e085812da21f743ed85bd1ad200c402d94170252050403d801906920dbc271866d016a18246638cc905da0ffa05ac985140225bc4e089eb13be1dcc14385f70ea21e44219847d100901ee3a58393014600c4094837500320dbc4bd80c1139e58e44a4405b80f6016c00b80152ece1d7a03dc349077a11bc02d40318732388c1ce83a31d350036b6887db25f240ec15085d90b4e1ab40a7800d0052035a006d2f9054240ec03d814f01ae00c4006805a81475b443ee87db06564f2c14c83910146444c97c40a3ada21f7405a906701461f141c98ff481831f744e840b5ada24e4c19540a3ada2309a050c08f1c4100f67128dcd1b0e00f46a4408f8fb6274c1b4896280ff1064936407dac52527202fc6e912e900d6352842f0405008e41186ff1fb5007e03e801f13020a4c02a871905821e6c01182cd24ea0352011c1172ada045c2a9850d0bd9007e03e805505260b043cd801f004614343444023803e153403e401fa37604b4149807d0f360b0402a85ed0a1a008c8dd80b5006a005c00f905f09ed007e011807d05261e6c16080550bda14348dd8035002e07e47ea8249022e1804151805f003e45fcb8f85ba80bf045ca538cd2806b0a4c0fc8fd50f360b0428680b5003200d4221901120560a8c2dd40358526015406781f91faa09243cd82c10a1a2ecc08b82dd0c3a0f4c01a94e5014243a4b8f805f0e7216ecacd808f0d76030203ec05500fd008e14996bd052645acae5805500fe0a4c16680cf28fa01f43cd82c10526033c16680a309da015412480230a1a584c15282d501b21fb456f8de681b30a4c16682e900fa1e6c16080cf014613b427784f10e720154124802314da14341a68385061a015414980cf0f3604b4a8684472ec60b7431f84d113aa26fc90689bc80fb0a4c16680cf00fa0356a89947c81470b94a3e407d80aa17c4259866300f9015606d80a32d6a015406c823d0bd6035482f967a8147036c14980a309a6536406780e106aa5ff427d8dd28147028c9788f8b01b9036e06d923d099e5bd461740dbad6a036406d80550479036e38296b50582179407440d58b6a13142dd40c1832e2b6a02ac2932d7a036416080d5018203ac06d818f0e8a42ec02a89cb25e213241a740db81821e6c38980eb01820a4c0fc835501aa1a4406d8e41016a12ea06dd3a10661030616080c109aa036c38280e881b703640fc80c101461354264829306aa272c098834e8183035414980eb00aa030406d82cb15b657f40f2977481b703ac02a80c101b20a4c0fc835501aa407c07186df05260d5406c82c1053e4a2c12e80cf026203b202ac29303f20d5406a80d905821e6c1d8874500aa03b40c280da81db42ec01a92f11396130c1a740558f360ec414983551faa01540ba80db825a440a060c79b03f21a5c149835501aa036436f901f0c06038c5ec80db01822b6a075c79b03f21c1438786fb05263f5406a8a2901d642ec06d825c81d71c1416080e98f5a1f8a070c1391f1a077416640d583f20a4c1aa80e1005e03643cd951315b6030406a86df059a046408780e304ba1a5c13c880f02ad038eaa4804b297e14ba060d51305260d547ea82c10f36090c0b58f892e8a1df40cb80c109750386014803105260b043cd86fb0e1e1c1406e8115019a0b4407081f906aa1d0403d825d02d63e2488191b081c30a4c06e811505a200a401880cd0e0a1c2438786fb23a63e240fc879b0906097206ec0d51c81036614980d9059a047416881dd2fed036608b97f70526036c08b80d9084a1b7c0fc825d22d629ec262855681b7075c0e982ca81b340cc067c1e122e5033619283270069032eadf800f03ee5cdc0d986911fde04d42b440c98d8610e486596a90fbe050c4f940c58bba2f3a05fc29b2e7902f68378396817300ac54a40b385f64c7a056c58f139102ae77f8d8f1e05029e36480028143580ca85409b8f2e11b204cc49b1c7a5f2471f4097807e283452d809706f22924b158a3d122629741588416812f296c7c28a570c9a07b401f8a0d000e0d7452496c311ba28f452e86cf2ba9024e3ef96fd12bd023e09885bb219a29c487e82a28117114c28a4025804a3e2497540898d621282043c7dd2f0902161c18a0b000d020e18e896281030c744b5407f942601f62f889ca80ef4c3cb65871880e70b041728b7480db35fc79784031e6d017e27983c480bb027ca43405b985e168403240598ede5c62028c799033d013e3cc82bc808b03641e8404387160c4a020c35f2fa500f604082ec803f146400f403b871619c201ccd0d01bd00de0da933a804f1e5c51a40238a1a2b0a00ec2d91639006e4b7899b12aa0d844fd4011932a183c2c689931ee22632006c0430875001e008801d002201f40108f15001a376400d8d150a063c340118d4f2822535400340238042) (q (ReplayFast.packedGroup 6 0x24fc188894280ff023c03f40839046593c0d7407f80fe1f7c4cd807f01060c545b0838b18ba0d649bf8ab1011f2a640f54083811e0e140418001012a260c64489752a32256a04ac08f01060004aef8974811f09ac03f808326f6240449e89830fee1af49bf8359075a0c74aef927b147501fe04180012f260e240f4808f0d9e09ac9bd89011276260c03f937e811f0004bc980830fbe2612041c0830fbe2742041c08326fe0de4041937f0d4e09ac3678763011e4dec30f893b0c86192403f81e90a89023e353826b0d9e1d8c1c4808f012a2664940895d0c862bf204ac7630c92582448188e32f562572047cc190105022e14893ab1ea206e4063813481071a9c3b1808b0522020c3268b5f096e240a041c08301161a9c1358763011e02549bd861f127624dc49e886111ea3d9c3fb822316f502561c496491545023e225899681075bfc045408184d6020c040899707122a7a045d6c30d4e09ac36787630002020c044831d06ce1d449928a9f07122dea044ca4f08ba2a0a041cc890c9a105c4ae407f8d4e0d64390407b9eb61ee2038cb390d1a1adc04d40638fc200043f4405b93aa1b3c6dc874d0d461e74bc197d10c86193402d8975132e5b9c7f8894323522a9a02dd7830d9e1d3435186ed00b62b3c12896e71fe225341b4823912cd016e367874d0d4645fc1ac931716b6015e2c083852081006605f8687119e07ec00c405386f6001a028d10d00d1011642e8024804300842d08a1a804b014401280210b3a13b4b378fef1ede56fcb6f93332b720e5c345869b0d22011403d85490a96178450484d52176014cbba8b950cbe1984a2c4053a5da36f40ed866f0e7605d2028c0250bca177c7f790f71ee21674adc807100ae1c3c2769333017656f4000966f072e06b2012c59d004a01442f49419024901462ce813702490096012805300a200043f08a99072d0146b93805080a700944398051acde0e5a012c59d00b600944c497932cde267a012c59d00b600940108fef266656e4029813900a2018c4c2838b165e0c54be38ee280c700947b8806326661674adc8fef00a604e402886910d36016c27690912bba09ec03f854907de34dc593966f027a1dd451f8aa712ea3b4a03fd0ab1aa9018e2ce802509da3dc404a95111735016e000863680a3464c19581dd027a2682012c0250b3a17a4a3e854b2bfa3fbc999869b017100962ce85e90a9615249958fef1ee24cccadc869b0d22014cb37812b00b60504af68051004a577202dc43d00a61a4434d97072b723dc402d9533059e4724aee405b947e36ac4ba8ee1089e3b7a010c59d265613b4b378fef1ede1a2c03f80210bda0004bde927b06560e5c0318a3f12ea3b82010c59d00b63fbc34595b9266604bcb3786ed027204f404185e300421eac55395332575020e53f807b216e1f8203fcfef0d361a2c02d86ed0b3a4cac3cc807f02c61784426852e80ff3fbc87b859d00b613b47b7829f0d221a6c34595b92b7e59bc376932b0b7a01c42a485df1376427c26d890d0dda097417091c91af22e843108db727e65fd468b8d59197237a203dc59d2b723dc4276976b0a5e54842f340718b3a13b4bb5852f2a4217a2031cdab0956346a02dc6ed00af16749958f71266604dca0c907f203d011609b94190bd500f61af874d0f2619d2014c75106b61da418a838709ca09ba000c001131e00a44bd87db0b7a274c018c387051a0c543a6835f0682287c86a8875110e246411f83ad075e55dc0e7808d082a4de2014cf4d0002263c2d28001005201148a9803d005200043ed85a10b4a169c3e487dd1872454c090858100620116061868e806300c44aa896f03d20222018c74d2a4a24bc496892711ea238c463803112ce2584b06896480631a8c3a6831d094259940f3867d03d241ec4a9402980021f6c2d08ab90b4a169c2ee87dd00522a9c022838302a6001402b803113c227b450389c312ae25c43b384e50da210cc0f486a705121d4498d40458fb6274c014803d8fb6000455385a10b4a169c3e485d90182271c4da89c912c610d435186d10ece15dc27283a5125e336c4d189cf11ea0014031907a805316842ec915300522724b1783ba8053454c2ee802922b600c600087db187203044a481e904d63dd4ac5820e805300043ed8c390b4216942d387c90ef657247e889d3018226d44e48949057e1a8c0f48f75000a0c1c4934001805200041868d6300621694ae488df010500c67a68028805b0c544be402980020036b688a3e800300042ee8b83207500263748ff480030e4c000800d0fba07e43748ff504c640e40ea83750062578c2f44001801a5b441c987dd0f8a07e47fa826303aa000497c800900520d4c33340298542035a004c3532f36053a000c00d0b4a17642ea80a32da200046968e250052478c4738daf005a3594054800919ae050c050402d827e022c66b40298726028c00687c503f2098c7fa85a50baa1f74333803d0052047a000c00d0f8a0e4c0fc82631fea16942ea80a30fba0004333802d023e00f62a88375016500b60008029827e050400683930f8a3fd43ee86670402028cb68808f19e500062d285d5001a028c1c985bd23c6239c000813f028233d48c384631a8d00060518393001a16948f18d630f8a07e41318ff50b421f042d385d90baa5b443ee87db0b7a00044e380c113a6) (ReplayFast.packedGroup 6 0x55745b689130656271c51f8ef11dfd00a60158029002a00bcb2687af00fe1e5435b90cb10e61b6c3ba890504361cac0f19069009a090c7c88ad8809b19ac9d684230be20524529402b8052006e1328015005e593403f96fd007e244c00d824b005d006e587801a80530054017807f00e25934b7e803f2c7629cc5178b2303d60c7455992f5277a2e04594401580fe00a40158147200e01b42ed802f2dfa0514b26816101ae00541ed804c805700a40b1804f0e5600bc376964d00fe5bf401f802b00fe00bc01f96fd2c9a0144037804f005232f403685db0e561bb4001807d26e6020c040813d0276401c6478a591346114c7a2407d8dda1ba4489832b00fa28fc5468eff1baa3bac6c58ef91ce22de4a828091038e501c412408380fe00bc001803f2c9a01440378029197a01b42ed86ed0b7a4dcc0408ab5058a363469e8ced283e140c52c8f3a8103108c8a2402980a201fc2f8803f0052029466c8002805301fc017804f0e561bb4b2696fd007e00a4001802b8506244c10284eb00f900a6014805100fe00bc2f8806d0b4e1bb4b7e91fd0056136c1998080805301fc017806f2dfa00fcb1d85bd2dae09ac508894d12862aac014894a8103014403f802f0be2593401f84270105013e017806d0b4e01bc028964d00fe5bf43ca90950f4a1ea43428081009d020e52c8228809f1bb42de80891346244c43f832b00fa28fc0418eff1baa3bac6c580db015210342278b350292013c77c97611de102260a38097016d020603f802f2c9a5bf43bb877b00fb0cac3768665147e4fcc782406d80a200bc03f96fd2c761e5410e85eb027a01f43d286850f9e1f5439c877b162e272451f806c80fb01fc017872b0dd21f3a037c02f00fe4432028c02f00fe0142027c09f07a617c2024c5d3005e01fcab083d323fa01bc395904a805f01fc0249007005e268a019c4e7143900be024807f0176030486580070f521cac3d5868b0d0a401c01f802f009e3cac03e96b707ba4c3c59f86390be200cc9e497af16fe000c05389510c8e296451c404f809201fc865803f13aa013c09d8b5900e901b6781855d1bf5013e024802f018201fc2f8804f27960274550404f80fe401c01f806d21f5012603f802f009217c429c837913aa013c060896280930de401f89d5005e030405d807f0292020464b80491b0902060ac837913aa03040408093099a262a040c14906f200fc4ea802f018202ec03f80810d6e02fc79540819e560f74024c0332f5e000c06a8048805f00bc2ac81eb007e275405d8089156200bc25380950102133c262808911d203043958aa50b261b5cbd48a4d142e24ec18e872311564bd4321847b13320f7c8a840898102131426786ed017602244a889a306122b82044c0c10712268c04493bd01b102260bd8a108103030405d807f0112401c1ac89d5009202045268ab10616285a040c0bb0d86129c1c482a7010102262538088812b01fc3d4837901760304253807f212a1dd43d286c50113268c4ea804901e60e242258081a5be254203ac9d1131e112c4a4402f805e2722036c1171a1d00be03f80c7011200bc54c80950bd614e4027c32d131d00be2ce802f219601fc35b804f018e022401f80c9017616f43ce81cb01025b2c26a85d30bb6033c03a806d22262d9c18e80db2116119c0af8841119615f2036c07f0bb61adc86580cf00ea174c269859d2dfa16f44f9814f21ee3efc7f18b6700da119ca6681bd0636486c06dccff08aa3baa067c07f0286203c4f940c588aa3372040c59d0192072c03f86b7007e02ec3ca80810be25adc1e986df13d23caa040d0cb0d6e01fc09e814901b627ca017c0c7005e02542ce85db0101025603f9111027a2472040c0c9039602ec044807f2dfa020409e8139027624742eb8f2b07ba4c3c59f93c916de114c06240818192072c05d807f019e052404087a50d1615bc5898f2a81031cc406d856e805f031c017807f019e0d6454c80bb007e5bf404a402f8176031c064803f01ba00bc2ce807f0396020405d80c7019200fc0448a9901ba00bc2cf859d01c2364403f96fd01aa000a015c0330056136a070c1cb0b02048407088fb02ae0d644cd82892d220cf2070c07f010317c4b5b83d321f6050c795402f953202ec01f807f2dfa56fc48e835901c200bc0ce80812b8a2822070c07f0bda17ac07080e314f642647b883fa81c701fcadf8a99017600fc04480e9072e0e3407140e983ee5bf4ae281b303e240bc5ec86912d39038e03f85eb0a723c8419697c681c301fc48e8359153200fc05d807f01035bf404040dd80fe037488881411239037603f96fd153202ec064803f0b3e025cb1a80cf06b2025602480818102025206dd5ff1e55025e08b84fc811300fc03f96fd127e01fcb7e8a9912ba02ec03f96fd019200fc54c80930112025c93b80d986122582044c62301aa02544808088812f01fcb7e896e812701fc0498096819300fc03f87630d8610e44f997870b02401cb7e80bb0192050cb5384a71532012414a834501ab09ac04a40cf8f525d643d540c7807e01fcb7e8a990176217a060c07f2df902feb7c83dd2aaa01da05dc07f227902e6324833680ff01fc05ac00113a902ce13586cf127624f447a87f71ff25a0c5af40a3889611740e5407f807e01fa050c6430c924a044b6407f80fe252204ac9510c9a)))) (q (q (ReplayFast.packedGroup 6 0x48cc1d6817704ca09d2047c1e90d620da41068f92809301d4003400380060122044c0031119021e001875a810b000c671406580060192041c003185d0206001940480ff000c523407d80062bda03bc00325b901d600187e280c7000c031407380062782038c003138501be001898680db000c4f640698006274a033c0031339017e0018a0280bb000c4b840558006255a028c00313f9013e001875e807f3d540fe845b20ba0d5a00fc6df003d00ae089814511ee5cd200fc00306f600fc0c486bb052200ac3cd81f322de01541aa862b0fc6404459c801f1ffe01ca015c00306f600fc0c986bb05221f8c027805116ea57245728279271a1eec02e84270055017639a8a7d05f90146001803f0fc60dec19391cb271a01743dd404f800600fc3f1837b0d761dfc027832700a2126432e83190e210146001804f0fc61aec38b8ceb019a027c8e5404f85222dd4ae4964a807f0dec001868f072a1decb8296730db61e5c1608e45148a3f44161803f043e019c116941b186100fe0618154805f1dec989402780024434001802f13a2274c0008069138e244c374897b0682009c4c7403583ea2732013c39323e641547fa85a7004d00be00189d30db6021c4d1803f005e00d201fc5a1067d00d64c78873138e0004825877b00670d044bd402f80024152014c0010b4e4152013d5492a2217c200ac27d20460fd42d182f680230214001c003004e258a001d6491346000c4e480150335003e1c4898a8007009c4b1803f000600544e5800f00660b04b7e96492c825c6c26b8225002260c48ca97af17ce013c7614011802a00443e4854d10f5004600a81a8800700544e5802906fe00440018972802300cc014837f00222a6401f80151396003c2c69031126e3d9c013893f12ba0c248ba895f02421db2008c01513962714008896080534dfc54c803f001e00cc00a86f5005216e40178959133e27fc9de8972805f2a6401f80151396003c0198027127e25744b08309169a257c49b886b25c100a600a86f526fe2a6401f89cb00665d5442f8011127e25744b0830912bd003e0078035005e0142007c00f0b5600d401483850066005401f837f120a272c001896f12ba25944b0893f0da212b41c388e51ff2256c4b5890301421af43ac935f11da248c4b6403586f200a601482c12abe003c0198015153249ec37a8c192c821adc01a868f0186153426b822517ce3c3c14e8dfe806b2a6401f8033002a0894575898f0f260e1c0f48985130625e401a8976805f003c01980150b7221744ba4029801e4dfc1c28033002a272c54c802727b225844b585ab2b422594472896e801f00bc02f8b7d0d6e0e1454c95bf12ea003c36f802880bf00bc1c28033002a2a6402f89752b7e5cb400781b303ee1a14aee405f805e00541c289cb00665d5426b803f20f25c1c2a686fd30625444bd79400805f0de4017806d070a25d402f96d8805f0de4348806d070a00544ba87d70faa4d1c39c87d90ad62bd409e802f0dfa01a412a898480db3d341bc802706fe4f62026c69b0d22111422197372cb2405427a8600806700cc54c898e80672a64026803300da49ec35b9649007e256403a894480db0134013803f127d00ce01f8f71004e10fc2d68a552f6215b43ec893f0e8e00544e5803f252e1534b248c1906fe2c4c03686fd11f641d41b68033162a0ea40628e4680db0dfc09c8f4d2575013601f8f71004e10fc00a835d009a16b4bd89087139615342b68747070a04848ba8f79110a258c60c837f162a0564c188f8d02720ebc186824e809b10fc03686b724f60134464406d9ee2009c00a806d01461bd44b9406d804e005437a896e809b2a640268051804e4f62026c027024200bc7b880150dea2a6401f893f12e601342c58964809b47a449b8f6722ea2572024c7e30ef25c12017c0151395009e00a8003139500661b3826b0765000e001802f00921bb401f831d0ea21e544a4804f0d4e322401389cd139e1af43ac95df0dc21ddc620898f2e12435c1c281771ea218941dc801929390126001802f002a0c74026805100923bfc2a690c50652600a024c04913a10146028802e809b000c017831d009a01463ec89d0809b0054baf8ef90b96465c77f4049802a0ca45f340278eca02e2001c02f054a0cac2528049002a0a94b59802f06561dec16a8beb27964f2401f879520ce082cb61804d00a2000c3d087a3144e14a40728fa309be3a7423885af004e2f9c6fb85051b8a3504499815b04c1014601f804e809b005483396b317d64f2c9e4804d009f33644e8404d9d5a384c5f385d10b5e52c2024c2a5184e00be00889d48053292c0fb9736802300a42ac81eb002213344c74029802213344c78a991391004601f894913aa004418e8029011e263a014c389219100464ea80150052183c2e3858b065a272454c8011132100a63b183a90746057418e875123d224e443688e31eba5eac2a18643039e00a47fb8177055e0acc145978c80530e8c8f48939126e3d9c436831d075200fc4a489cd25ea4bfc5bb801b8466263a00ac01b002a274200dc01b005200bcb26807f2dfa00fc3ca86b70db6133c26a807713d2244c19589a3147e036a015d4590e0619aa00dc029005e593403f96fd007e58ec3ca80a52ace006c35b88730db61dd448284cf098a41143958243009227a440196370bb6) (q (ReplayFast.packedGroup 6 0xe147fd8939126e24f4436887711c61fd43fb83af075a00dc039806f00aa017414391e10ea22c2c7b482690a7e002a019d7d72cde1564007803300e600e435886af129201844d24033936a402449d88ef006626d42ac800f0d3e1ad401c805110fa0e3c02f4039936a1d3403880010f3e249c7ac89d50ec61b5cbd480571fe100ce0998748805f003c038800113de00e44da86d7005e542400989b6805f1ac435786a9129a269c4f3823901bd003e0198069001e011c4da89c7139201144ea9313005e009c025897b04ca09e44a49307131d011635786d70b2a0112023d277139101160389508806701a4439803180262752007c0691392003c35c84cf08725a9c038800702862322007c00f0b7a26cc989802f009625dc018898a801f49dc01989b5001e249c7ac900900262692007c03300e2001c3b1874d166e25141ba837b001e262cacb895e806726d436b8763099e1ae4b53924126565f948a684d10b021ed449b87f51eea01ac4a440178ece01c43a68ea9071655dc8db83152faa2d5c03b8323082a073c280808d051d004e0198013004a005c4e4897b071626d4be68035126e0eec3fa8061006f3dd44a440178066004c01289c9002e00cc00980250b7a273c023898f12f63aa401b803997f6020a01bc9370fea25ec1c5807113a2382c0418963007202cc4a440178066168c009801507ea06d401b852f09e2462c03185ea8027004c01983d5002e273a009c017139e004c1c78035008a5a8c04e89c0802f00cc00980470da61dac2ac80710106263c03089490d62005c4da8593262e1d54b4c8962802f004c2ac80830066011c4c782a9002d011e36986270ab20cd41c48047009e2524ac78082808b2734022838900e22dc40404045802e01144c64081806626d41ea89ce806b156403885930106263c1c4872904b200f4493894912c6438c01a404f8ab201c44da85930106263c4e7838904b200f45b88949006a258a022c0710026273487189271eb20e3c3b1957f012a5c4c0404017939a263c019807121c6249c7ac8095070a026414c85a30f021314027869503fe479c1ab91b9027a17a42888a6680272724044809f0b021e0401980710f324cac02284ed0e9a56fc7f78f6f1f1e4ccc345804f014a039c00980a7002e18840c3818b0666252418186b10ec60e148148dcf1fe1005e7ed843d0bf9004e34d8013002e56ec30b852c814f13b43cc8f8f0c2e5712052c6910d361e0429b85310a9243cc0db975c8147262c6b589aa813f2724019933302420f1c4c74089806659bc4e44033810a022427680328113272c04f89371ece1fd44c783890aea24944e4812109da022204fc085139613b404f8389169a26342d490ec813f4094ae389cf1eda26d204ec6a30d9e1d343b197d1131d02664e8807100c6001c1ba89491eea249c7ac93572f0619241194097871e277204ac2d5204a08ca047c931127a3d9203bd7c100e301c41b5894880e301dc0388061134615dc04789c880ef01dc047807c80ef01c404a8039011e0dac03b409580e20da41b580df127d00e601c9166811f01c41ac917e80e30d7c4c74015898a005200ec31506820072033cf6b125e24b4493886110da3de404792fe807b30d449b8363244241f47b2402d8096470200eca1f0ed21d341af8387051a4354432803d10ea221c58182df075e0eb40578b8d02ba0704139400d801a4d1c00e8084801b003400e85b3005a4d2c019d17b00c900b6034898f0f2e00cc04a800d003a1f041af802d0b66272c1a085790a7a1d343b389772da61cdc0908565128226c4058828504e228fa016c07312fa26441c3874d06be219486a894b110e246456889e4801b01c40198095003a272c3cb87d700061ce4006806700e625f40168991070e287c3a68ee30a722194b05894b15a20262033c01d1396025c0378067062a0e1c29e8f1f06423b8a04bc01d1396025c2ba85791326458c4c54097868215e44bb857522c625fa038c033003a272c2c087d70006003404b858900e225e41a0898c812f01cc4be802d13221d3450f835f070e43542e384b0812b018c019c01d209e1f443bc803317ce27444e789c7136a1efc03440338faa1f443bc801d209e272c5f389cf138e26d42a683e11e6e557494d8f3f0c5a12a44d1401d80023aec4898205003a271c0348033131d01fe1b2854080db012c000901c80970e4c00ec00d012e00042de877b0ef21cecb5e92f90aa2028c00e81432da204f40a08a3f1ab63534716918719fd0076a889115172900364e5801d0096003429e8094801b1dec4a0877b0ec201bc3a68f75125a238c00687888097012c00e80950ef61cec8ef97310f961f0c0368f470b0625fa036c77b0ef236ea025c7790a99007600e87390af215d44d1917b1391007604e87cb0ef61de439d801d0aa247aa00ec0a3013e02743e087cb012a1dec3bb873b003a3e2481e807f18ca3184036853d00960172051c77b0e765b3c195409f8e7604c497c409d812a1de404e87c3013e14f488c409f812a1ce42c4858300e25d4c036409da08202543bb805f00da17dc3c884e5275e5b4402e409780021c7a04ac0950ef61de439d96bd25f20dc40a0832b09d2154404b8d8b281e375204bc001139502563bc80730ef21cec97c81310aea275a049c763125a24e48aa943480732ab401c4091861e) (ReplayFast.packedGroup 6 0x3dac4a44007802a00944ea86cf00d21a8c008807116b65e0c3b195090716006c00380a112b5001e03486a3008224c43fb892d11c616040388063000e005418e8f5d0a7217ac0ac801906ea252200dc06900e21a8c3679509002a2d6cbc186490c9a0e2c3b180110e9a018c01289cb0c1e2d945a080510b6226d455d8055012d0056000898e802300044c7806900e20dc400380152cea007405a80110106011c030887711c600dc49389311eb23de43fb801a803b016c00ad6d106e200cc03440118eba02b401489d4801f01a401789928003003c00080150022252419a8069016a00d44da958f0775003e00789c88003000403a80148003003c00a80010109005600a891313aa00444a4806900e2001c1bd802b12c5003e0118069003a003c94189271ef224bc47a80150022252419a801f1396009c0dc8039007a598c7b78121006204d201ed2810c86585c37281b90efe1e6403489b51f22452c36a939d0242028c4d9403987aa00e2013c01f1396008c034801d001e4a0c4938f79002a009c7b88038804f01a43518755004e275201cc59d2666032c0908031870a47ba013c389185a012c4ee401f80460074034879900222524013871d136a007c4ea402780d201c400780230b7a48ec0038011129207bc00e8799002a0cd401389b5087e1bac5208a372b8a00c47a892d907e202f424a937d00f224aa018c0690d461d5401885792fbe26ca018c069140a30b47b889dc804f01a4941892f11ea1bc400f864325025fe2011c00f00460052007c01500222524007877b072a0174026400f8022252404f801d00d2156401389cb001e02d4015c2890eaa01c41c48436804f0074008894900de01a40f78715136a609400fc3890b1a00f200ec015002225240348071003a009c4e5801f013e15e44af401f80de0a4442e837b003e0b44024854d01a61a3c2799085013600ac2b18b14804f00744b18559001e0054008894901720a4404e8021124e3d6400a8011129202d41c487630f721604ae695be804301a403890e31ec226aa00ec96300d201c4008894906f600e200ac069002a25ec86a8887003a00444a4807103de008401385bd0aea01f44b386c700d600fc434886d1ef224b433b9076804f00c4034801512f643544438387003a01c451f83ad04ca009c4e54021806201a400a897b21aa221c1c3801d00e2156402289cb147e00041d7800f02b20082022c03100222524397808680635e4c4bd401d92f65e4c0348071002225241bd80070062272c0348063003900c60348071002225240008052802b1d340344011802200540188068802b004400a89cb00d227544e383890b160cea008c069002a07a435880110e9a3dd4432892f125a25ec45c88e3004601cc34784e300d21d343cb83951e9a01142c089cf0eca017c5f382f5138d017ea479347136a35c44e4402380c6244a008c96304020cd403480110eaa019c0be886512f6018c00180991399005600a8001004e0994983891312f5005603480150fca275200ac069002a26d412c89d4802b2754011801500d23dd44938f791eb201c41c497d312160484b31875c8047273c0348b3313a9000e4e7806912923dac4938f79054a000c0088023016a1acc4c7405b810201a2011c0691ed61d9418e80b1124e3de43aa807500e62f9c4c792ff05120e14a479347136a01fc4e4400380d225243b2831d0162000c5f3806912923dac3b289271eb2002c0178023136a00a44ea875d20e1008e036805a80071d9403489491ed6249c7ac8003136a008c036800b005e016eabf89d4804726d403489491ed6249c7ac89cb169a008c04285ab13a9008e4da806912923dac4938f5913962d34011802d00e9008e04489d480075c4403489491ed6249c7ac8023000616042d7907113a9000e18e806912923dac4e58765016214e449887f7054a01c4001805b00f9000e001832b17d65b1c03a8662800702ac11a800302b2608a011c0770f3601a44a48f6b125a238c3b297ab0c860c7405885392a5624c43fb82a500e2168c0618057012a0cac2f481590766099454280a7011602cc02f8023245a186c4d5409580d225247b589310fee0a943c0829900ae168c0348071012a05640b18161075e0ecc1c28265060a022c0598b9106ad025603485ef0103004c05a404d83de1e6404a8081015e02a403780b7150a490464d804d194602ea012c6ed004900e637680388017002c4e84015802a2742017c02f13a1003e00789d081872fec4e840c1898e2742048c09113a100ae01589d0803f007c4e840238046274204dc09b13a102fe13a89d081775cfc4e840b9ad5e274205bcad113a102ce34989d0815f42444e840a993b22742053c46513a102963e989d0813f1d0c4e8409d992a274204cd6a313a1025638989d081271bfc4e8408baa8e2742044d31d13a1018e376806281031b7c4e840778dba2742039c6db13a101be35d89d080bf1ad44e8405d84f2274202dc4bf13a1015e26289d080ab1e6421f8a912e220042028c58700b5013e2c987bc809701c4814404780e2024a010c00100410116160808a80130e4c004404180e250d201fc35b04fd00e60318006806701c402440258096018c80e401b800227544e3801720e2010400d400b8ab2003c00089d50ec600cc01297d7136a1b5cb3c813122fe0dc401f8359147e))) (q (ReplayFast.packedGroup 4 0x2342b08b0d09ca1962002c01505320b8c000400380060014004c01100020054034967901be60ec4f740058022000400a80690e9a001c038878d0f5e1d8cb3c837501be0014024802f0aee25dc143838b0032488c048855b2335000e003801500020304039805d005a0e4c00484930019000600a80070026000c1c780070026000c00d806912923dd44938f59002a1d346dc8001136a003cabf8b4d00b225fc00589ca801f006c4ea400180d23dd449688e31b725eac32191d3002e27540008007002a01a47ba892d11c63d7c4e5800b001e249c7ac879b0b2215dcbea897703f2024a00bc0691eea24b44718db91eba5eac20a887713c6007c4be85bd07160a1c01d8abd0086094a009c01b00d200444a48f7512621fdc4938f59125a238c43b874d12e61d8c0098a3f12b61e1c7548059002e190c5574013802201a44a48f75124e006c4b980152de647b44b381210cf6004c4b2401b80d200444a48f75125a238c00a874d000e01cc00d89cb003a15e47af8ab70aea257c51f89672daa45ea00ec015002200744b28393002201a400d89cb000e01cc9a380d0803b008c00a800700e6000c00e838f0019008e00d801f802a1e6c00381f90126019200ec3930029006e0368014803301a43aa838b000e01c4bea808f126e21c43fb87f50122) (q (ReplayFast.packedGroup 2 0x540f9879b002201a40388003053200141ba846901be477c0248385063a002c03b8057014a002491183ad04ca02fc542818b0c86008489b92a48013000c00280088017001c001800500020054b3c806900e20dd4024802f0b7a0a64894812123be0e143a689b513aa0c7403887630b265efc03d86d7009e) (ReplayFast.packedGroup 0 0x22258c003800100de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36480 : (runProg 6 (evenMask 217) (s36480,get4 s36480 0) p36480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h64 h78 h79 h87 h96 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4081 u15 15) u42 42) u79 79) u106 106)
  have u66 := (R (R (R (R Z4082 u15 15) u42 42) u79 79) u106 106)
  have u3 := (R (R (R (R Z4083 u15 15) u42 42) u79 79) u106 106)
  have u67 := (R (R (R (R Z4084 u15 15) u42 42) u79 79) u106 106)
  have u60 := (R (R (R (R (R Z5018 u15 15) u42 42) u79 79) u106 106) u124 124)
  have good : Claims4 f s36480 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R (R Z5047 u15 15) u79 79),Z1076,Z1076⟩,⟨Z1818,Z6326,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7386,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3596,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1224,Z5404,Z1224,Z1224⟩,⟨Z2005,Z6562,Z2005,Z2005⟩,⟨(R u53 Z2732 53),Z7578,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3827,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1388,(R (R Z5754 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2196,Z6839,Z2196,Z2196⟩,⟨Z2897,Z7730,Z2897,Z2897⟩⟩,⟨⟨(R Z887 u2 2),(R (R Z4959 u15 15) u79 79),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u78 Z1546 78),Z6034,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2401,(R Z7117 u64 64),Z2401,Z2401⟩,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3413,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1115,Z5142,Z1115,Z1115⟩,⟨(R u68 Z1859 68),Z6394,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2609,Z7434,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z377 68),Z3645,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),Z5524,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2027,Z6634,Z2027,Z2027⟩,⟨(R u53 Z2754 53),Z7638,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z599,Z3863,Z599,Z599⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z5774 u42 42) u106 106),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2228,Z6898,Z2228,Z2228⟩,⟨(R u57 Z2920 57),(R Z7795 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z926,(R (R Z4991 u15 15) u79 79),Z926,Z926⟩,⟨(R u32 Z1612 32),Z6106,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2430,(R Z7166 u64 64),Z2430,Z2430⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3470,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u87 Z1158 87),Z5318,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1913 117),Z6454,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2665,(R Z7460 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z3729,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1327,Z5658,Z1327,Z1327⟩,⟨Z2061,Z6728,Z2061,Z2061⟩,⟨(R u117 Z2786 117),(R Z7672 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4906 u15 15) u79 79),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1472,Z5817,Z1472,Z1472⟩,⟨(R u60 Z2252 60),Z6977,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u121 Z2941 121),Z7840,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5008 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1700 65),Z6178,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u46 Z2456 46),(R Z7226 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3243⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3531,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u87 Z1180 87),Z5365,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1966,(R Z6529 u64 64),Z1966,Z1966⟩,⟨Z2704,Z7486,Z2704,Z2704⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z3776,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1364,(R (R Z5711 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2082,Z6791,Z2082,Z2082⟩,⟨(R u117 Z2843 117),Z7699,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4941 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1505,Z5970,Z1505,Z1505⟩,⟨Z2321,Z7056,Z2321,Z2321⟩,Z2999⟩,⟨⟨(R u68 Z1013 68),(R (R Z5027 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,Z6253,Z1782,Z1782⟩,⟨Z2498,Z7281,Z2498,Z2498⟩,(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1090,(R (R Z5053 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u4 Z1828 4),(R Z6346 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2580,(R Z7410 u64 64),Z2580,Z2580⟩⟩,⟨⟨(R u4 Z346 4),Z3616,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5443,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2010,Z6574,Z2010,Z2010⟩,⟨(R u117 Z2739 117),Z7595,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3831,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1392,(R (R Z5759 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2210,Z6866,Z2210,Z2210⟩,⟨Z2902,(R Z7740 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z895,(R (R Z4965 u15 15) u79 79),Z895,Z895⟩,⟨(R u32 Z1557 32),Z6050,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2406,Z7126,Z2406,Z2406⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3420,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1119,(R (R Z5150 u42 42) u106 106),Z1119,Z1119⟩,⟨(R u68 Z1864 68),Z6409,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2623,Z7441,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z389 1),Z3683,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,Z5536,Z1300,Z1300⟩,⟨Z2032,Z6654,Z2032,Z2032⟩,⟨(R u53 Z2758 53),Z7645,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3874,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1441 u96 96),(R (R Z5779 u42 42) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2234,Z6914,Z2234,Z2234⟩,⟨(R u57 Z2929 57),Z7806,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R (R Z4995 u15 15) u79 79),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R u32 Z1620 32),Z6122,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2438,Z7176,Z2438,Z2438⟩,(R Z3207 u110 110)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3488,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1163 87),Z5328,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1924,Z6482,Z1924,Z1924⟩,⟨(R u60 Z2671 60),Z7465,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z3735,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1335,(R (R Z5665 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2066,Z6743,Z2066,Z2066⟩,⟨Z2805,(R Z7677 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R (R Z4911 u15 15) u42 42) u79 79) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1479,Z5837,Z1479,Z1479⟩,⟨Z2273,Z6986,Z2273,Z2273⟩,⟨(R u121 Z2945 121),(R Z7848 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R (R Z5013 u15 15) u42 42) u79 79) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1734 u2 2) u42 42),Z6193,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨Z2463,Z7238,Z2463,Z2463⟩,Z3247⟩⟩,⟨⟨⟨(R u78 Z269 78),Z3563,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1196 32),(R (R Z5373 u42 42) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1973,Z6534,Z1973,Z1973⟩,⟨Z2715,Z7510,Z2715,Z2715⟩⟩,⟨⟨Z535,Z3784,Z535,Z535⟩,⟨Z1372,Z5717,Z1372,Z1372⟩,⟨(R u57 Z2100 57),(R Z6817 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7706,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4945 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1513 32),Z5986,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2342 u110 110),Z7079,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5031 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1790 u3 3),Z6270,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R Z2502 u110 110),(R Z7292 u64 64),(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3380,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R (R Z5078 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u4 Z1836 4),Z6361,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2598,Z7423,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z353 4),Z3632,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),(R (R Z5466 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2016,(R Z6600 u64 64),Z2016,Z2016⟩,⟨(R u117 Z2744 117),(R Z7617 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3839,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u60 Z1398 60),(R (R Z5764 u42 42) u106 106),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2219,(R Z6873 u64 64),Z2219,Z2219⟩,⟨Z2906,(R Z7758 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z903,(R (R Z4970 u15 15) u79 79),Z903,Z903⟩,⟨Z1592,Z6070,Z1592,Z1592⟩,⟨Z2413,Z7132,Z2413,Z2413⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3427,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R (R Z5155 u42 42) u106 106),Z1123,Z1123⟩,⟨(R u53 Z1879 53),Z6422,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2645,Z7447,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z405 1),Z3690,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1311,(R (R Z5545 u42 42) u106 106),Z1311,Z1311⟩,⟨Z2044,Z6682,Z2044,Z2044⟩,⟨(R u53 Z2762 53),Z7650,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3879,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5789,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2238,Z6941,Z2238,Z2238⟩,⟨(R u121 Z2933 121),(R Z7817 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u87 Z950 87),(R (R Z5000 u15 15) u79 79),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6138,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2448,Z7194,Z2448,Z2448⟩,Z3230⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3495,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1167 87),Z5338,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1937,Z6493,Z1937,Z1937⟩,⟨(R u60 Z2680 60),Z7472,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u78 Z467 78),Z3749,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1339,(R (R Z5670 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2071,Z6761,Z2071,Z2071⟩,⟨(R u53 Z2809 53),(R Z7687 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4915 u15 15) u79 79),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1496,Z5852,Z1496,Z1496⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7021 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z5017 u15 15) u42 42) u79 79) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1744,Z6210,Z1744,Z1744⟩,⟨Z2472,Z7245,Z2472,Z2472⟩,Z3259⟩⟩,⟨⟨⟨(R (R (R Z302 u3 3) u15 15) u23 23),Z3570,(R (R (R Z302 u3 3) u15 15) u23 23),(R (R (R Z302 u3 3) u15 15) u23 23)⟩,⟨(R u32 Z1202 32),(R (R Z5377 u42 42) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1977,Z6542,Z1977,Z1977⟩,⟨(R u53 Z2721 53),(R Z7521 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z3793,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1376,Z5725,Z1376,Z1376⟩,⟨(R u121 Z2125 121),(R Z6828 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2880 u64 64),(R Z7717 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4950 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1532 78),Z5998,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2347,Z7089,Z2347,Z2347⟩,(R u57 Z3013 57)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5036 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1803,Z6298,Z1803,Z1803⟩,⟨(R Z2506 u110 110),Z7305,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3386,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1108,Z5113,Z1108,Z1108⟩,⟨(R u68 Z1851 68),Z6374,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2602,Z7429,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z367 68),Z3639,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1274 121),Z5494,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2023,Z6618,Z2023,Z2023⟩,⟨(R u117 Z2749 117),(R Z7626 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3859,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u60 Z1404 60),(R (R Z5769 u42 42) u106 106),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2223,Z6886,Z2223,Z2223⟩,⟨Z2910,(R Z7768 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z914 u66 66),(R (R Z4974 u15 15) u79 79),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u32 Z1607 32),Z6090,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2424 u15 15),(R Z7157 u64 64),(R Z2424 u15 15),(R Z2424 u15 15)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3443,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,Z5183,Z1127,Z1127⟩,⟨(R u117 Z1905 117),Z6442,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2660,(R Z7452 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z422 65),Z3719,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1320,Z5564,Z1320,Z1320⟩,⟨Z2055,Z6713,Z2055,Z2055⟩,⟨(R u117 Z2782 117),(R Z7659 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3883,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1459,Z5801,Z1459,Z1459⟩,⟨Z2242,Z6968,Z2242,Z2242⟩,⟨(R u121 Z2937 121),(R Z7831 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5004 u15 15) u79 79),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u65 Z1689 65),Z6158,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u79 79),(R Z7201 u64 64),(R Z2452 u79 79),(R Z2452 u79 79)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3505,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u87 Z1176 87),Z5358,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1954,Z6502,Z1954,Z1954⟩,⟨Z2693,Z7477,Z2693,Z2693⟩⟩,⟨⟨Z493,Z3756,Z493,Z493⟩,⟨Z1347,Z5698,Z1347,Z1347⟩,⟨Z2078,Z6785,Z2078,Z2078⟩,⟨(R u117 Z2833 117),Z7694,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z758,(R (R Z4920 u15 15) u79 79),Z758,Z758⟩,⟨Z1500,Z5954,Z1500,Z1500⟩,⟨Z2295,(R Z7036 u64 64),Z2295,Z2295⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5022 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1762 u66 66) u106 106),Z6238,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2488,(R Z7256 u64 64),Z2488,Z2488⟩,Z3292⟩⟩,⟨⟨⟨(R u87 Z323 87),Z3589,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u87 Z1212 87),Z5384,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1995,Z6550,Z1995,Z1995⟩,⟨(R u53 Z2726 53),(R Z7566 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3803,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1381,Z5738,Z1381,Z1381⟩,⟨Z2189,Z6832,Z2189,Z2189⟩,⟨Z2892,(R Z7722 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z877,(R (R Z4955 u15 15) u79 79),Z877,Z877⟩,⟨(R u78 Z1536 78),Z6018,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u46 Z2362 46),Z7110,(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5042 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1814 u67 67),Z6310,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7342 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3357,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1081,(R (R Z5049 u15 15) u79 79),Z1081,Z1081⟩,⟨(R u4 Z1822 4),Z6330,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7387 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3613,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1234 u96 96),Z5407,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2007,(R Z6565 u64 64),Z2007,Z2007⟩,⟨(R u53 Z2736 53),Z7586,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3828,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1389,(R (R Z5755 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2198,(R Z6847 u64 64),Z2198,Z2198⟩,⟨Z2898,(R Z7731 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R Z888 u2 2),(R (R Z4960 u15 15) u79 79),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R Z1548 u96 96),Z6038,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2402,Z7119,Z2402,Z2402⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3415,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1116,Z5143,Z1116,Z1116⟩,⟨(R u68 Z1860 68),(R Z6398 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2610,Z7435,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z378 68),Z3647,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1282,Z5526,Z1282,Z1282⟩,⟨Z2028,Z6642,Z2028,Z2028⟩,⟨(R u53 Z2755 53),Z7640,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3866,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R Z5775 u42 42) u106 106),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2230,Z6899,Z2230,Z2230⟩,⟨(R u57 Z2922 57),Z7797,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R (R (R Z4992 u15 15) u42 42) u79 79) u106 106),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u32 Z1614 32),Z6110,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2432,Z7170,Z2432,Z2432⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3471,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1160 87),Z5319,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u117 Z1914 117),Z6462,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2666,Z7461,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z3730,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z5661,Z1328,Z1328⟩,⟨Z2062,(R Z6730 u64 64),Z2062,Z2062⟩,⟨(R u117 Z2787 117),Z7673,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4907 u15 15) u79 79),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1473,Z5821,Z1473,Z1473⟩,⟨(R u60 Z2259 60),(R Z6981 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u121 Z2942 121),(R Z7841 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5010 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1703 65),Z6182,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u46 Z2458 46),Z7227,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3244⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3534,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1181 87),Z5367,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1969,(R Z6530 u64 64),Z1969,Z1969⟩,⟨Z2705,(R Z7487 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z3778,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1366,(R (R Z5712 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2083,(R Z6792 u64 64),Z2083,Z2083⟩,⟨(R u117 Z2844 117),Z7702,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R (R Z4942 u15 15) u42 42) u79 79) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1507,Z5974,Z1507,Z1507⟩,⟨Z2332,Z7070,Z2332,Z2332⟩,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5028 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1787 u3 3),Z6254,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2499,(R Z7282 u64 64),Z2499,Z2499⟩,(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3375,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1093,Z5074,Z1093,Z1093⟩,⟨(R u4 Z1831 4),Z6350,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2581,Z7412,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z347 4),Z3617,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1245 57),(R (R Z5444 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2012,Z6578,Z2012,Z2012⟩,⟨(R u117 Z2740 117),(R Z7596 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3833,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1393,(R (R Z5761 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2212,(R Z6868 u64 64),Z2212,Z2212⟩,⟨Z2903,(R Z7747 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z897,(R (R Z4967 u15 15) u79 79),Z897,Z897⟩,⟨(R u32 Z1560 32),Z6054,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2407,(R Z7127 u64 64),Z2407,Z2407⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3422,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1120,(R (R Z5151 u42 42) u106 106),Z1120,Z1120⟩,⟨Z1865,Z6410,Z1865,Z1865⟩,⟨Z2634,Z7442,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z392 1),Z3684,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R (R Z5542 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2033,Z6662,Z2033,Z2033⟩,⟨(R u53 Z2759 53),Z7646,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3875,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5781 u42 42) u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2235,Z6934,Z2235,Z2235⟩,⟨(R u121 Z2930 121),(R Z7807 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z4996 u15 15) u79 79),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u32 Z1623 32),Z6126,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2439,(R Z7187 u64 64),Z2439,Z2439⟩,(R Z3208 u110 110)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3489,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1164 87),Z5329,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1928,Z6486,Z1928,Z1928⟩,⟨(R u60 Z2675 60),Z7466,(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),Z3743,(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1336,(R (R Z5666 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2067,Z6745,Z2067,Z2067⟩,⟨Z2806,Z7679,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4912 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1485,Z5838,Z1485,Z1485⟩,⟨Z2275,Z6989,Z2275,Z2275⟩,⟨Z2946,(R Z7852 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R (R Z5014 u15 15) u42 42) u79 79) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1735 u2 2),Z6194,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u46 Z2465 46),Z7241,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3256⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3564,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u32 Z1197 32),(R (R Z5374 u42 42) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z1974 u110 110),Z6537,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2716 u124 124),(R Z7511 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z3786,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1373,Z5718,Z1373,Z1373⟩,⟨(R u57 Z2102 57),Z6821,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7711 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4946 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1515 32),Z5989,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2344 u110 110),Z7080,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u53 Z1041 53),(R (R Z5032 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1791 u3 3),Z6274,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2503 u110 110),Z7295,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,Z5081,Z1104,Z1104⟩,⟨(R u4 Z1837 4),Z6362,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2599,Z7424,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z361 68),Z3633,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R (R Z5467 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2018,Z6602,Z2018,Z2018⟩,⟨(R u117 Z2745 117),Z7620,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3841,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1399 32),(R (R Z5766 u42 42) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2220,(R Z6877 u64 64),Z2220,Z2220⟩,⟨Z2907,Z7760,Z2907,Z2907⟩⟩,⟨⟨Z908,(R (R Z4971 u15 15) u79 79),Z908,Z908⟩,⟨(R u87 Z1594 87),Z6074,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2415,Z7135,Z2415,Z2415⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3428,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R (R Z5156 u42 42) u106 106),Z1124,Z1124⟩,⟨(R u53 Z1885 53),Z6426,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2648,Z7448,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z415 65),Z3691,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1314,(R (R Z5547 u42 42) u106 106),Z1314,Z1314⟩,⟨Z2046,(R Z6686 u64 64),Z2046,Z2046⟩,⟨(R u53 Z2763 53),(R Z7651 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z644,Z3880,Z644,Z644⟩,⟨(R (R Z1446 u96 96) u124 124),Z5794,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2239,Z6943,Z2239,Z2239⟩,⟨(R u121 Z2934 121),Z7821,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u87 Z954 87),(R (R Z5001 u15 15) u79 79),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6142,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2449 u79 79),Z7196,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3231⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3498,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1169 87),Z5352,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u46 Z1939 46),Z6494,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u60 Z2681 60),(R Z7473 u64 64),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u78 Z472 78),Z3750,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1340,(R (R Z5671 u42 42) u106 106),Z1340,Z1340⟩,⟨Z2073,Z6762,Z2073,Z2073⟩,⟨(R u53 Z2817 53),Z7688,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4916 u15 15) u79 79),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1497,Z5855,Z1497,Z1497⟩,⟨(R (R Z2292 u106 106) u124 124),Z7025,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z999 68),(R (R (R (R Z5019 u15 15) u42 42) u79 79) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1750,Z6214,Z1750,Z1750⟩,⟨Z2485,Z7246,Z2485,Z2485⟩,Z3260⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z3572,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R Z1205 u23 23),(R (R Z5378 u42 42) u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1982,Z6545,Z1982,Z1982⟩,⟨(R u53 Z2722 53),Z7525,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z3797,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1377,Z5731,Z1377,Z1377⟩,⟨(R u121 Z2126 121),Z6829,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2881 u64 64),Z7718,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4951 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1533,Z6002,Z1533,Z1533⟩,⟨(R u46 Z2350 46),Z7093,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u117 Z1058 117),(R (R Z5038 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1805,Z6302,Z1805,Z1805⟩,⟨Z2507,Z7332,Z2507,Z2507⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3388,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1110,(R (R Z5128 u42 42) u106 106),Z1110,Z1110⟩,⟨(R u68 Z1853 68),Z6378,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2606,Z7431,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z371 68),Z3641,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1276 121),Z5499,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2024,Z6622,Z2024,Z2024⟩,⟨(R u117 Z2751 117),Z7633,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3860,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1405 32),(R (R Z5770 u42 42) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2224,Z6889,Z2224,Z2224⟩,⟨Z2911,Z7782,Z2911,Z2911⟩⟩,⟨⟨(R Z915 u66 66),(R (R Z4975 u15 15) u79 79),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u32 Z1608 32),Z6094,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2425 u15 15),Z7160,(R Z2425 u15 15),(R Z2425 u15 15)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3445,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,Z5313,Z1128,Z1128⟩,⟨(R u117 Z1907 117),(R Z6446 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2661,Z7455,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z424 65),Z3725,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R (R Z5653 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2056,Z6716,Z2056,Z2056⟩,⟨(R u117 Z2783 117),Z7661,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3884,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1469,Z5802,Z1469,Z1469⟩,⟨Z2247,(R Z6970 u64 64),Z2247,Z2247⟩,⟨(R u121 Z2938 121),(R Z7832 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z967 u67 67),(R (R Z5005 u15 15) u79 79),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u65 Z1692 65),Z6162,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u79 79),Z7204,(R Z2453 u79 79),(R Z2453 u79 79)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3506,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u87 Z1177 87),Z5359,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1957,Z6510,Z1957,Z1957⟩,⟨Z2696,(R Z7478 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z3757,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1349,(R (R Z5708 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2079,Z6787,Z2079,Z2079⟩,⟨(R u117 Z2834 117),Z7695,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4937 u15 15) u79 79),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1501 32),Z5958,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2296 46),Z7038,(R u46 Z2296 46),(R u46 Z2296 46)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5023 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6242,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2489,(R Z7264 u64 64),Z2489,Z2489⟩,Z3293⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z3591,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R u87 Z1215 87),Z5390,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1998,Z6557,Z1998,Z1998⟩,⟨(R u53 Z2728 53),Z7567,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3806,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1384,Z5741,Z1384,Z1384⟩,⟨Z2190,Z6833,Z2190,Z2190⟩,⟨Z2893,Z7724,Z2893,Z2893⟩⟩,⟨⟨Z879,(R (R (R (R Z4956 u15 15) u42 42) u79 79) u106 106),Z879,Z879⟩,⟨(R u78 Z1543 78),Z6022,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),Z7112,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5043 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1815 u67 67),Z6314,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7352 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3359,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1087,(R (R Z5050 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u4 Z1825 4),Z6338,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2560,(R Z7397 u64 64),Z2560,Z2560⟩⟩,⟨⟨(R u4 Z341 4),Z3614,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,Z5408,Z1235,Z1235⟩,⟨Z2008,(R Z6568 u64 64),Z2008,Z2008⟩,⟨(R u117 Z2737 117),(R Z7587 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3829,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1390,(R (R Z5756 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2200,Z6860,Z2200,Z2200⟩,⟨Z2899,(R Z7732 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z892,(R (R Z4962 u15 15) u79 79),Z892,Z892⟩,⟨Z1553,Z6042,Z1553,Z1553⟩,⟨Z2403,Z7120,Z2403,Z2403⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3417,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1117,(R (R Z5148 u42 42) u106 106),Z1117,Z1117⟩,⟨(R u68 Z1862 68),Z6402,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2611,Z7438,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z379 68),Z3649,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R Z5532 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2029,Z6646,Z2029,Z2029⟩,⟨(R u53 Z2756 53),Z7641,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3868,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1422,(R (R Z5777 u42 42) u106 106),Z1422,Z1422⟩,⟨Z2232,(R Z6900 u64 64),Z2232,Z2232⟩,⟨(R u57 Z2926 57),Z7801,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z4993 u15 15) u79 79),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u32 Z1617 32),Z6114,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2433,(R Z7171 u64 64),Z2433,Z2433⟩,(R Z3205 u110 110)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3472,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1161 87),Z5322,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u117 Z1917 117),Z6466,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2667,Z7462,Z2667,Z2667⟩⟩,⟨⟨Z436,Z3732,Z436,Z436⟩,⟨Z1329,(R (R Z5663 u42 42) u106 106),Z1329,Z1329⟩,⟨Z2064,Z6733,Z2064,Z2064⟩,⟨(R u117 Z2788 117),Z7675,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4909 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1474,Z5822,Z1474,Z1474⟩,⟨(R u60 Z2261 60),Z6982,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u121 Z2943 121),(R Z7842 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5011 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1706,Z6186,Z1706,Z1706⟩,⟨Z2459,Z7233,Z2459,Z2459⟩,Z3245⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3548,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1182,Z5368,Z1182,Z1182⟩,⟨(R Z1971 u110 110),(R Z6531 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2713 u124 124),(R Z7488 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z523,Z3780,Z523,Z523⟩,⟨Z1368,(R (R Z5713 u42 42) u106 106),Z1368,Z1368⟩,⟨(R u57 Z2095 57),(R Z6805 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7703,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4943 u15 15) u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1509,Z5978,Z1509,Z1509⟩,⟨Z2334,Z7071,Z2334,Z2334⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5029 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1788 u3 3),Z6262,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2500,(R Z7286 u64 64),Z2500,Z2500⟩,(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3376,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,Z5076,Z1098,Z1098⟩,⟨(R u4 Z1833 4),Z6354,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2582,Z7421,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z351 4),Z3619,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R Z5454 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2013,Z6582,Z2013,Z2013⟩,⟨(R u117 Z2741 117),(R Z7604 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3835,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R (R Z5762 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2216,Z6871,Z2216,Z2216⟩,⟨Z2904,(R Z7753 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z899,(R (R Z4968 u15 15) u79 79),Z899,Z899⟩,⟨Z1566,Z6058,Z1566,Z1566⟩,⟨Z2409,Z7129,Z2409,Z2409⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3424,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,(R (R Z5152 u42 42) u106 106),Z1121,Z1121⟩,⟨Z1871,Z6414,Z1871,Z1871⟩,⟨Z2635,(R Z7443 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z398 1),Z3686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,(R (R Z5543 u42 42) u106 106),Z1305,Z1305⟩,⟨Z2038,Z6666,Z2038,Z2038⟩,⟨(R u53 Z2760 53),Z7647,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3876,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5782 u42 42) u106 106),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2236,Z6935,Z2236,Z2236⟩,⟨(R u121 Z2931 121),Z7810,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u87 Z944 87),(R (R Z4997 u15 15) u79 79),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6129,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2441,Z7190,Z2441,Z2441⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3491,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1165 87),(R (R Z5330 u42 42) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u46 Z1929 46),(R Z6490 u64 64),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u60 Z2677 60),(R Z7467 u64 64),(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R (R Z464 u2 2) u42 42),Z3745,(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨Z1337,(R (R Z5667 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2068,Z6746,Z2068,Z2068⟩,⟨(R u53 Z2807 53),(R Z7681 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4913 u15 15) u79 79),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1487,Z5839,Z1487,Z1487⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6991 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u4 Z987 4),(R (R (R (R Z5015 u15 15) u42 42) u79 79) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1736 u2 2) u42 42),Z6202,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨(R u46 Z2467 46),Z7242,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3257⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3566,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1198,(R (R Z5375 u42 42) u106 106),Z1198,Z1198⟩,⟨(R Z1975 u110 110),Z6538,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2717 u124 124),Z7516,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z3787,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1374,Z5719,Z1374,Z1374⟩,⟨(R u121 Z2121 121),Z6823,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,Z7713,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4947 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1518,Z5990,Z1518,Z1518⟩,⟨(R Z2345 u110 110),(R Z7081 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u53 Z1043 53),(R (R Z5034 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1796,Z6286,Z1796,Z1796⟩,⟨(R Z2504 u110 110),Z7299,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5086,Z1105,Z1105⟩,⟨(R u4 Z1838 4),Z6366,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2600,Z7425,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z365 68),Z3635,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R (R Z5468 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2021,Z6606,Z2021,Z2021⟩,⟨(R u117 Z2747 117),(R Z7622 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3854,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z5767 u42 42) u106 106),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2221,(R Z6882 u64 64),Z2221,Z2221⟩,⟨Z2908,(R Z7762 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z911 u66 66),(R (R Z4972 u15 15) u79 79),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u87 Z1597 87),Z6078,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2418,(R Z7136 u64 64),Z2418,Z2418⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3430,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1125,Z5165,Z1125,Z1125⟩,⟨(R u117 Z1900 117),Z6430,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2649,Z7450,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z418 65),Z3692,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R (R Z5550 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2052,Z6702,Z2052,Z2052⟩,⟨(R u117 Z2780 117),Z7654,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z645,Z3881,Z645,Z645⟩,⟨Z1447,Z5795,Z1447,Z1447⟩,⟨Z2240,Z6944,Z2240,Z2240⟩,⟨(R u121 Z2935 121),(R Z7822 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u87 Z956 87),(R (R (R (R Z5002 u15 15) u42 42) u79 79) u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1659,Z6146,Z1659,Z1659⟩,⟨(R Z2450 u79 79),Z7197,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z225,Z3500,Z225,Z225⟩,⟨(R u87 Z1172 87),(R (R Z5353 u42 42) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u46 Z1942 46),Z6497,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u60 Z2683 60),Z7474,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u78 Z478 78),Z3753,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1341,Z5693,Z1341,Z1341⟩,⟨Z2076,Z6781,Z2076,Z2076⟩,⟨(R u53 Z2818 53),Z7691,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4917 u15 15) u79 79),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1498,Z5914,Z1498,Z1498⟩,⟨(R Z2293 u124 124),(R Z7026 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z1002 68),(R (R (R (R Z5020 u15 15) u42 42) u79 79) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1760 u66 66) u106 106),Z6226,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨Z2486,(R Z7247 u64 64),Z2486,Z2486⟩,Z3261⟩⟩,⟨⟨⟨(R (R (R Z306 u3 3) u15 15) u23 23),Z3574,(R (R (R Z306 u3 3) u15 15) u23 23),(R (R (R Z306 u3 3) u15 15) u23 23)⟩,⟨(R u87 Z1209 87),(R (R Z5380 u42 42) u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1984,Z6546,Z1984,Z1984⟩,⟨(R u53 Z2723 53),(R Z7530 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z546,Z3800,Z546,Z546⟩,⟨Z1378,Z5736,Z1378,Z1378⟩,⟨(R u121 Z2128 121),Z6830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2883 u64 64),Z7720,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z859,(R (R Z4952 u15 15) u79 79),Z859,Z859⟩,⟨(R u78 Z1534 78),Z6006,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u46 Z2351 46),Z7107,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u117 Z1059 117),(R (R Z5040 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,Z6306,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7337,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3390,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1113,Z5134,Z1113,Z1113⟩,⟨(R u68 Z1854 68),Z6382,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2607,Z7432,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z372 68),Z3642,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),Z5521,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2025,(R Z6626 u64 64),Z2025,Z2025⟩,⟨(R u117 Z2752 117),Z7634,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3861,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z5772 u42 42) u106 106),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2225,Z6890,Z2225,Z2225⟩,⟨(R u57 Z2914 57),Z7784,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z916 u66 66),(R (R Z4977 u15 15) u79 79),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u32 Z1609 32),(R Z6098 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2428,Z7161,Z2428,Z2428⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3446,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1156 87),Z5315,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u117 Z1909 117),Z6450,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2662,Z7456,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z427 65),Z3726,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,Z5655,Z1325,Z1325⟩,⟨Z2058,Z6719,Z2058,Z2058⟩,⟨(R u117 Z2784 117),(R Z7666 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3886,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1470,Z5807,Z1470,Z1470⟩,⟨(R u60 Z2248 60),Z6972,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u121 Z2939 121),Z7834,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z970,(R (R Z5006 u15 15) u79 79),Z970,Z970⟩,⟨(R u65 Z1694 65),(R Z6166 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z7205,Z2454,Z2454⟩,Z3237⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3527,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R u87 Z1178 87),Z5362,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1962,Z6514,Z1962,Z1962⟩,⟨Z2698,Z7480,Z2698,Z2698⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z3763,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1358,(R (R Z5709 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2080,Z6788,Z2080,Z2080⟩,⟨(R u117 Z2835 117),(R Z7696 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4938 u15 15) u79 79),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1502 32),Z5962,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2299 46),Z7042,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5024 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1764 u66 66) u106 106),Z6246,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨Z2490,Z7275,Z2490,Z2490⟩,Z3298⟩⟩,⟨⟨⟨Z334,Z3593,Z334,Z334⟩,⟨(R u87 Z1218 87),Z5401,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2003,Z6558,Z2003,Z2003⟩,⟨(R u53 Z2729 53),Z7576,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3823,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1385,Z5745,Z1385,Z1385⟩,⟨Z2193,Z6837,Z2193,Z2193⟩,⟨Z2894,Z7725,Z2894,Z2894⟩⟩,⟨⟨Z882,(R (R Z4957 u15 15) u79 79),Z882,Z882⟩,⟨Z1544,(R Z6026 u64 64),Z1544,Z1544⟩,⟨(R u46 (R (R Z2371 u14 14) u42 42) 46),Z7113,(R u46 (R (R Z2371 u14 14) u42 42) 46),(R u46 (R (R Z2371 u14 14) u42 42) 46)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5045 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1816 u67 67),Z6318,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7361 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R (R Z5052 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u4 Z1827 4),Z6342,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2576,Z7405,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z345 4),Z3615,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R (R Z5421 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2009,Z6570,Z2009,Z2009⟩,⟨(R u117 Z2738 117),Z7588,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3830,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1391,(R (R Z5757 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2207,(R Z6862 u64 64),Z2207,Z2207⟩,⟨Z2901,Z7735,Z2901,Z2901⟩⟩,⟨⟨Z894,(R (R Z4964 u15 15) u79 79),Z894,Z894⟩,⟨(R u32 Z1554 32),Z6046,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2404,Z7122,Z2404,Z2404⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3418,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1118,(R (R Z5149 u42 42) u106 106),Z1118,Z1118⟩,⟨(R u68 Z1863 68),Z6406,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2613,Z7439,Z2613,Z2613⟩⟩,⟨⟨Z387,Z3651,Z387,Z387⟩,⟨Z1299,Z5534,Z1299,Z1299⟩,⟨Z2030,(R Z6650 u64 64),Z2030,Z2030⟩,⟨(R u53 Z2757 53),(R Z7642 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3873,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1423,(R (R Z5778 u42 42) u106 106),Z1423,Z1423⟩,⟨Z2233,Z6906,Z2233,Z2233⟩,⟨(R u57 Z2927 57),(R Z7802 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z4994 u15 15) u79 79),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u32 Z1618 32),Z6118,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2435,(R Z7172 u64 64),Z2435,Z2435⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3475,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1162 87),Z5325,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1919,Z6470,Z1919,Z1919⟩,⟨(R u60 Z2668 60),Z7463,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨Z440,Z3733,Z440,Z440⟩,⟨Z1330,(R (R Z5664 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2065,Z6742,Z2065,Z2065⟩,⟨(R u117 Z2789 117),Z7676,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4910 u15 15) u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1476,Z5823,Z1476,Z1476⟩,⟨(R Z2264 u42 42),Z6983,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2944 121),(R Z7847 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R (R Z5012 u15 15) u42 42) u79 79) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1712,Z6190,Z1712,Z1712⟩,⟨Z2461,(R Z7237 u64 64),Z2461,Z2461⟩,Z3246⟩⟩,⟨⟨⟨(R u78 Z268 78),Z3550,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1195,Z5371,Z1195,Z1195⟩,⟨(R Z1972 u110 110),Z6533,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2714 u124 124),Z7501,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z529,Z3783,Z529,Z529⟩,⟨Z1370,(R (R Z5715 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u57 Z2099 57),Z6815,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2846 117),(R Z7704 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z811,(R (R Z4944 u15 15) u79 79),Z811,Z811⟩,⟨(R u32 Z1511 32),Z5982,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2336,Z7076,Z2336,Z2336⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z1023,(R (R Z5030 u15 15) u79 79),Z1023,Z1023⟩,⟨(R Z1789 u3 3),Z6266,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R Z2501 u110 110),(R Z7291 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩,(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,Z5077,Z1100,Z1100⟩,⟨(R u4 Z1834 4),Z6358,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2585,(R Z7422 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z352 4),Z3620,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1250 57),(R (R Z5465 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2014,Z6594,Z2014,Z2014⟩,⟨(R u117 Z2742 117),Z7615,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3837,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1395 32),(R (R Z5763 u42 42) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2217,Z6872,Z2217,Z2217⟩,⟨Z2905,Z7754,Z2905,Z2905⟩⟩,⟨⟨Z901,(R (R (R (R Z4969 u15 15) u42 42) u79 79) u106 106),Z901,Z901⟩,⟨(R u87 Z1590 87),Z6061,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2412,Z7131,Z2412,Z2412⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3425,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1122,(R (R Z5153 u42 42) u106 106),Z1122,Z1122⟩,⟨(R u53 Z1874 53),Z6418,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2639,Z7444,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z402 1),Z3689,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1310,(R (R Z5544 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2042,(R Z6670 u64 64),Z2042,Z2042⟩,⟨(R u53 Z2761 53),Z7649,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3877,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1444 u124 124),(R (R Z5785 u42 42) u106 106),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2237,Z6940,Z2237,Z2237⟩,⟨(R u121 Z2932 121),(R Z7811 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u87 Z948 87),(R (R Z4998 u15 15) u79 79),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6130,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2444,Z7191,Z2444,Z2444⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3493,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1166 87),Z5334,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u46 Z1935 46),(R Z6492 u64 64),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2679,Z7468,Z2679,Z2679⟩⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),Z3746,(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨Z1338,(R (R Z5668 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2070,(R Z6747 u64 64),Z2070,Z2070⟩,⟨(R u53 Z2808 53),(R Z7686 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4914 u15 15) u79 79),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1495,Z5843,Z1495,Z1495⟩,⟨(R Z2290 u106 106),(R Z7000 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u4 Z989 4),(R (R (R (R Z5016 u15 15) u42 42) u79 79) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1738 u2 2) u42 42),Z6206,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨(R u46 Z2469 46),Z7243,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3258⟩⟩,⟨⟨⟨Z281,Z3568,Z281,Z281⟩,⟨(R u32 Z1200 32),(R (R Z5376 u42 42) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z1976 u110 110),Z6541,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2718 u124 124),Z7520,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z543 u67 67),Z3789,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1375,Z5724,Z1375,Z1375⟩,⟨(R u121 Z2123 121),Z6827,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z7715,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4948 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1531,Z5994,Z1531,Z1531⟩,⟨(R Z2346 u110 110),Z7084,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5035 u15 15) u79 79),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1799,Z6294,Z1799,Z1799⟩,⟨Z2505,Z7301,Z2505,Z2505⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,(R (R Z5105 u42 42) u106 106),Z1107,Z1107⟩,⟨(R u68 Z1848 68),Z6370,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2601,Z7428,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z366 68),Z3637,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z5472 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2022,Z6610,Z2022,Z2022⟩,⟨(R u117 Z2748 117),Z7624,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3858,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u60 Z1403 60),(R (R Z5768 u42 42) u106 106),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2222,(R Z6883 u64 64),Z2222,Z2222⟩,⟨Z2909,(R Z7767 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z4973 u15 15) u79 79),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6082,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2423 u15 15),Z7155,(R Z2423 u15 15),(R Z2423 u15 15)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨Z175,Z3441,Z175,Z175⟩,⟨Z1126,Z5176,Z1126,Z1126⟩,⟨(R u117 Z1903 117),Z6438,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2658,Z7451,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z421 65),Z3696,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,Z5559,Z1317,Z1317⟩,⟨Z2053,(R Z6710 u64 64),Z2053,Z2053⟩,⟨(R u117 Z2781 117),Z7658,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z651 u79 79),Z3882,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1450,Z5800,Z1450,Z1450⟩,⟨Z2241,(R Z6945 u64 64),Z2241,Z2241⟩,⟨(R u121 Z2936 121),(R Z7826 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z958,(R (R Z5003 u15 15) u79 79),Z958,Z958⟩,⟨(R u1 Z1663 1),Z6150,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2451 u79 79),Z7200,(R Z2451 u79 79),(R Z2451 u79 79)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z228,Z3501,Z228,Z228⟩,⟨(R u87 Z1175 87),Z5357,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1951,Z6498,Z1951,Z1951⟩,⟨Z2689,Z7476,Z2689,Z2689⟩⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z3754,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1346,Z5694,Z1346,Z1346⟩,⟨Z2077,Z6782,Z2077,Z2077⟩,⟨(R u53 Z2820 53),Z7692,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4919 u15 15) u79 79),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1499,Z5947,Z1499,Z1499⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7035 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5021 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1761 u66 66),Z6234,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2487,Z7248,Z2487,Z2487⟩,Z3263⟩⟩,⟨⟨⟨(R u87 Z317 87),Z3575,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u87 Z1211 87),(R (R Z5381 u42 42) u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1986,Z6549,Z1986,Z1986⟩,⟨(R u53 Z2725 53),Z7554,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3801,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1379,Z5737,Z1379,Z1379⟩,⟨(R Z2131 u106 106),Z6831,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2885 u64 64),Z7721,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z864,(R (R Z4954 u15 15) u79 79),Z864,Z864⟩,⟨Z1535,Z6010,Z1535,Z1535⟩,⟨(R u46 Z2356 46),Z7109,(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5041 u15 15) u79 79),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1813 u67 67),Z6309,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7338,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3412,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R (R Z5138 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u68 Z1857 68),Z6390,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2608,(R Z7433 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z373 68),Z3644,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R (R Z5522 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2026,Z6630,Z2026,Z2026⟩,⟨Z2753,Z7637,Z2753,Z2753⟩⟩,⟨⟨Z595,Z3862,Z595,Z595⟩,⟨(R u60 Z1409 60),(R (R Z5773 u42 42) u106 106),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2226,Z6895,Z2226,Z2226⟩,⟨(R u57 Z2918 57),Z7788,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z917,(R (R Z4978 u15 15) u79 79),Z917,Z917⟩,⟨(R u32 Z1611 32),Z6102,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2429,(R Z7162 u64 64),Z2429,Z2429⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3469,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1157 87),(R (R Z5317 u42 42) u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u117 Z1911 117),Z6453,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2663,Z7458,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z428 65),Z3727,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,Z5657,Z1326,Z1326⟩,⟨Z2059,Z6725,Z2059,Z2059⟩,⟨(R u117 Z2785 117),Z7667,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4905 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1471,Z5816,Z1471,Z1471⟩,⟨(R u60 Z2250 60),Z6976,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u121 Z2940 121),(R Z7836 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5007 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),Z6174,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2455 46),Z7217,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3242⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z3530,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨(R u87 Z1179 87),(R (R Z5363 u42 42) u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1963,Z6526,Z1963,Z1963⟩,⟨Z2699,(R Z7482 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R Z517 u3 3),Z3775,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1363,(R (R Z5710 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2081,Z6790,Z2081,Z2081⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7697,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4940 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1504 32),Z5966,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2302 46),(R Z7052 u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5025 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨Z2497,Z7280,Z2497,Z2497⟩,Z3304⟩⟩,⟨⟨⟨(R u4 Z335 4),Z3594,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1221,Z5403,Z1221,Z1221⟩,⟨Z2004,Z6561,Z2004,Z2004⟩,⟨(R u53 Z2731 53),(R Z7577 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3826,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1387,(R (R Z5753 u42 42) u106 106),Z1387,Z1387⟩,⟨Z2194,(R Z6838 u64 64),Z2194,Z2194⟩,⟨Z2895,(R Z7726 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R Z885 u2 2),(R (R Z4958 u15 15) u79 79),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u78 Z1545 78),Z6030,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u46 (R (R Z2374 u14 14) u42 42) 46),Z7115,(R u46 (R (R Z2374 u14 14) u42 42) 46),(R u46 (R (R Z2374 u14 14) u42 42) 46)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u117 Z1069 117),(R (R Z5046 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1817 u67 67),Z6322,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7383,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36480 ok36480)
