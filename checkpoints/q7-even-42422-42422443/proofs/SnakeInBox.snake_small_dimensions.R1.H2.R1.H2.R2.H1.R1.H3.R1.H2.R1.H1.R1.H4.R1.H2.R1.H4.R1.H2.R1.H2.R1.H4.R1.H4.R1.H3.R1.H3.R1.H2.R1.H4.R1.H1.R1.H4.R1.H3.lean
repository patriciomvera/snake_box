import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s39918 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9445872513900345131196) (lf 7231862345302922264590) (lf 90117)) (node (lf 158336117121048) (lf 1080958477495304236) (lf 999917870841004088) (lf 158336117121048)) (node (lf 1548461) (lf 7896044227642150830124) (lf 1548461) (lf 1548461)) (node (lf 1567305452923551820) (lf 9372026978707803340900) (lf 1567305452923551820) (lf 1567305452923551820))) (node (node (lf 1187973) (lf 3227927) (lf 1153024868632461332) (lf 1187973)) (node (lf 3825541159) (lf 1026932874152804428) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 8043744282121173909550) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132933) (lf 846759199962005526) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5436219409) (lf 3293511) (lf 747685502832132128) (lf 5436219409)) (node (lf 34637904994319) (lf 1080989262411497479) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 7896125300132025040954) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 846773493613166640) (lf 1958115) (lf 1958115))) (node (node (lf 14563942553) (lf 3539325) (lf 972867685371543588) (lf 14563942553)) (node (lf 33538930286629) (lf 1035930179480633402) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974708232082422267924) (lf 9372081008709192351820) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419314353) (lf 6493893502061884063756) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1335429) (lf 9445881521099197104318) (lf 8560172033800502018062) (lf 1335429)) (node (lf 1335331) (lf 1080959575597105159) (lf 8191327249606954909756) (lf 1335331)) (node (lf 2089151) (lf 1080958476085788716) (lf 2089151) (lf 2089151)) (node (lf 14967070935) (lf 124803965452300) (lf 14967070935) (lf 14967070935))) (node (node (lf 5033287691) (lf 3260709) (lf 8191075027137100775446) (lf 5033287691)) (node (lf 3154485291) (lf 125353251864660) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 9298194936729743179822) (lf 15503909063) (lf 15503909063)) (node (lf 108203214782563297027211302) (lf 1022421579353014298) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10134659219) (lf 3293529) (lf 855771894291824672) (lf 10134659219)) (node (lf 96218744414351) (lf 1135039056553410672) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730767) (lf 8855401027962940342330) (lf 16040730767) (lf 16040730767)) (node (lf 7315693645) (lf 127558583386168) (lf 7315693645) (lf 7315693645))) (node (node (lf 14698373275) (lf 94568604278828) (lf 8560081975002093977638) (lf 14698373275)) (node (lf 9002857884217955877012) (lf 131951999451220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 1135030259721961556) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 7010483400919983849484) (lf 2056437) (lf 2056437)))) (node (node (node (lf 303109) (lf 3195139) (lf 6493974571253223391252) (lf 303109)) (node (lf 95119098552483) (lf 1026919680147488820) (lf 1153040265016705092) (lf 95119098552483)) (node (lf 17248526513) (lf 9371954890327439704108) (lf 17248526513) (lf 17248526513)) (node (lf 6510223393) (lf 1022407284896333838) (lf 6510223393) (lf 6510223393))) (node (node (lf 81000834017446539126980612) (lf 3244337) (lf 8191210135125922136086) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1135024762768031830) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 8412634130898297126964) (lf 15638012103) (lf 15638012103)) (node (lf 13282128667113555558440) (lf 1022431475360464928) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12147925139) (lf 3408231) (lf 8560145022098342395936) (lf 12147925139)) (node (lf 91882494582086001678942224) (lf 1035922482899238956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843418129) (lf 9371972912422530613306) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211047) (lf 140754334220348) (lf 7584211047) (lf 7584211047))) (node (node (lf 103364831690892) (lf 119857371365383) (lf 999895880608186416) (lf 103364831690892)) (node (lf 1531963) (lf 1026943870946803808) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 9371954913417183887446) (lf 14564384969) (lf 14564384969)) (node (lf 7852564533) (lf 8191201122429109239820) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 139271) (lf 3260685) (lf 8191093040436098662420) (lf 139271)) (node (lf 88859811084653856798556166) (lf 1026922978682372154) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8338874188302428700867) (lf 8043618181331607306286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214162190496) (lf 124804502323220) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 11745239183) (lf 3506491) (lf 1153012774407028762) (lf 11745239183)) (node (lf 130304007577765) (lf 1144034161046044762) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 8855419039062914973748) (lf 1663115) (lf 1663115)) (node (lf 16175145129) (lf 1022431475628900388) (lf 16175145129) (lf 16175145129))) (node (node (lf 1253401) (lf 3441009) (lf 8191327234213792120864) (lf 1253401)) (node (lf 8855234388183685070992) (lf 837768497341087796) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353681) (lf 9298122895628379537484) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722499121) (lf 140754334302278) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 105014032031887) (lf 139648581034110) (lf 8191327243009885143088) (lf 105014032031887)) (node (lf 68723570860085) (lf 8486285994806401679404) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245001371) (lf 9298194960918998990938) (lf 122610245001371) (lf 122610245001371)) (node (lf 17181868264) (lf 8191029986742780477454) (lf 17181868264) (lf 17181868264))))) (node (node (node (node (lf 155655) (lf 2089087) (lf 1153012773601722382) (lf 155655)) (node (lf 10805829785) (lf 1144008872278605868) (lf 140752387293240) (lf 10805829785)) (node (lf 16980091061) (lf 9297996777246626889772) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701915) (lf 9372081023002843512934) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1253521) (lf 3162395) (lf 7674728321559367811092) (lf 1253521)) (node (lf 7046766629) (lf 1080976068271767559) (lf 7046766629) (lf 7046766629)) (node (lf 12027664485213765386246) (lf 8265123225404600696878) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108474179749) (lf 1022431474689376278) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940559) (lf 3244369) (lf 8560036935707285307424) (lf 14026940559)) (node (lf 91277957880799342247591950) (lf 1080990361923141637) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707800064226900869260) (lf 9298077849736501100602) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 1022431476434206768) (lf 1859787) (lf 1859787))) (node (node (lf 1270046982567772170) (lf 3441023) (lf 7231970443788607258660) (lf 1270046982567772170)) (node (lf 93091568025198314593337380) (lf 112160789921868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1035945568885194836) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107210014896) (lf 6051198665889813790732) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1335431) (lf 2105599) (lf 1153035863346249742) (lf 1335431)) (node (lf 12013838499) (lf 837768495663366196) (lf 1153049060572987452) (lf 12013838499)) (node (lf 12819325103) (lf 8265105209906579554348) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 1022424876948422668) (lf 14967038111) (lf 14967038111))) (node (node (lf 10403029131) (lf 3309863) (lf 6936714444521079078934) (lf 10403029131)) (node (lf 11745468587) (lf 131950455947348) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 9372080992216517935150) (lf 5436416071) (lf 5436416071)) (node (lf 1071984270166999238) (lf 1022439171539320858) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10403111059) (lf 3490139) (lf 1044923081459957792) (lf 10403111059)) (node (lf 7010555477762724118670) (lf 1144046255808168048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845511) (lf 8486484160886587736122) (lf 16040845511) (lf 16040845511)) (node (lf 16175177957) (lf 891816086956720188) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805797005) (lf 98966650789940) (lf 140748628885542) (lf 10805797005)) (node (lf 12013854871) (lf 1008923974879150166) (lf 12013854871) (lf 12013854871)) (node (lf 999917878962077846) (lf 1135033558256894036) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2056419) (lf 1153009474932572172) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1351813) (lf 3416479) (lf 7231844334202947633172) (lf 1351813)) (node (lf 125906229436579) (lf 1135006071070359604) (lf 8560262142076933308496) (lf 125906229436579)) (node (lf 140750240579760) (lf 9371981911925203976236) (lf 140750240579760) (lf 140750240579760)) (node (lf 123710025179297) (lf 1022424877082640398) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 13758472331) (lf 3424565) (lf 8191246163922941165590) (lf 13758472331)) (node (lf 90673421238059478307651620) (lf 1008926172358901850) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564335817) (lf 981883680853753908) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659657) (lf 1130525562998865952) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1252013892092182534) (lf 3228009) (lf 7969876233336327274528) (lf 1252013892092182534)) (node (lf 11879702701) (lf 810743601041932334) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078722576) (lf 9372080998813587701818) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7449927727) (lf 140754334236734) (lf 7449927727) (lf 7449927727))) (node (node (lf 88521357615247) (lf 123155906617440) (lf 1153024870511509552) (lf 88521357615247)) (node (lf 94905178124558541550600218) (lf 1144037461258649696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627905540248) (lf 9298194958719975735382) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007221) (lf 1153029266142167052) (lf 2007221) (lf 2007221)))) (node (node (node (lf 335877) (lf 3244303) (lf 6936768486617095995412) (lf 335877)) (node (lf 11342766243) (lf 1135009369739460666) (lf 11342766243) (lf 11342766243)) (node (lf 55531042054213) (lf 918829987132964910) (lf 55531042054213) (lf 55531042054213)) (node (lf 811075) (lf 1022425976996937748) (lf 811075) (lf 811075))) (node (node (lf 11745353871) (lf 3350935) (lf 1153024869035114522) (lf 11745353871)) (node (lf 103915460010125) (lf 1035951066443415557) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996997) (lf 8855446060660679245876) (lf 5167996997) (lf 5167996997)) (node (lf 892971) (lf 140752723410980) (lf 892971) (lf 892971))) (node (node (lf 5972893719) (lf 3391859) (lf 1153043561135718432) (lf 5972893719)) (node (lf 3557187603) (lf 1008905283181477940) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 9298140910026889052236) (lf 6107603027) (lf 6107603027)) (node (lf 111225344864161882050265136) (lf 1130525566220091472) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 122606218043535) (lf 837764097616855084) (lf 855787287454646328) (lf 122606218043535)) (node (lf 1423205656064065580) (lf 7527082324569524437036) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1126020317460381850) (lf 9372081016405773746266) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056315) (lf 6493974567954688507918) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 286731) (lf 14093884496544902529118) (lf 882783596854050830) (lf 286731)) (node (lf 15100813471) (lf 918829990421299246) (lf 8191237177614407335996) (lf 15100813471)) (node (lf 174830805049402) (lf 8412634126500250615852) (lf 174830805049402) (lf 174830805049402)) (node (lf 123710025195735) (lf 1022395190134030348) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1646745) (lf 3178785) (lf 1153040261795479572) (lf 1646745)) (node (lf 11342766245) (lf 1144026464464650316) (lf 11342766245) (lf 11342766245)) (node (lf 12027736550504384708614) (lf 8486511175887282241582) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8707908163813707907236) (lf 1044959918186889238) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11879587985) (lf 3408215) (lf 7010555469509138186272) (lf 11879587985)) (node (lf 97318524510375) (lf 1135033558256893959) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027415751) (lf 1026922976333430842) (lf 14027415751) (lf 14027415751)) (node (lf 1663147) (lf 140749300326448) (lf 1663147) (lf 1663147))) (node (node (lf 10671579283) (lf 95666437472263) (lf 1153024869706203172) (lf 10671579283)) (node (lf 103915996995733) (lf 1080976071359070284) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151126) (lf 1026940568519524436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445818463007429755056) (lf 7969669056758351577100) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1597579) (lf 2105597) (lf 1153049057485979662) (lf 1597579)) (node (lf 8338730055520019054755) (lf 98965106884660) (lf 7969930293024530235454) (lf 8338730055520019054755)) (node (lf 17114325151) (lf 8265123224305089069100) (lf 17114325151) (lf 17114325151)) (node (lf 6510338137) (lf 1022439170599796748) (lf 6510338137) (lf 6510338137))) (node (node (lf 11476787339) (lf 3457325) (lf 8191102048734865047574) (lf 11476787339)) (node (lf 11745452195) (lf 139646433132551) (lf 11745452195) (lf 11745452195)) (node (lf 5973286981) (lf 8043618184630142189620) (lf 5973286981) (lf 5973286981)) (node (lf 1071983720075411622) (lf 1022413883174158368) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161240211) (lf 3318163) (lf 7969840204539308245024) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 810742501530304556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159878) (lf 8412724206189379584058) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16980484325) (lf 972880880249536572) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684845197) (lf 112160790339660) (lf 7969876236634862157862) (lf 12684845197)) (node (lf 11946737814) (lf 1135024764445753430) (lf 11946737814) (lf 11946737814)) (node (lf 53332287348761) (lf 1144052852273938516) (lf 53332287348761) (lf 53332287348761)) (node (lf 1859763) (lf 7674584201973245181964) (lf 1859763) (lf 1859763)))) (node (node (node (lf 188423) (lf 3211529) (lf 8560009907512451268628) (lf 188423)) (node (lf 125906229502117) (lf 918836587491065914) (lf 1153049062854688862) (lf 125906229502117)) (node (lf 140750106263712) (lf 7527082325669036064814) (lf 140750106263712) (lf 140750106263712)) (node (lf 123709622460577) (lf 1022439170734014478) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13758734477) (lf 3227961) (lf 8191327228716233981974) (lf 13758734477)) (node (lf 90673421238059478307602444) (lf 1035947769988956250) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 1135006070466052148) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 140754333990944) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671562903) (lf 3359083) (lf 7674737335355692335136) (lf 10671562903)) (node (lf 11879702673) (lf 963865988372807726) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 1026932871938080844) (lf 16174948557) (lf 16174948557)) (node (lf 1974511) (lf 1022439174357893188) (lf 1974511) (lf 1974511))) (node (node (lf 105014166282391) (lf 126454441500774) (lf 8191237171017337569328) (lf 105014166282391)) (node (lf 102816351084699) (lf 1144039660281905252) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107521051) (lf 8486511200076538052698) (lf 6107521051) (lf 6107521051)) (node (lf 8523800679) (lf 8191327223218675843084) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 598041) (lf 3178773) (lf 936830091722686484) (lf 598041)) (node (lf 11745419427) (lf 112155823800327) (lf 11745419427) (lf 11745419427)) (node (lf 97926681115941660810297348) (lf 8486421103894734667822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859779) (lf 1044959918052671508) (lf 1859779) (lf 1859779))) (node (node (lf 2214731791) (lf 3227973) (lf 6125057710773940551712) (lf 2214731791)) (node (lf 8707709976289488486564) (lf 1135030260326170720) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 9371972909123995729972) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 1022425978204897318) (lf 811051) (lf 811051))) (node (node (lf 3825475609) (lf 3449251) (lf 6936768495413189017636) (lf 3825475609)) (node (lf 12148170899) (lf 1135006072748081204) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 9298167931624653324364) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 1022439175700070488) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8191075032088930599054) (lf 963864887183458348) (lf 972881979022753848) (lf 8191075032088930599054)) (node (lf 16980091067) (lf 8264952087519248678956) (lf 16980091067) (lf 16980091067)) (node (lf 8389402715) (lf 8855473106447699329120) (lf 8389402715) (lf 8389402715)) (node (lf 1007675) (lf 7231844330904412749838) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 548899) (lf 115457101795695841518534718) (lf 1153024868229808142) (lf 548899)) (node (lf 15100813457) (lf 981880385338818606) (lf 8191246184813662093372) (lf 15100813457)) (node (lf 12819325087) (lf 981879282807242796) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162911) (lf 1022405085738827788) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1006739467) (lf 3326241) (lf 6493974572352735019030) (lf 1006739467)) (node (lf 15637749925) (lf 119855827861588) (lf 15637749925) (lf 15637749925)) (node (lf 127008023060679) (lf 8486529190285791756334) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 1022408385213284378) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1543675923) (lf 3178841) (lf 8191147090228696973344) (lf 1543675923)) (node (lf 131403519221927) (lf 1144040757645852679) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730823) (lf 1144016568389894202) (lf 16040730823) (lf 16040730823)) (node (lf 8389533805) (lf 124807186710584) (lf 8389533805) (lf 8389533805))) (node (node (lf 12550627475) (lf 126452897726469) (lf 1153029267752779812) (lf 12550627475)) (node (lf 846776247694688404) (lf 119857371365460) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610110881943) (lf 1144034160575987796) (lf 122610110881943) (lf 122610110881943)) (node (lf 974899) (lf 6051252709085342334988) (lf 974899) (lf 974899)))) (node (node (node (lf 7158066364012550996100) (lf 2105585) (lf 8191029990041315360788) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 1008905279020367879) (lf 7674737355146901635140) (lf 55528894341157)) (node (lf 12819243169) (lf 8412724198492798189612) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018337) (lf 1022398488803180558) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7453250302387237781643) (lf 3440943) (lf 999881586957025302) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 1026938371710943318) (lf 12550758539) (lf 12550758539)) (node (lf 7047159881) (lf 9297996781644673400884) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243913) (lf 1022421579755667488) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10182836929063844724740) (lf 3391845) (lf 7305766425083811184672) (lf 10182836929063844724740)) (node (lf 62125695688749) (lf 963864888861179948) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978771065127054) (lf 9371954898024021098554) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980484269) (lf 1044938474623098940) (lf 16980484269) (lf 16980484269))) (node (node (lf 12684796045) (lf 117658348462166) (lf 8191327237512327004198) (lf 12684796045)) (node (lf 171527639564312) (lf 1035947771666677850) (lf 171527639564312) (lf 171527639564312)) (node (lf 12691792317210438467608) (lf 9298140915524447191126) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389566565) (lf 8191147079233580695564) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1237127) (lf 3326217) (lf 7010501419716539875348) (lf 1237127)) (node (lf 8412526040113556504708) (lf 963872583764852794) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 9297969756748374245422) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976446263456) (lf 1022405086275698708) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9961448974183116652550) (lf 3359035) (lf 1153049058022850582) (lf 9961448974183116652550)) (node (lf 95119232770189) (lf 1135026961187028997) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 8855401024664405458996) (lf 14698520779) (lf 14698520779)) (node (lf 132506789388457) (lf 846766896543399972) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118208171532435) (lf 3539307) (lf 7969930276531855818784) (lf 118208171532435)) (node (lf 16174686381) (lf 1035923582410866734) (lf 16174686381) (lf 16174686381)) (node (lf 15101206673) (lf 1144026463994544204) (lf 15101206673) (lf 15101206673)) (node (lf 2089199) (lf 1022431477910601798) (lf 2089199) (lf 2089199))) (node (node (lf 122608365609119) (lf 138549069389948) (lf 1153030368069730352) (lf 122608365609119)) (node (lf 9224218816401005428890) (lf 1135039058096914544) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 50033349713947) (lf 8486529214475047567450) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248985305) (lf 7231790287708884205582) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1187975) (lf 3293461) (lf 7231970434992514236436) (lf 1187975)) (node (lf 8486285992611741450374) (lf 981896877879017548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840311491) (lf 1008901980485746734) (lf 125907840311491) (lf 125907840311491)) (node (lf 64328208785445) (lf 1022407285433204758) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 3288473613) (lf 3162439) (lf 7010501426313609642016) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 1144037459715145824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 9298239976024551850036) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 1044959919260631078) (lf 1941731) (lf 1941731))) (node (node (lf 10805780631) (lf 3391869) (lf 1153018272636338212) (lf 10805780631)) (node (lf 12550824099) (lf 963872585442574394) (lf 12550824099) (lf 12550824099)) (node (lf 5973385285) (lf 9298194953222417596492) (lf 5973385285) (lf 5973385285)) (node (lf 132507057856689) (lf 140754334498910) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140077751713934) (lf 1026915282100977708) (lf 972886377069330488) (lf 8191210140077751713934)) (node (lf 16980091067) (lf 9297969755648862617644) (lf 16980091067) (lf 16980091067)) (node (lf 6510256205) (lf 9372026976508780085344) (lf 6510256205) (lf 6510256205)) (node (lf 2056379) (lf 8191075022739054264334) (lf 2056379) (lf 2056379)))))) (node (node (node (node (node (lf 155653) (lf 1153060609606975676) (lf 7969732108252646506510) (lf 155653)) (node (lf 158336117121040) (lf 1080958476085460999) (lf 1044953867785797688) (lf 158336117121040)) (node (lf 16980091053) (lf 8043618180232095678508) (lf 16980091053) (lf 16980091053)) (node (lf 1567320846489043028) (lf 9372081021903331885156) (lf 1567320846489043028) (lf 1567320846489043028))) (node (node (lf 1253509) (lf 3277079) (lf 7969849205141493235732) (lf 1253509)) (node (lf 7046766631) (lf 1026932871938015239) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878448541828) (lf 8265105211006091182126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132901) (lf 1022420479572934678) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9731956877) (lf 3342663) (lf 7010510433512864399392) (lf 9731956877)) (node (lf 34637770711055) (lf 1135032459349426276) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 8043699252721969889338) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056431) (lf 1022420481317765168) (lf 2056431) (lf 2056431))) (node (node (lf 972865490711134356) (lf 3359103) (lf 1044925280483213348) (lf 972865490711134356)) (node (lf 33538930286613) (lf 1080966175754420282) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 981902372551442516) (lf 1761367) (lf 1761367)) (node (lf 132506789224625) (lf 6936615359831718608908) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597573) (lf 1148555359906676926) (lf 1153029266276384782) (lf 1597573)) (node (lf 2617548835) (lf 1135002772535476270) (lf 1153040264479834172) (lf 2617548835)) (node (lf 12819226783) (lf 1135001672419541036) (lf 12819226783) (lf 12819226783)) (node (lf 122610245099679) (lf 846753702403866636) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 2885902347) (lf 3309861) (lf 8560009908611962896406) (lf 2885902347)) (node (lf 3959791659) (lf 126450682986501) (lf 3959791659) (lf 3959791659)) (node (lf 8486466154191170060422) (lf 9371981913024715604014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 1022424877887946778) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403094675) (lf 3342681) (lf 882793492458700832) (lf 10403094675)) (node (lf 105015105904783) (lf 1144046255204073477) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966939847) (lf 9298122885732774887482) (lf 14966939847) (lf 14966939847)) (node (lf 7315693613) (lf 17181925432) (lf 7315693613) (lf 7315693613))) (node (node (lf 120409073901723) (lf 94568604295212) (lf 1153018272770555942) (lf 120409073901723)) (node (lf 1098981675319459988) (lf 138549069316180) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 999917878962176198) (lf 1144037459110920276) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2007267) (lf 7305631306099873546252) (lf 2007267) (lf 2007267)))) (node (node (node (lf 565253) (lf 3260675) (lf 720657307998093332) (lf 565253)) (node (lf 99517145063587) (lf 1035926877187244037) (lf 1153043563551637572) (lf 99517145063587)) (node (lf 17248526497) (lf 9298185928430976794668) (lf 17248526497) (lf 17248526497)) (node (lf 53332287299617) (lf 1022413881966198798) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887797121270329483268) (lf 3260721) (lf 1153025968278323222) (lf 9887797121270329483268)) (node (lf 33538393350157) (lf 1135024762163740679) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399365) (lf 8486421107193269551156) (lf 14027399365) (lf 14027399365)) (node (lf 13282160193960348811304) (lf 1130517866417356832) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12147957909) (lf 3424615) (lf 1153025968949411872) (lf 12147957909)) (node (lf 11216124826914795094032) (lf 1080958479173025836) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192777) (lf 9298194943326812946490) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523751535) (lf 1130517868430622782) (lf 8523751535) (lf 8523751535))) (node (node (lf 103364428988556) (lf 119857371734106) (lf 1044931877552980016) (lf 103364428988556)) (node (lf 34638710399003) (lf 1035951070201561184) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384921) (lf 8486529212276024311894) (lf 14564384921) (lf 14564384921)) (node (lf 7852433461) (lf 1153024868095590412) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 204807) (lf 3326221) (lf 1153011674492731412) (lf 204807)) (node (lf 10847144904496058220550) (lf 1080966174076698682) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1613893) (lf 8264979110216524578862) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 846758100450377748) (lf 1859683) (lf 1859683))) (node (node (lf 96217938911371) (lf 3522875) (lf 1153018271965249562) (lf 96217938911371)) (node (lf 103915728511117) (lf 1144034161180262490) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 9298140896832749518900) (lf 14698504387) (lf 14698504387)) (node (lf 8855486620552901755048) (lf 1022435873675477028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1677910037) (lf 3457393) (lf 8560262115688654241824) (lf 1677910037)) (node (lf 1466419) (lf 918833290633904180) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 9371909871923351961676) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129454063665) (lf 1022435876628267088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 122606218076303) (lf 783720902088310828) (lf 1153040263674527792) (lf 122606218076303)) (node (lf 68723570860077) (lf 8855220876281263800364) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126021967331868874) (lf 9371981937213971415130) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17181868248) (lf 1153003977508569102) (lf 17181868248) (lf 17181868248))))) (node (node (node (node (lf 286727) (lf 69826975227967) (lf 7674638246268285353998) (lf 286727)) (node (lf 10805829777) (lf 1144008871808172039) (lf 140753058463800) (lf 10805829777)) (node (lf 16980091053) (lf 9371783753541599313964) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701911) (lf 9372081028500401651824) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1384593) (lf 3195163) (lf 1153029266679037972) (lf 1384593)) (node (lf 3825606697) (lf 1135019264605519877) (lf 3825606697) (lf 3825606697)) (node (lf 12027736542807803314182) (lf 8855419035764380090414) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 134705543946405) (lf 1022435872735952918) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10805715085) (lf 3260753) (lf 1153012774809681952) (lf 10805715085)) (node (lf 91277957943850287122169870) (lf 1080990361923141639) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062963875027697804) (lf 9371864826031473524794) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859755) (lf 1022435874480783408) (lf 1859755) (lf 1859755))) (node (node (lf 1270064574753816586) (lf 3473791) (lf 7674692301558441803812) (lf 1270064574753816586)) (node (lf 93091568025196665124454420) (lf 963882481047224396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641470535) (lf 1080981565829988436) (lf 52232641470535) (lf 52232641470535)) (node (lf 8892402629997261095088) (lf 6493920523659648335884) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1597575) (lf 17249067233) (lf 8191327224318187470862) (lf 1597575)) (node (lf 11476983971) (lf 918833288956182580) (lf 7969876249829001691198) (lf 11476983971)) (node (lf 12819325087) (lf 8486466138791496826924) (lf 12819325087) (lf 12819325087)) (node (lf 17114587295) (lf 1022425976460066828) (lf 17114587295) (lf 17114587295))) (node (node (lf 11476770955) (lf 3326247) (lf 8191093041535610290198) (lf 11476770955)) (node (lf 11611234467) (lf 138547391594580) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 7527109350565335220276) (lf 5973286983) (lf 5973286983)) (node (lf 1071984270166999206) (lf 1044959918455324698) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 12013723795) (lf 3342685) (lf 140748226232352) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 1144052852743716988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907023) (lf 8855419042361449857082) (lf 14966907023) (lf 14966907023)) (node (lf 16980517101) (lf 1022425979681292348) (lf 16980517101) (lf 16980517101))) (node (node (lf 12684894363) (lf 102265185673274) (lf 7969840207837843128358) (lf 12684894363)) (node (lf 12819161239) (lf 1026938373388664918) (lf 12819161239) (lf 12819161239)) (node (lf 999917328870719638) (lf 1144040757645852756) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056403) (lf 6493992581253686394892) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1613957) (lf 3514795) (lf 7674566191972782178324) (lf 1613957)) (node (lf 99517413531813) (lf 1135006071204577332) (lf 1153040265822011472) (lf 99517413531813)) (node (lf 140750240579744) (lf 9298239971626505338924) (lf 140750240579744) (lf 140750240579744)) (node (lf 141302345490641) (lf 1022425976594284558) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552835723) (lf 3473717) (lf 1153030366324899862) (lf 112711552835723)) (node (lf 90673421184014633310388236) (lf 1026940570734198874) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638077641) (lf 1008905279020630068) (lf 15638077641) (lf 15638077641)) (node (lf 16175145191) (lf 1044959918857977888) (lf 16175145191) (lf 16175145191))) (node (node (lf 10256777027746147745798) (lf 3260777) (lf 8191237162221244547104) (lf 10256777027746147745798)) (node (lf 97318524526737) (lf 837765198806204462) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553901350691461164236816) (lf 963882476215369804) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735087) (lf 1022425980218163268) (lf 8523735087) (lf 8523735087))) (node (node (lf 105014166282395) (lf 125354929856612) (lf 1153025970023153712) (lf 105014166282395)) (node (lf 94905178115550791936065562) (lf 1035953269224816740) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 9298239994716249522262) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 1153030365653811212) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 204817) (lf 3260687) (lf 1153018271562596372) (lf 204817)) (node (lf 11745435815) (lf 1144016568860000314) (lf 11745435815) (lf 11745435815)) (node (lf 55531042086981) (lf 7896125293534955274286) (lf 55531042086981) (lf 55531042086981)) (node (lf 811043) (lf 1022431474555158548) (lf 811043) (lf 811043))) (node (node (lf 6420178585566483398790) (lf 3547567) (lf 1153025968546758682) (lf 6420178585566483398790)) (node (lf 130303739076749) (lf 1035951068523839584) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9298167918430513791028) (lf 42336231399437) (lf 42336231399437)) (node (lf 909411) (lf 140754334023716) (lf 909411) (lf 909411))) (node (node (lf 2214797333) (lf 3424627) (lf 1153049058693939232) (lf 2214797333)) (node (lf 1482931) (lf 1026919681690992692) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 9371927886321861476428) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 1044959922079203408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 122608365592727) (lf 918828890909671468) (lf 936852081955274808) (lf 122608365592727)) (node (lf 12685107381) (lf 810742496564248620) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 8486529217773582450784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1024123) (lf 720654009463209998) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 548875) (lf 14093884496544902529086) (lf 140747018272782) (lf 548875)) (node (lf 1319065) (lf 918829990555516974) (lf 8560172059089269456956) (lf 1319065)) (node (lf 1432213954964701230) (lf 8855355984270085161004) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 15101321435) (lf 1022398488668962828) (lf 15101321435) (lf 15101321435))) (node (node (lf 1646761) (lf 3211553) (lf 1153043560330412052) (lf 1646761)) (node (lf 11879653543) (lf 1144026464598868044) (lf 11879653543) (lf 11879653543)) (node (lf 13490512067) (lf 8855446057362144362542) (lf 13490512067) (lf 13490512067)) (node (lf 9003056068993060733092) (lf 140754333909014) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14027071633) (lf 3424599) (lf 7231916398394055458848) (lf 14027071633)) (node (lf 97318524510351) (lf 1135033558995271782) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966989003) (lf 1035930175722389562) (lf 14966989003) (lf 14966989003)) (node (lf 9224444023323630321834) (lf 140752723509296) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10671579275) (lf 98965106622469) (lf 7969849213937586257956) (lf 10671579275)) (node (lf 99517816152213) (lf 1135019266887614540) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 1035947767908483156) (lf 122610110882003) (lf 122610110882003)) (node (lf 974965) (lf 8191029985643268849676) (lf 974965) (lf 974965)))) (node (node (node (lf 1335443) (lf 17249050865) (lf 5903633724897170210836) (lf 1335443)) (node (lf 1351717) (lf 963869285229969460) (lf 1153035866567475262) (lf 1351717)) (node (lf 12819341489) (lf 8412697176895033917484) (lf 12819341489) (lf 12819341489)) (node (lf 6510338129) (lf 1044959917515800588) (lf 6510338129) (lf 6510338129))) (node (node (lf 13624270987) (lf 3522861) (lf 1153012774138593302) (lf 13624270987)) (node (lf 12550791339) (lf 139647037456468) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 8264979113515059462196) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 124805307629600) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3342687) (lf 8191201133424225517600) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 837764099294576684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999913480043151502) (lf 8486511182484352008250) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15906676941) (lf 1022435875286089788) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805747853) (lf 10604290132) (lf 1153029267886997542) (lf 10805747853)) (node (lf 12752044182) (lf 1144031963700510806) (lf 12752044182) (lf 12752044182)) (node (lf 53332287332425) (lf 8265123247394833252438) (lf 53332287332425) (lf 53332287332425)) (node (lf 1728691) (lf 8191093036038052151308) (lf 1728691) (lf 1728691)))) (node (node (node (lf 319495) (lf 3227913) (lf 1153009475469443092) (lf 319495)) (node (lf 6641602578041397330052) (lf 918836587625283642) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 7896017207143898185774) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 1044959917650018318) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 7527046280383705464964) (lf 3277113) (lf 1153040261929697302) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1035947770123173978) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 1144013269855010868) (lf 6107537483) (lf 6107537483)) (node (lf 15638257833) (lf 1022408385884373028) (lf 15638257833) (lf 15638257833))) (node (node (lf 118208171548823) (lf 3391851) (lf 8191246169420499304480) (lf 118208171548823)) (node (lf 16174686383) (lf 981880386882322478) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 1035940071327039564) (lf 14027432081) (lf 14027432081)) (node (lf 16175194287) (lf 1044959921273897028) (lf 16175194287) (lf 16175194287))) (node (node (lf 122606352326807) (lf 131951999623280) (lf 8560172052492199690288) (lf 122606352326807)) (node (lf 9224227824150620029098) (lf 1080990365010231398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905995) (lf 8855446081551400173658) (lf 52232909905995) (lf 52232909905995)) (node (lf 8523800663) (lf 1153043559793541132) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 598057) (lf 3195157) (lf 972858889278521364) (lf 598057)) (node (lf 127005338427555) (lf 112159246417996) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681115943859833552900) (lf 9298077843139431333934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1859747) (lf 140754333892628) (lf 1859747) (lf 1859747))) (node (node (lf 3288473615) (lf 3260741) (lf 6493992592248802672672) (lf 3288473615)) (node (lf 8707655931444491223180) (lf 1135030259721961479) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448781) (lf 8855473082258443518004) (lf 5436448781) (lf 5436448781)) (node (lf 614443) (lf 1022431475763118118) (lf 614443) (lf 614443))) (node (node (lf 5972959257) (lf 3187075) (lf 7010555471708161441828) (lf 5972959257)) (node (lf 1532083) (lf 1144013272002838580) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 9371954907919625748556) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074417) (lf 1130525566756962392) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8191210140627843104918) (lf 1008900883457245228) (lf 140750239547448) (lf 8191210140627843104918)) (node (lf 12685107381) (lf 8412526040109193527340) (lf 12685107381) (lf 12685107381)) (node (lf 6107603021) (lf 9298194964217533874272) (lf 6107603021) (lf 6107603021)) (node (lf 2072827) (lf 7305631307199385174030) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153061709118554334) (lf 7969849201842958352398) (lf 77978150488493595035746308)) (node (lf 1843361) (lf 1026916381478387758) (lf 1153030368875036732) (lf 1843361)) (node (lf 17114325179) (lf 1008900880974118956) (lf 17114325179) (lf 17114325179)) (node (lf 17114603743) (lf 1022407284762116108) (lf 17114603743) (lf 17114603743))) (node (node (lf 1812045835) (lf 3178789) (lf 720658407509721110) (lf 1812045835)) (node (lf 15637815465) (lf 123154228576340) (lf 15637815465) (lf 15637815465)) (node (lf 14430036163) (lf 8855464071760653877294) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563847118798918) (lf 1022413882771505178) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812111379) (lf 3211609) (lf 8560081971703559094304) (lf 1812111379)) (node (lf 105015240155279) (lf 1135039055815114757) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027382927) (lf 8043744288718243676218) (lf 14027382927) (lf 14027382927)) (node (lf 7584194637) (lf 124807723647032) (lf 7584194637) (lf 7584194637))) (node (node (lf 14698111123) (lf 131950321729543) (lf 1153040262869221412) (lf 14698111123)) (node (lf 1098981675319574692) (lf 123155906297940) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311441649815) (lf 1026943867054456916) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 6493974566855176880140) (lf 811091) (lf 811091)))) (node (node (node (lf 1089541) (lf 2105569) (lf 1153003977911222292) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 1008905281637974068) (lf 8560181070686570725444) (lf 88253503491431971867082756)) (node (lf 17248542897) (lf 8486511174787770613804) (lf 17248542897) (lf 17248542897)) (node (lf 53332689952801) (lf 1022399588314824718) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155085) (lf 3457327) (lf 140747555143702) (lf 1155085)) (node (lf 6862972516324592599178) (lf 1035945570965700694) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 9371783757939645825076) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243881) (lf 1130507970812559392) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10182981044251920580612) (lf 3424613) (lf 7674701306558673305632) (lf 10182981044251920580612)) (node (lf 62125695672361) (lf 981879287370694700) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071978770662473870) (lf 8486529196882861523002) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906480301) (lf 1044959920737026108) (lf 15906480301) (lf 15906480301))) (node (node (lf 846764701211852940) (lf 117658348478550) (lf 8560262118987189125158) (lf 846764701211852940)) (node (lf 1405154423310975000) (lf 1080983767940464730) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691792317210304249880) (lf 8412724221582542372950) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8389566549) (lf 1153018271025725452) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1368199) (lf 3178765) (lf 7231862348601457147924) (lf 1368199)) (node (lf 8412526040113757855876) (lf 981886982408585274) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624713411) (lf 9371756733043346669614) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909216) (lf 1022407285298987028) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1215997189231337478) (lf 3391803) (lf 7010483408616565243930) (lf 1215997189231337478)) (node (lf 103915460059277) (lf 1135026961791287386) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 9298122882434240004148) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 1022420480512458788) (lf 15638241481) (lf 15638241481))) (node (node (lf 14429642899) (lf 3285391) (lf 8191291205416773091360) (lf 14429642899)) (node (lf 132503030833297) (lf 1080959578684653614) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 8265105227498765598796) (lf 16174948497) (lf 16174948497)) (node (lf 17114718383) (lf 1022435875957178438) (lf 17114718383) (lf 17114718383))) (node (node (lf 87421577519247) (lf 138549069316103) (lf 7969930285327948841008) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 1144046257351671920) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825607806998102042) (lf 9298185953719744233562) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443580633) (lf 1153002877996924942) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1253511) (lf 3326229) (lf 7674692292762348781588) (lf 1253511)) (node (lf 1384489) (lf 981896878013235276) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 1080959575597416494) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280644) (lf 1022408384944848918) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957261) (lf 3211591) (lf 8191093047033168429088) (lf 5435957261)) (node (lf 1433647) (lf 1035953265466703877) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 9372026952319524274228) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056429) (lf 140748629237798) (lf 2056429) (lf 2056429))) (node (node (lf 14563877015) (lf 3416479) (lf 846766893926121508) (lf 14563877015)) (node (lf 12550824083) (lf 981886983952089146) (lf 12550824083) (lf 12550824083)) (node (lf 5973385237) (lf 9371981929517390020684) (lf 5973385237) (lf 5973385237)) (node (lf 141303419347121) (lf 140753059471464) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1318945) (lf 1035922479140667397) (lf 140750776483896) (lf 1318945)) (node (lf 12685058221) (lf 9371756731943835041836) (lf 12685058221) (lf 12685058221)) (node (lf 8389402709) (lf 9372081019704308629600) (lf 8389402709) (lf 8389402709)) (node (lf 2072701) (lf 8560009904213916385294) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 548869) (lf 1153060609606910140) (lf 1153011674090078222) (lf 548869)) (node (lf 1297089471455625232) (lf 1135001673023848492) (lf 140751984590904) (lf 1297089471455625232)) (node (lf 2072765) (lf 8264979109117012951084) (lf 2072765) (lf 2072765)) (node (lf 1826911) (lf 9298240003512342544486) (lf 1826911) (lf 1826911))) (node (node (lf 1384581) (lf 3293463) (lf 1153025968144105492) (lf 1384581)) (node (lf 3288670245) (lf 1035940071326973957) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878649892996) (lf 8855401021365870575662) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705812644037) (lf 1022424877619511318) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10805715087) (lf 3178833) (lf 7674593220167616217120) (lf 10805715087)) (node (lf 91276186993368266130636814) (lf 1135032459483644004) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062963875027697860) (lf 8265060181606887161914) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958091) (lf 1022424879364341808) (lf 1958091) (lf 1958091))) (node (node (lf 1269787) (lf 3383707) (lf 140748494667812) (lf 1269787)) (node (lf 31339638464533) (lf 1135009371282964538) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 1008923970718318676) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419117745) (lf 7969633027961332547596) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1138823) (lf 17249067261) (lf 8560181040999756775438) (lf 1138823)) (node (lf 11208532131) (lf 1135002772669693998) (lf 8560289152679581302844) (lf 11208532131)) (node (lf 17114325167) (lf 1144008871808499756) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 1022420478901846028) (lf 14967070879) (lf 14967070879))) (node (node (lf 5033385995) (lf 3162407) (lf 1153009475603660822) (lf 5033385995)) (node (lf 3959808043) (lf 126452763508820) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 9298239972726016966702) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 1022425977399590938) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013707411) (lf 3359067) (lf 891800691847659552) (lf 12013707411)) (node (lf 105015105872015) (lf 1144046255673950320) (lf 105015105872015) (lf 105015105872015)) (node (lf 13624729743) (lf 9371909862027747311674) (lf 13624729743) (lf 13624729743)) (node (lf 8389501005) (lf 882808887701962812) (lf 8389501005) (lf 8389501005))) (node (node (lf 8043618172539877081226) (lf 95668115906606) (lf 972868784883171366) (lf 8043618172539877081226)) (node (lf 12819259559) (lf 139648580960340) (lf 12819259559) (lf 12819259559)) (node (lf 999917878962176150) (lf 1135032458745249876) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2007251) (lf 7969714092754625363980) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1155205) (lf 3293443) (lf 6936696429023057936404) (lf 1155205)) (node (lf 99517413499043) (lf 1035926877187244039) (lf 1153043563685855302) (lf 99517413499043)) (node (lf 17248428193) (lf 9371972904725949218860) (lf 17248428193) (lf 17248428193)) (node (lf 123710025179345) (lf 846754801915494414) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95117487743115) (lf 3309873) (lf 8191237156723686408214) (lf 95117487743115)) (node (lf 33538124849165) (lf 1144031962022789206) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 9298077846437966217268) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 1022435873407041568) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 810731505810817156) (lf 3457383) (lf 7305793446681575456800) (lf 810731505810817156)) (node (lf 11216124826914660876304) (lf 1135001674701570092) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396644407632368042000) (lf 9298239979323086733370) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584210991) (lf 1130525565012131902) (lf 7584210991) (lf 7584210991))) (node (node (lf 103364831641740) (lf 123155906601056) (lf 140749299974192) (lf 103364831641740)) (node (lf 34638576115739) (lf 1080987066475348064) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272265) (lf 9298185951520720978006) (lf 15101272265) (lf 15101272265)) (node (lf 2072821) (lf 7969849200743446724620) (lf 2072821) (lf 2072821)))) (node (node (node (lf 335879) (lf 3162383) (lf 1153012774004375572) (lf 335879)) (node (lf 10847144907794660253702) (lf 1080966172666970119) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 55531042021443) (lf 8855274920576303972398) (lf 55531042021443) (lf 55531042021443)) (node (lf 827491) (lf 1022420479438716948) (lf 827491) (lf 827491))) (node (node (lf 10671480971) (lf 3244349) (lf 140747823579162) (lf 10671480971)) (node (lf 130304812916909) (lf 1026943869269082208) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504331) (lf 9371927873127721943092) (lf 14698504331) (lf 14698504331)) (node (lf 909421) (lf 1022439172210409508) (lf 909421) (lf 909421))) (node (node (lf 2214797335) (lf 3482023) (lf 1153040262600785952) (lf 2214797335)) (node (lf 3959857203) (lf 98966650388532) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 8265123241897275113548) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 1130522267685158992) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 122608365592731) (lf 810742499852582956) (lf 1153043562209460272) (lf 122608365592731)) (node (lf 68723570810925) (lf 9297942734051098345516) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126021967331868826) (lf 9298239996915272777818) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16376463576) (lf 1153006176531857422) (lf 16376463576) (lf 16376463576))))) (node (node (node (node (lf 548871) (lf 69826975096895) (lf 7969786151448175050766) (lf 548871)) (node (lf 1319071) (lf 810743599364210734) (lf 1153025970828460092) (lf 1319071)) (node (lf 1564735) (lf 918828887621337132) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 138001326563388) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1646737) (lf 3244315) (lf 1153035863748902932) (lf 1646737)) (node (lf 7046832169) (lf 1135019265209892940) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 9298140893534214635566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229124) (lf 1022439171270885398) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879456909) (lf 3342673) (lf 792721499105919008) (lf 11879456909)) (node (lf 91277957943850287122137102) (lf 1135033558256893957) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062962225558880396) (lf 981886979388637242) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056395) (lf 1022439173015715888) (lf 2056395) (lf 2056395))) (node (node (lf 1270064576834265106) (lf 3506559) (lf 7969840206738331500580) (lf 1270064576834265106)) (node (lf 93091568025198314593222676) (lf 981896879556739148) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232641372183) (lf 1135024762163740756) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107209818288) (lf 1153002877862707212) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1204363) (lf 17249050865) (lf 1153040261392826382) (lf 1204363)) (node (lf 12013854883) (lf 98964972666932) (lf 1153029269497610302) (lf 12013854883)) (node (lf 12819226783) (lf 9298122878036193493036) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194654) (lf 1022431474018287628) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 13624254603) (lf 3375405) (lf 1153011674626949142) (lf 13624254603)) (node (lf 12550774955) (lf 138547525812308) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 837768492375031860) (lf 7047028807) (lf 7047028807)) (node (lf 8781695141208057757862) (lf 1022407286104293408) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161207443) (lf 3162463) (lf 7010609512704666730528) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 1144052852877934716) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040648847) (lf 9298140900131284402234) (lf 16040648847) (lf 16040648847)) (node (lf 16175177933) (lf 936852083230507068) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094669) (lf 102265185689658) (lf 1153024869840420902) (lf 10403094669)) (node (lf 12752142502) (lf 1035945572643422294) (lf 12752142502) (lf 12752142502)) (node (lf 1777753) (lf 1135039055815114836) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 6936714439023520940044) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1105927) (lf 3383707) (lf 7969714097152671875092) (lf 1105927)) (node (lf 125905692598437) (lf 1144013270325116980) (lf 1153043564356943952) (lf 125905692598437)) (node (lf 1153025970829394080) (lf 9372026947921477763116) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 123710025113761) (lf 1022431474152505358) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11611021453) (lf 3178809) (lf 8191291199919214952470) (lf 11611021453)) (node (lf 90673421238059478307651596) (lf 1026940570868416602) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 1026919677798547508) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 140748226584608) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1252047977019793414) (lf 3309929) (lf 8560172043696106668064) (lf 1252047977019793414)) (node (lf 132503030849709) (lf 918829992099020846) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432137) (lf 981896874993287244) (lf 14027432137) (lf 14027432137)) (node (lf 16175194343) (lf 1022431477776384068) (lf 16175194343) (lf 16175194343))) (node (node (lf 122606352326811) (lf 125354929872996) (lf 7305793455477668479024) (lf 122606352326811)) (node (lf 94905178124557991190806554) (lf 1080989265498603620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376087627) (lf 9372081014206750490710) (lf 6376087627) (lf 6376087627)) (node (lf 16980549813) (lf 7969930265536739541004) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 335889) (lf 3293455) (lf 855765297222058004) (lf 335889)) (node (lf 127005338443943) (lf 1144016568389681159) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926090784102505085681668) (lf 8043699246124900122670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 1022435872601735188) (lf 1876195) (lf 1876195))) (node (node (lf 1187857) (lf 3178821) (lf 8191327230915257237530) (lf 1187857)) (node (lf 130304812884109) (lf 1080987064931844192) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167996941) (lf 9371954894725486215220) (lf 5167996941) (lf 5167996941)) (node (lf 909387) (lf 846767996055027750) (lf 909387) (lf 909387))) (node (node (lf 3825410069) (lf 3473779) (lf 1153012775078117412) (lf 3825410069)) (node (lf 12550840499) (lf 1035926880945750068) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 8412724216084984234060) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488242360368) (lf 140752723771472) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 122608365592719) (lf 918828887084204039) (lf 999902477677985848) (lf 122608365592719)) (node (lf 12685107373) (lf 7896017206044386557996) (lf 12685107373) (lf 12685107373)) (node (lf 6510305365) (lf 9298185957018279116896) (lf 6510305365) (lf 6510305365)) (node (lf 1040507) (lf 6936696425724523053070) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 286739) (lf 14093884496544902398014) (lf 7231970431693979353102) (lf 286739)) (node (lf 15100813465) (lf 95666437783598) (lf 1153029269363392572) (lf 15100813465)) (node (lf 1564859) (lf 9298077842039919706156) (lf 1564859) (lf 1564859)) (node (lf 123710025195679) (lf 1022399588180606988) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7379454317793767374980) (lf 3244321) (lf 1153049057888632852) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 117656670355540) (lf 15637749927) (lf 15637749927)) (node (lf 14430052551) (lf 9298167915131978907694) (lf 14430052551) (lf 14430052551)) (node (lf 9003074083391570215076) (lf 1022405086678351898) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027202705) (lf 3473751) (lf 7674638256163890004000) (lf 14027202705)) (node (lf 105015240155303) (lf 1144040757645852677) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415695) (lf 1080966172667183162) (lf 14027415695) (lf 14027415695)) (node (lf 1941613) (lf 140754334122032) (lf 1941613) (lf 1941613))) (node (node (lf 12550660251) (lf 98964972404743) (lf 1153025969217847332) (lf 12550660251)) (node (lf 103915996881045) (lf 1144026466142371916) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 1080983764853276756) (lf 119311441748119) (lf 119311441748119)) (node (lf 958515) (lf 1153003977374351372) (lf 958515) (lf 958515)))) (node (node (node (lf 1597587) (lf 17249050849) (lf 6124994653782087483412) (lf 1597587)) (node (lf 29140078338083) (lf 981883683739484212) (lf 8191327250706466537534) (lf 29140078338083)) (node (lf 12819341473) (lf 9298140892434703007788) (lf 12819341473) (lf 12819341473)) (node (lf 6510338081) (lf 140752723214348) (lf 6510338081) (lf 6510338081))) (node (node (lf 11476885643) (lf 3359023) (lf 8191147084731138834454) (lf 11476885643)) (node (lf 11745452171) (lf 981902375437156438) (lf 11745452171) (lf 11745452171)) (node (lf 5973352521) (lf 8412553066105004310580) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 846764697520144416) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 3514795) (lf 1153024869437767712) (lf 1220629)) (node (lf 1450033) (lf 918828892587393068) (lf 1450033) (lf 1450033)) (node (lf 1071971074081079438) (lf 8855446063959214129210) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906676909) (lf 999902478013808700) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684894357) (lf 10603888647) (lf 1153030367398641702) (lf 12684894357)) (node (lf 104465551376534) (lf 1008926173902405722) (lf 104465551376534) (lf 104465551376534)) (node (lf 103971162662587912732344344) (lf 8412697199984778100822) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1126034062429536434) (lf 1153011673955860492) (lf 1126034062429536434) (lf 1126034062429536434)))) (node (node (node (lf 581639) (lf 3260681) (lf 6493992585651732906004) (lf 581639)) (node (lf 8412490009117514285188) (lf 102263507550266) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 8264952088618760306734) (lf 4765294659) (lf 4765294659)) (node (lf 141302345375905) (lf 140754333843470) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1171471) (lf 3309881) (lf 8560289131788860375062) (lf 1171471)) (node (lf 103915728511147) (lf 1080983766262743130) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679563) (lf 8043744285419708792884) (lf 1679563) (lf 1679563)) (node (lf 16175145189) (lf 1022413883442593828) (lf 16175145189) (lf 16175145189))) (node (node (lf 14429659287) (lf 3441003) (lf 8560181050895361425440) (lf 14429659287)) (node (lf 11879686313) (lf 1008901984646594606) (lf 11879686313) (lf 11879686313)) (node (lf 15101206729) (lf 1080976068271833164) (lf 15101206729) (lf 15101206729)) (node (lf 1958119) (lf 140752723673156) (lf 1958119) (lf 1958119))) (node (node (lf 105014166282383) (lf 131951999639664) (lf 1153029268558086192) (lf 105014166282383)) (node (lf 9224227824150620029082) (lf 1135033560538775654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905947) (lf 9298167939321234718810) (lf 52232909905947) (lf 52232909905947)) (node (lf 7986798679) (lf 1153049057351761932) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 79791760605869320014184452) (lf 3227925) (lf 140747420925972) (lf 79791760605869320014184452)) (node (lf 15503515811) (lf 963882479369502796) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115943860034904068) (lf 9371864819434403758126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876069) (lf 1022401787874983958) (lf 1876069) (lf 1876069))) (node (node (lf 5435957263) (lf 3293509) (lf 738678303577374752) (lf 5435957263)) (node (lf 8707709976289488486540) (lf 1135030260460388448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5167947789) (lf 9298194940028278063156) (lf 5167947789) (lf 5167947789)) (node (lf 109412288176133264657432618) (lf 1022435873809694758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5973155865) (lf 3219847) (lf 8191147092427720228900) (lf 5973155865)) (node (lf 1466531) (lf 918836589168787514) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 9298185946023162839116) (lf 14698569875) (lf 14698569875)) (node (lf 132507191877809) (lf 1044959922616074328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191210140627843104910) (lf 1026915281966759980) (lf 972885277557686328) (lf 8191210140627843104910)) (node (lf 12685107373) (lf 8486313016404165951532) (lf 12685107373) (lf 12685107373)) (node (lf 8389353557) (lf 9371981940512506298464) (lf 8389353557) (lf 8389353557)) (node (lf 2089211) (lf 7674566188674247294990) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138821) (lf 1153061709118554302) (lf 1153025967741452302) (lf 1138821)) (node (lf 15100813465) (lf 1035923578652311557) (lf 7969930291925018607676) (lf 15100813465)) (node (lf 1564847) (lf 1026915279752036396) (lf 1564847) (lf 1564847)) (node (lf 15101321375) (lf 1022408384273760268) (lf 15101321375) (lf 15101321375))) (node (node (lf 5033271307) (lf 3195173) (lf 7010483406417541988374) (lf 5033271307)) (node (lf 1044931881915957412) (lf 123151745449991) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503777987) (lf 9298185929530488422446) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563847118798886) (lf 846761398985261082) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812127763) (lf 3227993) (lf 1153018272367902752) (lf 1812127763)) (node (lf 131403519221903) (lf 1135039056419192944) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845521) (lf 8265105217603160948794) (lf 16040845521) (lf 16040845521)) (node (lf 7584194605) (lf 124808529051704) (lf 7584194605) (lf 7584194605))) (node (node (lf 12550627467) (lf 138547391594503) (lf 1153043561404153892) (lf 12550627467)) (node (lf 1098981675319574676) (lf 125354929586260) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 122609976631447) (lf 1035951066443415636) (lf 122609976631447) (lf 122609976631447)) (node (lf 811059) (lf 720652909951582220) (lf 811059) (lf 811059)))) (node (node (node (lf 106501) (lf 17248952545) (lf 1153006176934510612) (lf 106501)) (node (lf 88255274378863047984037892) (lf 1026919680013271092) (lf 1153035866970128452) (lf 88255274378863047984037892)) (node (lf 17248542881) (lf 8855446056262632734764) (lf 17248542881) (lf 17248542881)) (node (lf 6510288977) (lf 1022401787338113038) (lf 6510288977) (lf 6510288977))) (node (node (lf 9887652990688889487364) (lf 3178801) (lf 8191201127926667378710) (lf 9887652990688889487364)) (node (lf 1417261) (lf 1080981565829988359) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 918833285667848244) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227529) (lf 1022424878290599968) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182981059645284720644) (lf 3457381) (lf 7969849211738563002400) (lf 10182981059645284720644)) (node (lf 62125695672337) (lf 1008900885134966828) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 8855464078357723643962) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 140750105632828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 87971266199692) (lf 119857371365381) (lf 1153049059096592422) (lf 87971266199692)) (node (lf 171527639466008) (lf 1135026963469008986) (lf 171527639466008) (lf 171527639466008)) (node (lf 123709622509769) (lf 8486511197877514797142) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566517) (lf 140746884055052) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1630343) (lf 3195149) (lf 7674584206371291693076) (lf 1630343)) (node (lf 1368103) (lf 1008908580172857402) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 837765193840148526) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564843680) (lf 1022408384810631188) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9731956875) (lf 3440955) (lf 1153009475872096282) (lf 9731956875)) (node (lf 103915728511141) (lf 1135026961187028999) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663171) (lf 9371909858729212428340) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 1022424878559035428) (lf 15638241449) (lf 15638241449))) (node (node (lf 14429708439) (lf 3375473) (lf 8560226086891635212320) (lf 14429708439)) (node (lf 16174686377) (lf 1135002774213197870) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353741) (lf 8486466156383682871372) (lf 132506252353741) (lf 132506252353741)) (node (lf 1958063) (lf 1022439174492110918) (lf 1958063) (lf 1958063))) (node (node (lf 105014032031895) (lf 138549069406332) (lf 8191291214212866113584) (lf 105014032031895)) (node (lf 1548349) (lf 1144052854421438588) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 9371972930014716657754) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248887001) (lf 5903633721598635327502) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1384583) (lf 3162391) (lf 7969840197942238478356) (lf 1384583)) (node (lf 2751782949) (lf 1008918475643289676) (lf 2751782949) (lf 2751782949)) (node (lf 918844288368394372) (lf 1135002771931168814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 1022413882503069718) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288604689) (lf 3227975) (lf 8560027928508030550048) (lf 3288604689)) (node (lf 26941189349391) (lf 1035953267547095140) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 9372080995515052818484) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941707) (lf 140754334040102) (lf 1941707) (lf 1941707))) (node (node (lf 10805780629) (lf 3441021) (lf 855774093315080228) (lf 10805780629)) (node (lf 1482805) (lf 1008908581716361274) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 9298239989218691383372) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 5903597691702104670220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 158331889188880) (lf 1035922481221517356) (lf 999913472794427448) (lf 158331889188880)) (node (lf 1548469) (lf 7527109346167288709164) (lf 1548469) (lf 1548469)) (node (lf 8389402701) (lf 9298194966416557129828) (lf 8389402701) (lf 8389402701)) (node (lf 14020088513050675347516) (lf 1153009475066789902) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 90119) (lf 1139548161054703804) (lf 7305658328797149446158) (lf 90119)) (node (lf 1297089471455625232) (lf 1135001673158066220) (lf 1044957166320730168) (lf 1297089471455625232)) (node (lf 12685058221) (lf 8855274919476792344620) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 9372026979807314968678) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1646725) (lf 3326231) (lf 7305793440084505690132) (lf 1646725)) (node (lf 3825541157) (lf 1080976069681348684) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 9298122879135705120814) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 1022425977131155478) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11879456911) (lf 3211601) (lf 8191102054232423186464) (lf 11879456911)) (node (lf 91277957943850287122169894) (lf 1144039658604183652) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 936861435992506508) (lf 8486421110491804434490) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958059) (lf 1022425978875985968) (lf 1958059) (lf 1958059))) (node (node (lf 50031738707979) (lf 3408255) (lf 7010609514903689986084) (lf 50031738707979)) (node (lf 33538661720085) (lf 1144016570537721914) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 1026938369496236116) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464107210014928) (lf 1152999579327774732) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1204359) (lf 17249067249) (lf 1153030365788028942) (lf 1204359)) (node (lf 11476967587) (lf 1144009971790233646) (lf 1153043563014766652) (lf 11476967587)) (node (lf 17114325151) (lf 8043744281021662281772) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 1022421578413490188) (lf 17114587351) (lf 17114587351))) (node (node (lf 9597722763) (lf 3211559) (lf 6125057705276382412822) (lf 9597722763)) (node (lf 3154468875) (lf 131950321729620) (lf 3154468875) (lf 3154468875)) (node (lf 4899528773) (lf 9372026949020989390894) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 1022431474957811738) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3391835) (lf 999887084515164192) (lf 14161191059)) (node (lf 131404458745999) (lf 1144046255204073479) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966939791) (lf 8265123232001670463546) (lf 14966939791) (lf 14966939791)) (node (lf 8389500973) (lf 1022424880169648188) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805797013) (lf 95668115922990) (lf 1044926379994841126) (lf 10805797013)) (node (lf 12819259543) (lf 981902377114878038) (lf 12819259543) (lf 12819259543)) (node (lf 972895731106496662) (lf 1144039658134208596) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2007219) (lf 8191075021639542636556) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1220741) (lf 3326211) (lf 7010483405318030360596) (lf 1220741)) (node (lf 125905692565667) (lf 1080962875541815348) (lf 8191327260602071187536) (lf 125905692565667)) (node (lf 104466222547104) (lf 9298194935630231552044) (lf 104466222547104) (lf 104466222547104)) (node (lf 141302345490649) (lf 1022420479036063758) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11610988683) (lf 3375413) (lf 8560172038198548529174) (lf 11610988683)) (node (lf 90671650296583557193433100) (lf 1008926172224684122) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012101) (lf 9371864822732938641460) (lf 15638012101) (lf 15638012101)) (node (lf 15638257893) (lf 1022439171941974048) (lf 15638257893) (lf 15638257893))) (node (node (lf 1237015) (lf 3178857) (lf 7674728328156437577760) (lf 1237015)) (node (lf 97318524526761) (lf 1144008873956327468) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716465226405969936) (lf 9372026955618059157562) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523735143) (lf 1044959920871243838) (lf 8523735143) (lf 8523735143))) (node (node (lf 88521357615255) (lf 123155906297863) (lf 8191201142220318539824) (lf 88521357615255)) (node (lf 94905178124558541550665770) (lf 1135030262003892320) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272217) (lf 9371972927815693402198) (lf 15101272217) (lf 15101272217)) (node (lf 2007269) (lf 1153025967607234572) (lf 2007269) (lf 2007269)))) (node (node (node (lf 598023) (lf 3211535) (lf 792714902036152340) (lf 598023)) (node (lf 96218610196643) (lf 1135009369605242938) (lf 96218610196643) (lf 96218610196643)) (node (lf 55530505183301) (lf 9297996778346138517550) (lf 55530505183301) (lf 55530505183301)) (node (lf 843875) (lf 1022424877485293588) (lf 843875) (lf 843875))) (node (node (lf 11745222795) (lf 3162431) (lf 8191201130125690634266) (lf 11745222795)) (node (lf 130304007577741) (lf 1026943869403299936) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 8412724202890844700724) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 1044959919126413348) (lf 893027) (lf 893027))) (node (node (lf 3825410071) (lf 3359091) (lf 8560289137286418513952) (lf 3825410071)) (node (lf 3557187619) (lf 981883685417205812) (lf 3557187619) (lf 3557187619)) (node (lf 5839167571) (lf 8855419052257054507084) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 1022439175163199568) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 105014031999119) (lf 810742499986800684) (lf 1153049059767681072) (lf 105014031999119)) (node (lf 1423205656064114732) (lf 9371729710346070769708) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1126021967331803290) (lf 9372026973210245202010) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17181769944) (lf 6051252710184853962766) (lf 17181769944) (lf 17181769944))))) (node (node (node (node (lf 155659) (lf 69826438225983) (lf 1153018271159943182) (lf 155659)) (node (lf 15100813471) (lf 837765197128482862) (lf 7969876248729490063420) (lf 15100813471)) (node (lf 69823216705583) (lf 8265060173910305767468) (lf 69823216705583) (lf 69823216705583)) (node (lf 1576312652513886294) (lf 127558583541864) (lf 1576312652513886294) (lf 1576312652513886294))) (node (node (lf 1384601) (lf 3277083) (lf 8191327227616722354196) (lf 1384601)) (node (lf 7046897705) (lf 1135019265344110668) (lf 7046897705) (lf 7046897705)) (node (lf 12027736550504451858438) (lf 8412724199592309817390) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9003074085041039229092) (lf 1130525562327777302) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14026940557) (lf 3424597) (lf 6936768493214165762080) (lf 14026940557)) (node (lf 91277957943849737030778894) (lf 1135033558861054054) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062963875027648652) (lf 1008908577555513402) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056363) (lf 1044959919931719728) (lf 2056363) (lf 2056363))) (node (node (lf 1270064576834265098) (lf 3539327) (lf 8191201135623248773156) (lf 1270064576834265098)) (node (lf 103915996995749) (lf 1008918477321011276) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151174) (lf 1008926169741606996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818464106941382832) (lf 5903633720499123699724) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1335435) (lf 17249050849) (lf 1153043559927758862) (lf 1335435)) (node (lf 12013887651) (lf 98961684070407) (lf 1153030369009254462) (lf 12013887651)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 1022435872064864268) (lf 1843297) (lf 1843297))) (node (node (lf 10403045515) (lf 3440941) (lf 747680005273993238) (lf 10403045515)) (node (lf 11611234443) (lf 139646903238740) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 7896044232040197341236) (lf 5436416069) (lf 5436416069)) (node (lf 1044962122311188646) (lf 1022408385615937568) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 12013756563) (lf 3244383) (lf 7674692299359418548256) (lf 12013756563)) (node (lf 8781505959783715651726) (lf 783720903766032428) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845455) (lf 9371927876426256826426) (lf 16040845455) (lf 16040845455)) (node (lf 16175177901) (lf 1022431477239513148) (lf 16175177901) (lf 16175177901))) (node (node (lf 12684845205) (lf 112160790323276) (lf 1153025969352065062) (lf 12684845205)) (node (lf 12752142486) (lf 1080981568917209174) (lf 12752142486) (lf 12752142486)) (node (lf 53332287348821) (lf 1144046255204073556) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 7231862344203410636812) (lf 1859795) (lf 1859795)))) (node (node (node (lf 122887) (lf 3178761) (lf 8191075026037589147668) (lf 122887)) (node (lf 125906229469349) (lf 1144013269854748679) (lf 1153043564893814872) (lf 125906229469349)) (node (lf 140750240481440) (lf 9372080991117006307372) (lf 140750240481440) (lf 140750240481440)) (node (lf 141302345441489) (lf 1022435872199081998) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13758505101) (lf 3211577) (lf 1153035863883120662) (lf 13758505101)) (node (lf 90673421238057828838834188) (lf 1035947767908483077) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443769540) (lf 1080962874132299828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 140752723378208) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 118207768879251) (lf 3342697) (lf 1153029267484344352) (lf 118207768879251)) (node (lf 11879702697) (lf 95668115505198) (lf 11879702697) (lf 11879702697)) (node (lf 15101206733) (lf 1008918473160163404) (lf 15101206733) (lf 15101206733)) (node (lf 17114734831) (lf 1022435875822960708) (lf 17114734831) (lf 17114734831))) (node (node (lf 88521357582479) (lf 126454441484390) (lf 7969876242132420296752) (lf 88521357582479)) (node (lf 105015911211163) (lf 1135032461027147876) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087579) (lf 8412724223781565628506) (lf 6376087579) (lf 6376087579)) (node (lf 16443547829) (lf 1153035863212032012) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 598033) (lf 3326223) (lf 882786895388934164) (lf 598033)) (node (lf 15503532199) (lf 112159112200268) (lf 15503532199) (lf 15503532199)) (node (lf 97926681079912863791333380) (lf 8265060175009817395246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 1022439171136667668) (lf 1892579) (lf 1892579))) (node (node (lf 1140973581) (lf 3195205) (lf 1153043560733065242) (lf 1140973581)) (node (lf 6936768500368374268044) (lf 1135030259721961477) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448837) (lf 9298185932829023305780) (lf 5436448837) (lf 5436448837)) (node (lf 909355) (lf 1022424878693253158) (lf 909355) (lf 909355))) (node (node (lf 5972893717) (lf 3252619) (lf 792723698129174564) (lf 5972893717)) (node (lf 12148170915) (lf 1080962877219536948) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 8486511192379956658252) (lf 14430134467) (lf 14430134467)) (node (lf 13577312604388730732592) (lf 140754334384208) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7010483411371519295630) (lf 94566926155820) (lf 140750105313336) (lf 7010483411371519295630)) (node (lf 1548475) (lf 8043591158634331406380) (lf 1548475) (lf 1548475)) (node (lf 6510305357) (lf 9371972933313251541088) (lf 6510305357) (lf 6510305357)) (node (lf 1007707) (lf 7010483402019495477262) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 548883) (lf 14093884496544365527102) (lf 7969840194643703595022) (lf 548883)) (node (lf 1319057) (lf 963865986829303854) (lf 7969885255928744820796) (lf 1319057)) (node (lf 12819325103) (lf 9371864818334892130348) (lf 12819325103) (lf 12819325103)) (node (lf 15101321431) (lf 1022401787203895308) (lf 15101321431) (lf 15101321431))) (node (node (lf 1138699) (lf 3277089) (lf 1153006177068728342) (lf 1138699)) (node (lf 11879653541) (lf 119855693643860) (lf 11879653541) (lf 11879653541)) (node (lf 15503794375) (lf 9371954891426951331886) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1022407285701640218) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3490135) (lf 7969786161343779700768) (lf 1204243)) (node (lf 97318524477583) (lf 1144040758115811430) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988999) (lf 1135009369000935482) (lf 14966988999) (lf 14966988999)) (node (lf 7584194661) (lf 103360737280056) (lf 7584194661) (lf 7584194661))) (node (node (lf 14698143899) (lf 102263507337223) (lf 7969876235535350530084) (lf 14698143899)) (node (lf 134702322458773) (lf 117658348077140) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 1135026961187029076) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 1153006176397639692) (lf 974947) (lf 974947)))) (node (node (node (lf 1597603) (lf 17248952545) (lf 675621311724306452) (lf 1597603)) (node (lf 29140078370853) (lf 1008905281503756340) (lf 1153049060707205182) (lf 29140078370853)) (node (lf 17248542909) (lf 9371927868729675431980) (lf 17248542909) (lf 17248542909)) (node (lf 53332690018385) (lf 140754333827084) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13624369291) (lf 3408175) (lf 1153018271696814102) (lf 13624369291)) (node (lf 12550758563) (lf 1008923973201428566) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 8855274923874838855732) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498697) (lf 1022420480244023328) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801155093) (lf 3375461) (lf 7231979448788838760480) (lf 46732801155093)) (node (lf 26941189365777) (lf 94568603877420) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978771065159822) (lf 9298167921729048674362) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16980484301) (lf 1022439173821022268) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684894349) (lf 10604306516) (lf 1153035864956862502) (lf 12684894349)) (node (lf 1405154423310975000) (lf 1026940572411920474) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691760790363645214744) (lf 8855419057754612645974) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2007157) (lf 1153012773467504652) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1171591) (lf 3293449) (lf 6936714443421567451156) (lf 1171591)) (node (lf 8412526037914533249156) (lf 102263641767994) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5033746499) (lf 8855247898978539700270) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564909264) (lf 1022399588717477908) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1215980696489771014) (lf 3326265) (lf 1153043560464629782) (lf 1215980696489771014)) (node (lf 97318390292621) (lf 1080983766396960858) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 8265105214304626065460) (lf 13758980291) (lf 13758980291)) (node (lf 132506789388489) (lf 124805576065060) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671546515) (lf 3457387) (lf 1153030366995988512) (lf 10671546515)) (node (lf 11879686289) (lf 1026916383156109358) (lf 11879686289) (lf 11879686289)) (node (lf 16175079633) (lf 1135019264605585484) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 140754334285892) (lf 16040911023) (lf 16040911023))) (node (node (lf 122606352326799) (lf 138549069316101) (lf 8560181059691454447664) (lf 122606352326799)) (node (lf 9224227824150619963546) (lf 1144040759793533030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 9371954915616207143002) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248985321) (lf 5903624714399380570126) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1106053) (lf 3277077) (lf 7010609506107596963860) (lf 1106053)) (node (lf 15503581351) (lf 963882479503720524) (lf 15503581351) (lf 15503581351)) (node (lf 125907571876035) (lf 981880382318870574) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 1022405086409916438) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 3342661) (lf 6936714450018637217824) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 1144037459580928096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 9371981916323250487348) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 1022439172344627238) (lf 1958125) (lf 1958125))) (node (node (lf 10268893333) (lf 3375485) (lf 8560081973902582349860) (lf 10268893333)) (node (lf 1466515) (lf 102265185271866) (lf 1466515) (lf 1466515)) (node (lf 981902380672499858) (lf 8855473095452583051340) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057856721) (lf 1044959923018727518) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140627843072142) (lf 1026915279751708679) (lf 140750642249784) (lf 8191210140627843072142)) (node (lf 139100906021037) (lf 8855247897879028072492) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389353549) (lf 9298240000213807661152) (lf 8389353549) (lf 8389353549)) (node (lf 2056411) (lf 7969714093854136991758) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1204357) (lf 1153061709118423230) (lf 7305793436785970806798) (lf 1204357)) (node (lf 15100813457) (lf 1080959577006932014) (lf 1153035866433257532) (lf 15100813457)) (node (lf 1564831) (lf 1035922479140995116) (lf 1564831) (lf 1564831)) (node (lf 140202833862815) (lf 1022413881831981068) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1812062219) (lf 3227941) (lf 7674566193072293806102) (lf 1812062219)) (node (lf 1400875) (lf 123154362794068) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 8855473078959908634670) (lf 127008023044291) (lf 127008023044291)) (node (lf 108202919607636519910162470) (lf 1022420479841370138) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 3422740499) (lf 3277145) (lf 846764694902865952) (lf 3422740499)) (node (lf 105015105904807) (lf 1135039055815114759) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966988943) (lf 8412679170193105797178) (lf 14966988943) (lf 14966988943)) (node (lf 8389501029) (lf 124809468690488) (lf 8389501029) (lf 8389501029))) (node (node (lf 14698111115) (lf 139646903238663) (lf 792724797640802342) (lf 14698111115)) (node (lf 1098977826827436180) (lf 126454441230420) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 1080987063388209236) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 6936696424625011425292) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 172037) (lf 3162371) (lf 6051252713483388846100) (lf 172037)) (node (lf 88255274414891845003001860) (lf 1026919677798285319) (lf 8191327254005001420868) (lf 88255274414891845003001860)) (node (lf 12685025441) (lf 9298167914032467279916) (lf 12685025441) (lf 12685025441)) (node (lf 6510288929) (lf 1022405085873045518) (lf 6510288929) (lf 6510288929))) (node (node (lf 9887797105876965343236) (lf 3211569) (lf 1153024868766679062) (lf 9887797105876965343236)) (node (lf 33538393350181) (lf 1135024762163740677) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 8265060178308352278580) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227497) (lf 1022425977802244128) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10268876947) (lf 3539301) (lf 8191210140623480274976) (lf 10268876947)) (node (lf 11215841098488869093392) (lf 1026915283644481580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192781) (lf 9298185936127558189114) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 140752723607612) (lf 1957999) (lf 1957999))) (node (node (lf 103364831690900) (lf 119857371717722) (lf 846773490995888176) (lf 103364831690900)) (node (lf 1405154423310975000) (lf 1144034162723766362) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272279) (lf 9298167937122211463254) (lf 15101272279) (lf 15101272279)) (node (lf 7852564565) (lf 7969840193544191967244) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 57349) (lf 3244301) (lf 7969732111551181389844) (lf 57349)) (node (lf 10846892702916925472774) (lf 1026922978548154426) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14161600707) (lf 7896044228741662457902) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397715736690848) (lf 1022413882368851988) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 10671497359) (lf 3473723) (lf 1153011674895384602) (lf 10671497359)) (node (lf 97318390243469) (lf 1135026961925505114) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794251) (lf 8265123228703135580212) (lf 1794251) (lf 1794251)) (node (lf 16175145161) (lf 1022425978070679588) (lf 16175145161) (lf 16175145161))) (node (node (lf 7895918115861830975622) (lf 3408241) (lf 1153035864554209312) (lf 7895918115861830975622)) (node (lf 16174686353) (lf 1144009973467955246) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353737) (lf 8855401037858544992332) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 1044959921408114758) (lf 1974385) (lf 1974385))) (node (node (lf 122606218076311) (lf 139648581017726) (lf 1153035865627951152) (lf 122606218076311)) (node (lf 33539064504365) (lf 8264925065921484406828) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245066907) (lf 8855473103149164445786) (lf 122610245066907) (lf 122610245066907)) (node (lf 140753864818904) (lf 7305586271203111387150) (lf 140753864818904) (lf 140753864818904)))) (node (node (node (lf 1646727) (lf 3211543) (lf 8191201126827155750932) (lf 1646727)) (node (lf 3288670247) (lf 1008918475777507404) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 1144009971320127534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 124804636540950) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436088337) (lf 3260743) (lf 1153011675298037792) (lf 5436088337)) (node (lf 26941189316623) (lf 1080989263820882020) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 918836584202731578) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941675) (lf 124806381371440) (lf 1941675) (lf 1941675))) (node (node (lf 14563877013) (lf 3473789) (lf 936838887815708708) (lf 14563877013)) (node (lf 33538930286643) (lf 1026922980225876026) (lf 33538930286643) (lf 33538930286643)) (node (lf 5704818709) (lf 9372026965513663807564) (lf 5704818709) (lf 5704818709)) (node (lf 141303419314385) (lf 6051171644292049518604) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1297089471455625232) (lf 1035922479140667399) (lf 140751447654456) (lf 1297089471455625232)) (node (lf 16980091061) (lf 837764094328520748) (lf 16980091061) (lf 16980091061)) (node (lf 8389304397) (lf 9298240002412830916708) (lf 8389304397) (lf 8389304397)) (node (lf 1153060609606975724) (lf 6936714440123032567822) (lf 1153060609606975724) (lf 1153060609606975724)))))))
set_option maxRecDepth 524288 in
private def p39918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8c04a936917e6033417a5371993a1eb43fc87a126de1b547a087e31e4606040bf839d1ce60e0c6778cb508a20f8c1ac8bf2a6df1e843f04c9d8f421f8c9bd8c9d03023b4264ed37b0f421f8436f86e126de327476893770e1a1c0c3c6937102224e029bdc7a10fc24dbc64e870326fa4dec3c693710f421f8436f86e10e1a1c0c1af9381812a4acc02b8534a6ff21744ba887ea6f71b7c37093769b6b18246da53778fee4ddc3fb85f50ab64dea9bec7a10fc21b7c3f1936f193a1fdc04185c702fe39cc9be8551090a3d5c2bf9377a6ee17c46c8537d8fee3dbc3208dcf0bea366a9bdcacd159602529bcca6114be4da242ac8550276256c43b53779b22366c2fb855d1aa14dce9b98852a6eb24749b9c96f12114dc67b7870d009601142848f571c6e13c4540489f92de227a9b7c7a126db1b543f0536b8212025264ecc9d0e061fdc6ed936b08661e329b5c5570aa237b42f78d74993b1fd470187f91a7e3d24206840f179e32741068353089d4da61af835d01290f2615183e307914d9e1a68753065d4d969aa85e90e2615d42b982af26c70aac01c5299832a4a62489c9711225498e3a1860d0fa6498a9b0c1150129497e47588e2928b25944a2461f8c3e497a9afc4a10d51260e4c188d910271fb44098799078d4d769508976a6b71d9c19a832aa6b30fbc0d0933aa6af1f443a38810a6ab1c243d785e8a6a7137c38953518eba1c4a9a7c72b106620029a6c5510a694d2e26a8504a62b131c04a52578ff2495c1ec925906f20dec98a488992e622229a4c89725bf4b7c03a52578ff21c4415b82b924ad4d1e44a88d192de2342978c37325e1248649088d5926223529a2c56b0b214d0e10d865aa6831cb43c3533f8e8620424abc9570de925e626f9324909321244bc533d86e64bf2426c84d12ee1ff299dc7f90566105c1eb5339a6261c4a99bc0e90a6d4c8e9918912a6671cec9995335855a0fd4999c0d105e924964c28924902f1fb440b53318942494a410c74f10414b8603a92e1077d4cb60ca932ca65f16bc2c8532d87de4a363fc928ca65705740f9532982ba0ed2993c95d0ed54c963a88712a64725c44c4532189c2137401c531f8fda1f443a388128d43199c350531d8cde1d5425086b0a6370a54148868ea63319bc3398278a4c7498c4084951909a254437a53178dea25dc4c2895092530d4c226484b909624a2493c97b124d4c5627284e300714c4e26d84d700714a7694e8926a6231ad434e530fa5ee2622986c6710ce600e2985c73710094c2630e81f4a60f25e44bd895ea60b496c4ae52f38e3a4bcc3b388b5130a2572981c74326031fb440952ff81aa14d297ec15d075d4bee9758982a5f31ecc2d552f792e2250a97ac2a5060d4bce1508339060d498693086f4922b25144b28914a5cf20649738306a5e31c1c381841507a54bbe06882f6a5db159c2c748118fda2042975c98512ed22ee4b288baa5d31fb4152840f061e2064973c8bb12ca262a972c12102894b8e1de807525c3234c96fc95b10a94b761bb87b5025a0eba351c05b0d460c6413c43a380920a44112825687330e643d383a2a5b721cc0c7c975112506360c7800f03194b6607b81fc824b049c09287b4a5af0db41e952d586d60eba969d2d3221a0a3c88d52d385160a3489452d18262177c2bb52cfa59e458c25b9158a59f12e425a915ca59b089412a82530f9e0e72965c22504a94b2602d82a9055609e2963d139095a4502962c29305220bc295fd2bf229a12bc8ae5145a28a12a42539146a28b45442579144a5871ccc39686e2a2ab3afc2548ec0879f0f3c8aa84a722990f3e25684b322890c7e18f83cf258308ac15d52bf896e12cc8a345238a464af4251851708b2141295ec4bb097a141295dc7f9055a1c4a95cc4d50e2543c6878910904fa43f2878c283051243c295bc28b076d4ad64ba88bea56701742608094a56306cc0db83a0913b25d444e40118022000411d8723047d23e64b988f8884b1fd43ad842510394abe3f987310f962002956c41d08954aae2658094a55325ac4b888dca4ef1fdc3099276a54f02242e452a58ace16bc2c752a38eba14ea950c98511b14a7e1ba826907594a764248986a4ab49542f5529b893600e294cc2ad07da0f5a94bc7ed081e1d2c152881724de0f22935c6650f821c8c935529582ba1692941c7f725054a4e205873925214a0e0cb862525054a463f9883110014a3e336868ca51b10641b983d4a51722044b78868a513381493ec40524f94a1e19a82c89bbf1fdc26c85e8900f201c6ef52698ff20dcc20c819507a9377e5e98e0524d217c46ef92858fee065c941c4df0bcd49a631285f11bbd499607481f49aef1fdc9324807880a1fcc5e98d771bbe065c9419269100d4a0e3f986fd0c4a179a940c7f30e6e136440387a50bd135de3f985ef1aee1cdc3e28806a4ff13143ef527d8f8a1fcc4188802a4f7092c04a52798fee15b4310927789be178a93ac7f70ada188426f85eaa4e71ef439383e50ff949c63f68815102e1e4c37287fca4df261c46dc97b11b549b61b283c6a4d708e433f52698fe61e9426f85e8a4cf0fbc1e9526589be15b42f552638dea261c930c97b12a5497e3fa882b084e208292ec45909761f1c240525b930a260a92cc5e90f660f6292bc5e924ab15cc2ba8038a4a719bc3ab82770d61) (ReplayFast.packedGroup 6 0x1c7c42653df8f4a16543f153d180ee0214010808701064f429eec6b30fc14f6e3dc871f0cca24dc463867f27b315fc1c553d78f721c7c9eac7eb0ff94f4e33793c6a7a30dcc20a936d075e4c6413c86cb0e9a1e1c3f386a90b36155c2e453cf92ca22c29e6c04700924f2e8c89081070a47ba9e4c7510aae14e2936c2a524d94f1e3658952a78b4bac12e8335060d4f0e3a885570f194bae365874d0f11260e3fe92eb13054f063068810909b213446c495592aa4efe10689d8a7630d649d853bd931e4c7a4aac95506a64eee20e844ea76b011c024836d07e60e8249ec389119724f44b288caa7670114024834d05520bca4aac0470092288c9da895514923bf61fe839892ab012c3f48b030f823bf4359866527764ecc228844f140a0f742068421082a1c8c1508b2b14ce19f43f6836512aa24fa9ddc7c10cca0cd41ac8a050e460a8433e893b12e222bc16483dd07be112c20a8a66a77324ec4b888aea76b4ed49dbca49275b1f249d653b580961fa45818239140a0d649d9c049008a4ec620082f8a75f1c1c3c6539b896a4e6a954d2a90f3d4eb6023804906d60e7a45ac98511694e9e11c8edaa7374e6c03a537380ea4e6c061536f8092012c8cc536d882a0eb297fc46b23313d8609b92e28e9f1d3c40e4efd9556012c3f48b0300921d443c487870aa22a34235919900961fa458187e10f92292411c835914093bae20f83ac93f3107c2274955a4be0f1a4a9c74d0d5522de3a983530f111fa633687c70daa1a322a5c54b0fd215443fb88b712a62b6c2f98aaa92a71fdc2ff89529287259449e48b7951a29e42f8855714f91fa62a5804500964dbc36586b313f21fdc3fa87e90e1a1c0c3fc878d0a1222dc4a1895394de17dc54b49438fee17fc2fa8a78916f0cd43328adb1656299c5878a8d0fa21d1c1ac83530e42134c5028a230546103c37a895512a625c44bd8943116e1a6c185848725fd2196027897310ca035a739c40f1e852c1644b82048d371d1c34d485392de214c03a4899921a07fc4748898922b15242add37300e9152e3d08b0526de1b84381855b0f1a27e42a5936d274e1b2c35986750fd21eb47b78ed101fe2454791817106be02542e1817b02fe3a4c7398051007e3bf47b084a9275a0d6412d8eeb050e4b8a9d6c7b90e3e19941cf839d04660f749d5c67d0ffa3d5e49d897112f93bf6739803f01fe128c01b84591eae12bc1a98e9300a23c8c0b882791dfa0a049714315862a09e29d4c5970b3607da9d3d3710fc54e9648c887d92e621f29d1c5c7012925a64bd89690f3d156e4fc936f160a1e842ad87e290ab215403a53a183fe4df69be8880a56b246c439c97510e521762fb8d72868b217495a8344a73f0f84602539d97f60f84605539ba6f621429bbc895040d156e2ad93769a9f17c46a753778f061b849bb53958bee17c453f53778cea15442428f231e2a3d5c9bb828b008602540b0817b02fe3a4c73981190afe04ec4398975119e0ef29c9cd8f0bfe35926a7c5f70bea353a9bbc05b00b24dda7a4c1190295152e9b786cb0dc22c14381854b1e921e329c7d38f272635c42f98da0a72717b42f78d56a71f37546b485f91b2d3d267a4841d0f421f8c3d687f7271615849c9938f021202542e18181272a4e6c31a8ed0a7371fdc3fa93999bf64e5e6ea860d1b7d4e5628f8f78831f063c42e53938ac2323464a85ed18f94e3e3d087e31e921eb49c5938f1dfa395417f8f14a723129c971538f8fee1fd4386870304f2107c01b85610ab602542e1862d271b128c29d45618b8e158404a538b80b2016c1d84f498f421f8c7a4840d27164e3404a8181089d4e362068113089d4e2e20687ad2713016402d83b4a70f1f044b5c97112d61e7a48ec96f12394e16448938392e621929c0c1ff123a4df64b788948a97152c48a53798fa21d1c29b85350c0a121c40c930f0d3524563d087e28a974dbc37087830a962c143fa8b2d26f237ec9be86050d9638243fb8de90b5a1acc4fc86650f5a1c343818db10ad20d7c04a85c302f63734316835319521d2448a84870a6a07b41d749158faa163c48a869aa6fb1fd43fb8de90e1a1c0c7bc86071b9a14c429b85c3020e4aca9bccb0526de1b843fa854b165a1e0c2e380951b6204343fa87f71bd21c3428585f31b01152e9b787830dc227e433a8b050e1a1d7c9bc862f0b8e152c9b6c70d0e064db22a5c09501da0434083850b090a3dbc71b8e551eae00f42798099095e152c05f890726f725d442e53798fee4dec6ea8adf26f14dee9b786cb160a4dec6f9937d0b8605ec6df860d0fa21d1c3fc8d37066a1fa43d6835906a630fc64a82a3081e4b9c12e83b0a6fb2bd49b4537ba6de1e0c582870d0e064db49b486091ef21fdc3fa85c302f618b49bd841f1e914dee3d6840d075d4de6582936f0f061b849b88f6f0c823b429bbc7ad07614dc60c0811101294db602b805d0a6932761f183e113c927e63d0936d13f12c1638187a10dbe1e1c26487de94c3044c04a49f9a6e232743d087e10dc21b7c4fc4a4183f611424fccf231e8229044fc83df07c20e0c62193771ce5290638187f914c2297c9bc937b012927e63d6870f0e061e84520839d008e27e4582809526d24dee3c6811308a127e61f1804726ee27e404a9369042e11429bbc70f06b211445f9c1b305e929065208cef147a)) (q (ReplayFast.packedGroup 6 0x1c14299526d88b2128a931c759103549660b892e2a4ab1fb49bc491580aa24527a4c03d26e526163fb936492f71fb493149758fda4b9a059c057016525ce012938c8ac3157c2b0497186724bca4b7c7f724a925b602492cc8d1b19b434649678e964ba2291c05d0a4525963fc925892c7199c9f8495b8fe249b24acc0511e911a6e333869a92af1cbc9f1431580b60c524a7c37326d90f263f883c892971cec97749498b264b4234fc6670d3d19ee332867a827300fc09c423d808208f211fc041047d08ee020823a88e7010c239446f808611ba236c04308d911c60218470818300f406040bd807a02f205fc03d017d030e01e80c2829701440a5414d80a205320a4c0510291036602780d881af013c06b40db809e036a130c05304c1098e029826284bf014c12f413d807e04f223ac04308e909960298264827700fc09d448b80aa122a246c0550919122602a848889230154248448f80aa123a40ac7ed10291a76333869c927325ec49c4857930a215a421c95b108523ce4ad88f29143256c450486192b6218249ac95b1295230e4ad88c290d7256c435490b92b6242a47fc95b11fd23f64b7894891e325bc478488192de220243ac96f10e923ae4b788fc916723ac4594917926a245a4a6c96512ad24ee4b28962919325c4464490f92e2243a499c971127523a64748932925723a449548f791d223da498c8e9129d248e4748922921b23a4486490391d2240a496c9311299231649888c4915324c445448a39262228a420c975108123be4ba88ee911725d4445483f92e620fa473c973125922964b988e690b325cc452479f92da1e7a42bc9670f3d1bd64ac86f480eb216403a485190ae01d2427c85100e9211e42780748037211c00d48439086006a422c84500352106420801aa6231d043339310878f1fc41e343cd8fe20f321e5c7f1079520663f688188bb71fbc2ed467d8cca19f233fc6650cfd4f4633893d08e9f1fd43a749538cde254a4aac72d12a94cd639d93348a971fcc2a552998ff24a629b3c2a926cd20863fa8820a69f1fcc9a746a385261a8a98dc66d26354b9602392e4a6171fcc98552d78ff24b5a965c29125950c7e05a831e84f3016c13c44a380ba128a40fc7f5103d20763fa881c90371fd440d48238fea208a12ac04904a9179e3fb85e68bcb1fdc2f243db8ff20f6a2f5c7f70bd5178e3fb85e28bd31fdc2f448038fe6200a118c6730461118633884608d6319bc358415f80b2057a075c05701d5034e02280d2828b011c0a2468f8cda1a3a349c66d0d251abe33786ae8d5b19bc35646ab8cde1aaa354c66f0d51094e024825284b7012412d42578092095a12cc04904b111fe025847e88fb012c23e44838096120a240c04b09011216025848487a71fe41e943d58ff20f521ebc7f907ad0f663fc83d8a4e71fac93946918cda1a4234ac66d0d2920163f9880490031fcc40047ff8fe61ffa933c04924cd1fa639487e8a7671cbc9d953558fee4d5298cc05b263110964148424a4bb012c92e53ff85860afc7da483f907e006a48ac4a9122902ce07580b101661c4a9fec075027221cc428445f894619c422f87b4a7f71ed409993f4a7f31c2c15c82b70f6a4fde2b7857100714fd6385870901724c329f9c1c5037e02a406953f18e8e1a729e3c66f04ee4f1a9f7c72304720b229f6cbc70c122ef29afc7510cde1b2c9af529580ba16a26e4c7d10fa6372293fc61925291a363e3927f0d194eae0aa93aaa7d316949f3c7a50fc54e3601884e127194f969d18660a7c3138407280b8a7a312fc2628460a74717149d153bd82f61f8a9d5c5c30b514bae37087e0a4cf01f4014825692ab1d442a8878c91b305441d742f38a960124023895505e6236493383dd07324f9a933c04700923bf493348e391c623ac9de484d8fd62132933d26705e60d4c45b86b312aa012c3f4841d089e08344e587270fd619943dc89a904724eaa943d25b126d499e179835327661074227820d13412366159841706e6499a179c04700923bf42a5895527a2012c3f493e711b21d3c1798a0d147a28a4526871f134b1ee43fec2a511610bce2a588d90e9e25549e893e700961fa43de82f30e4e1ff450d8a5f160e0a84458c40f27c91ff62a5895527a24f9c46c82f3047222c450782a30ffa2692458c23912aa1c9c2a5874f27ce0a8497588b106ca103c4ef928705920cd49d8c20d089d4a1e33287bd115e25c449d88c90cfe0e2c2bf8aae91630a8411c89ab0ffb1c9c3de87eb0ffa25fc4b2820d11624a1c22752eb809208e48ca42f3808a01249d8874f27a2011403b80230092021404393e127d2103c50489df06b20bcc4fc92eb0e0e1c4496483b302ba074c0e7938ca7d7084422748d992aa4f449f388d8a7634ec44f153e9808a01249d889e8a7cf011402483dd27c6327451483e513d14f8e1ac82f891b310349e8804b0fd24f8c39388d9141a28f451482a10f72108452693e58e96260e3f58982a79b05b497148d9881a1fac02587e9279a286c52f926d11b226144bb9272a79b10343f58239279a283c1b282a3078e23644c293db14294f3611c801d010201dc20f80eb0042012404293cd232209e421992eaa79b012480293cd086645b417f9178a7c7011402493e3276227929f1c40d27c34f44022804927621ef43f5804b0fd2278c4f489f524da) (q (ReplayFast.packedGroup 6 0x12cc89d913709fe1a6a038c0c1227a1a14252868b208e450c8a092c7096e12cc89d913708b211f4273951d2a1e01bc04c94ef018244f403885830b36256484e55178d121202097c12f0f6944b608c813a9d770464a864eb98f6a08a611482568d17546ca8b90f901761a1475c8ebb0d1644dc2599141072e05141ca81c0872f0a640198125072e436e34382568d17545c87c8685094a3ae475d90db225a0e540a2803509021a2c092551d8a9e172286dd1212a36436c04d806f058602f442f88d100e201cc1de551b866a06bc22355198272003c05e5517846612948a19141258e12cc89b8459090211f4a8ac7332a271f1c34755118b061722a83c3a90f6953ee44f885f0179450e0609143227953e6a53813aa207046c09d40c1895644e402e84b1226e12d489d84b922821a14037851b1fde53e427384ff0aa63e8498a8099052a0a6414d910321f2444417f82c129ea219c06054f9895644e425891371147129434dc45908f91a1625294fb227a12ac2589139226e116424094fb227a12d489d84ab2272541c34285170a36128489f86310d3642740fb858717511a6ea7d913d095644e425c91410d0a1a9488184b1226e1a2487c82230cea05dc8909047070a15ec45146858d3653ec89e84b1226e12ac89c8459096a44ec25c914100f6020c2528eb91d7649b428885170a3211f424084ff09fa1a1438987b50b4a08bc0958177007202d40de469ba9f24274a8394fb227a12ac89c84b5227612e428b851b0a3244fc41181f70b0e18c45e48ba909421a6c5e1550f8a363fbaa7cd50729f644f42589137095644e422c84b5227612e48a0808900de12942cf926d0a363fbca7c85630d8a11faa86c9592a1721fca84c8730275541ea7d913d096244dc255913908b212d489d84a50a9e11f2a82c00f017d228e0388073047e228c09e54fb80e612940bf9121208e170ca7d913b095212bc25b9139226e4504936849d0d4a1a5c88184810cea1a2487c8385044608fca81c2632a03216444d48a3914621e2a7dd14329f553fe1118262a9fb116493686c7090153ee03784a522824b1c259851b226e3fbc22c847d29f3139c27f8fa129e30264a784867a6f6219aa58c1392962052aa7bc377007153d604c80d8a9e7026403794f181ae53b443351438fba450a446c64f2285220608e818b0296220444654ef90fe53b69bd80bea9d7062c444885a9027496c9508812a9d31ec41d854e78fe21e744a688df1316204a3cec7970f3a539698094bfa4de0f1a94dd3f7297e168c0ac929aa9c70a5c12b54e1a64252baa6fc165299a0474434888102954c560259314a9bb1a2424254db814e034aa6cc4d52869535ea6b8d9d0be2364aa6bc5fb0bea3742a6ac60b0c1a373a954d2a912b53d5e7ab867aa9a71e641e354d1823a0522a67c0f301e24452a66c09f01ad532e07f80f51fd153264408148a98f00fc021804120b53bd67ad8ef50d323dd2a62c57b02755176a2e80daa9871c9c3dd93d4a98323a444354bfa7ee169234dc7d1263e4c3c34d54bd8f661692936c4bb24d952ee111823aa9730b7c12a4db59b8e36d46dd49698ace25a21b3c6b30fcd08d61b38235071552de3aa94b584ea1ac2a59c139296321cc43f54af8eaa1c4aa56c74b103152ae14492dea9530dcc20a83d4a94f218443b54a5a5be247c2db54a3a7f20f4aa50c7d31029527e13b83b4a93b04a40af549b8e72100c40049758e9625d2a4cc373082a0f4aa4bc75509421aa2a4ac2390f8219f2379c6f30799524e20a83ef089552461f0895aa91f1d2c40b548d86d6501aa45c7d70d5151161f69444a9131f143f1548786ea09e2a42c36b0735520e15482f4a9030aa4197547f8f9e1ed2a3ec2a90e2551ee07b80c2a8b31084a2c547984720e22a34c72528d1519e1f99466a5af0db49fc92d6a8ef16fca36543d8eaa50f2a3ac7cf251d51ce0538038a8e31eec6674c9f8e96327aa1dc417287551be1a4844ca8db1f243f1546b84a21a3aa34c7271825519e1b683d4a8cb1acc355543b856650eaa31c0d10e760aa41a482f4a8c3215c4bb545f866a4cd29a4d34903f951764298868a8b70ff422554598eb22072997c567265d515e38882f4a8ab02242b1545386da0e72a28c873109d513e39a8694a89b1ccc24052578342495aa25c4d92869512615183650795511e2029290a88b0ab41e9455b8ab6151aa21c24505e1510626c85e2a87f153c32e543d894214c2a1dc3eb25ad50e622e847ca86f105ca0554358e7603442855433a7c6038419754318f8625aa991d3230b2150be2028804a85b4bec9ea542b87ca08e4a14c3ef2321509e3ab86a8a84b08a4129542383420fbc92b542191de11baa0fc46d11ee01d2a0ec7310f961ffaa0dc0b30a6950668b291570b124292346c6db0d19505e10d8660a82b1ccc23d928ea82725a44c35411815e03aaa07c3f307b150361418852a8170acc1e952d190a223141a147218e424b42a04c84110cd501e3e4839ca80b052c43e8846a5cf023c2e187e725ce1f8aa01c6fd0ffd50062028802a7e3101498553e386a20d3c04a538d86ca0f329bcc4df0bc5206e39b88008c371d6430d881a8c4f189c9315373852e096a9b6c7c50fc14d9614d86e2a5e70d5c1aa80948c231844977c56d0bc54ba614d92e78f8e1b8a968c46b0cf54b3615283cc8a67) (ReplayFast.packedGroup 6 0x59562bd952a8d0f1a1c1d1565382f616640af565191aa0edab27c8a904c5593624080350289592e01b8033090202440a25649806e095ab23c04102d2014425c94aaac8b059408e93a102914ad609d92b50b69590e2ce812d02bd590614383b6a54f0234953563f84361084316963d89be17a2b1dc279005e03aab1cc27d044608fab1bc1631d75001647f92df000a1222b1ac1ff25b604ea955c115255558ce02184b125bd58c604f80d8877305c41dc562f815e4c32b16c46b1ea5537e07894deac4f1c2cb13562b80b2016ca744e659cca3b5c78c83871cc158a60788e4cac4f0bdca7182f4ac4b102c39c96238f464a42b10c38302da04e2b0fc1632c3b04640a4561b913a586646783b6ac2f10ecabb5615870e52eab09c1032c23029c075560f8092011417b56078e161ec433686730f460bd417895bf2c0d583607b960b813602f2a71c66d0ce6538ab04c10101e63932b03c39d04ad58161c38ccc9ccb581473283811cb558161c183851db5580e07b80ff1c595466439951886831d8c1a055d7897e575ab00d6011d8a3b1c31b8ec0ac0358047b186391ecd5806321863b1ee157fe73485891cad57f64a688df079557ee17f8e52abf305a42c395f782964e942da55f581de4b7aaf9c0bd2be3063c0ff55efaa622242463d2a1118d57b633b8ebcabd705940a555e980aa014474355e78f5e169c28b85a4abcb15fc66655e381be14daaead5e12baa3b12af0c6410c7e3d8aaefc66d0ce60a6412b55dd8a7e11ac7a6435b86b61e32aedc66d0ce21202aecc92d10a1575e33786710b2e128a1a0c2ff0681575631e8ec0ab7f011cadf55d38f6219bc33983af076210b413c55d18d6a573e7738e71070a3c82ae6c4c30901572e261810f09fe158a471c40f11c6256aae4ced70cee3c6aae3ceb31d5a0e1472c55c59eba3dc42c48e8cab870d343c455c1852609e2adfc12301524c32adec66d0cde56ee048808f0dc556e63e59290ab6f067c0cd8038ab6b1d643158822a8d71f3ca3555b38c1a182468e4d1b9a36182c6934a2f80a228bc7f14921877a24842db55b190a2235495b55af8dee1bfc19755ad8746567cad4c735251d28fe1f5928c945f56a43e480532012404cad48055204e4b947ed8a2f205a49743e387db20460e8c51f9030945f4b947ed90132b5228bc2be95ad204528be0299009145e0e1480287c7074556b6ad4805524ba409aad5c459090128fe80283850cee28faad4c053201201548138e550fc6166c25f805907521f84352845eab4f137c29b55a5840a224c4398138ab471a943ef55a19fb60e1480952e582ee4b92acfc22504a55676149829b0d5d0f4e1b983ae86f3095c1d182990d550ade1bc82b707a5566e34a8299251d566639984790d29565e39d82f6a917522c3da55959f82463c16091c6ab270414a08559189b2179aac7c3590f114a1e1199286ab1b21ac447558ba85a20423c8d3690f1f1e4437b878eab131cb42ae8786ab0f1f149a7558582f2057aac1c829103956064bf893b0ec94f063e993c0a6ef214c9bb557f870219f20d1c1a307a955f61f89498aaf71f3c128957987f60e6aabbc279075922fe07c833f017a4dec45f557586e60f4aab9c94d0f3d55c62df87e2aadf0a6412d51978af6465aab6c6c70fc955ae1b587b4aad31d0c38d95678a7e1d92ab2c2a3078d558e35983350ecd25ee269897aaac3153c9a5555f84a21cd417849399272257aaaec37102820e72aadc2f905ea09141578038aab31ad433d5287a50e19f2aabc147075d55563de83e127a9554e9828810aaa306141e6554f8ada377aa35c73528d54b5e3fc92d69be3201c6f8554baa96553c60c85f11845553e2f685fb1869553637082f30129552e60d8c310bea30faa8ed51d08f955263ed87b4aa8f03c40fe5545870a08eaaa1c12d02561ed2437c90310dd550642f88eb091154fe3ab832aaa7b05ec2cd815eaa771ac4371450f8a1e1bf4283489981fe22642a25539827254de1db953591aa21e2a99c4a708aa04eca87846c84c31a6413052b9890211f439992b8aa6321f40a4552f807a03ec423552d8dfe1c4428547718996158c3bb87710e2554ae9c085b4aa531f3c34a50c989821a9496192b88a73240c44345338a6614e2462c05500a243221a0c851118a0d02a93c643249d549623688f710c5548e08a8562aa430a6c3f3551f832e1792a8dc6f70e0a142aa87c8f710f549463b19250a9e718e490254ef8d6a11ba97cc09f10c945062568852a26f0dac1d6511182ba4be499448a38eae09dc355488d8dfa1c4417846858f9a4a4227cc4f90a021c4a288c287008201440b392de818316240a54071894a01c488880c1022a44ec25484af227244dc22c851108f9146626a850a8a23139c0389111018204347d0810729e63fba060c07122221a1425288a3226e12cc25384af228244e489d829b0f064acc02280c10a32146c288850d0dfe4b0c39d86a506660d82060c8a3226e12cc8a08071222212bc89d8783018244f4252888d0ac5228e03891110d0a012c451913b095212dc89c914105364aca451c04b00e2444434284a511460a6c04a92c780b601641d948a3809601c48888685094a4b1c02e8459012a0a5c45184fd2a2612028a1c6dd09091a2e4a2879e80e301c47d091430d15411e08194da8d1712948a092c7096e)))) (q (q (ReplayFast.packedGroup 6 0x2dab3fc4c92cfd5c5625d97148b6f05bc2db5687894e5a1abbdc1672d71522e337948aac0f1be4b03400580aa0012b1ac16b2c69547625e951caa7305b4a9c53f98ff24fe222fc05d08bd09462038250aef305d41de574d89725d32a78c0ef29e15afe08e96beaa134c64a8456f381ea5bcab4bc0f72d2d56ce31a96a4aa8f05940ff4d1bab66346a3cec1712a8d1bae375879caeef20d49f852e781224b9a4b8c74512e125b6148896ca82b0124a0a446d897211b2530c05914c159660b69658aeeb03d4a66577381ea035ab39c4b32ce551fe336947e818305a4060561584fa5852bb8c16b027509861418260aa8b0a1caa254fd898e53f2a44c83129115dbe309943eae9f0a64ba7573b89965cea86dc29921b5536e08194daad3b05dcb4e567b8c8a59eab3bc4c72ced598e26f9662a97709f4a5d56278df2589aa5cc2972971533e07a94cea9970404a6554698e3251a2a31c40128c551de41d947692c71f444b1495982c6256218ac2930629252622e89489a9f040c6a74a2f809e28baad5c4bb2b5556d621895b4aedb1314aed454b8df6152a965c04925955cc63ae80e9066502de09780b703490dc61b89730a56b05bc95a536381a219b426c89850a1a1c4c0cd819f08f24d8abb5c25d075956661a694828413082c104809484a31f3c128894b2b320abc155803906e205041d05767aed65d9c6cd576b8e2a1c5c391871f1b3e306c6d088330807100c4025767aece368438a87cb2ed6100c948576baece36843e58c1b0e3a367cbb4c405269d5d9e38f8d9b0e325d8c6cf576586d655eabb1c6d510725a4e3e387e0a677065499d40dd8eaa1284358826f296e525c1b987f90cde522c36883af0ae216749fb8155264214ec06e9692aec311fc01880d2aebf0a5c129575d88fa5c24240575b896a04044235759823a052ababc75d282151d6129947504a95d56111823caea716fc2d457518eba14d2a6ec4c729b95d3e3448256a98b046c0b794c4ae9b0a3cba5c17510a55056965959f0f9e5052236c1750b75003602188f110a600342365749820e5042ba3c7070e2214eaba2c18f25b15d0e9bd970aa9e313d4a7857418dee1c1c178573f9186225ab9ec18102264c52b9dc4fd0d021212b88c10f2e215ce627f96cca5570a6c9555737822a0a6c3c18360ae6b044c2b1573385fe58c2b98c36f00715cbe01b825490cb21940ff572d8ea21354396871294c305e4530419d833a0664986557986d655e29efc5a927be168ab6ed4cd023a5b72198d38310fa035c007814886530cc43838328ae57199c3a08950ae531b1c45155b98e6256e2b93c98f102d51161b9841528895136a26850a8a0f141c28587332b555c961b98415075d502e1b9940aaab31c5caac57238f4e0ebab90c7192aa94bbe31192eeac3b0464b0e571f895e5a82896c16322595c76b2187b4ae3716840af5719923e16e2b8bc53324da5b3426a87550a6d5c5622c92b8ae2719dc6c3571189fe034ab87c4ff08f95ae61dd96b902915766aec86c082635a04251412f826204bab86c4f32e17026407780beae131ccc347570785b21c4ab82c4552d855c0e31985cf0c1d5c06111825eadff010c25792deadfb07fc97cd2f911215bee013801f02fe132404a55f1abe202fab7cc64111315bde25f8094adeb00f407f968b82ca5a2ab79c4f329e15bc605f96ef90c65bb64868544add7240c03a56e981365b22b73c4bf0302165c32485c8adcb0e141df42f9899a5b6a177c2ef0dfe0be2b71c53909195b8644188ff09115b7e3218204adbb4a2c0a456db830259b2a84c3770f6916de2db950912355b662828d4cadaf115424456d5898e1202b69c4c109455b4612995a904ad5b3eaf781fca8ff0daca3f56cd88b212ec23e56cb898a1722b64c0fb09e202fab63c0fb09e602fab62c09b017d5a960b596a4ad8712a424456c18b9e2ed2b5fc1652742052ab5ec1492d770ef4b5cc8d5110958760b1950b2c395ade07794f0ad6b1bf429d56b3838e5272b58c09901de035ab57c6d50e521e22b56d54302bd5aae0fe934707795aa6439889303f95a9e1d387b48e9f209c3a756a5823258d2b51c1db2cdd5a8622a969f8b1a1222b4ec12103ce057ab4dc299256521964328890ad3313bc44c5697a6f623bcb4b49df93c2277c04a569789ea11b400980bea28301548a05695803e009c04a5693803a009404a569189521512b3ec1df2cf954669bd9518ad1f05b41c192b72a6a04f200bc017001e13d4a9280bead1b13d405f568b80a24d22b44c45b08fd5a1e02a8455283d5a162ac93a2ad0749b4b40c7550d5559fe27f94dc815b05ac88140ab815602b4389567d8b3259bab3dc4c902f616642e45679807e081c449889510e6214c004813aacef1a2423f5517898e545aacfc2912b3d59d6045809301a600c423e4855807e2152b39c4550d32122ab38c1e128210d6e397835aacdf05eca4e566d808a042c04a54db8a02536ab35c5150a421c4ab34c4c90c9e158ab33c88103165996035888f10c202fa9c9c4a708aa122423688ef11f54e3e29984d50a62546c6a7c75d2c2135366a7938f272617ec2fe8d4c9a9f353c9c756638c4a178ab30c5250a5a1c4a18ec313063a1c4ab2fc11b2cbb15fca99565b83be5272b2cc11b070a04e2b2bc037093a09e2168c281076d0b1e16386e905a1) (q (ReplayFast.packedGroup 6 0x1266366874d09321aa2c77d49716b163b60c980e303e963ae0648193038163a606484db0a15639e387832eaa531ccc9899529007163962349376aa5311e428247cf8e521f3ca94547d8eba51f2165c2a106720b2ac71d2751b81636601398d8b1c3224410058df8e5e1e22c58c74d316163760a2808f04ad6256c4a9362b1b730149398cb2af6b5ed435858d980f60512c6bc08906c1635602c805703dd634e02580450a19557e1a4955eb1a31364c5d87a50bc5633e202958684070ff41ce4201840201ac10158cd841a07daab1c2b12ac562c639498b0aabf0aa4aaf58cb841a62aac64c2a307c6622c9ae83c6af530fe4bd4529da53a4f02c63c743278163161ac8954b1874b2c1d858c18e2e0ce4a4a93b9a7724fbac5fd2e503e5232e11c949511960e2ac5ed5ab0a0962ee39b9290918f0d9415182390796231c1c554e5881e1d2c15294e4b173107c97e53798aca4de2342c4090d0962de99b8711065d55ce3f686670e8e55cac5ac62903e562ce9508936b1631b143c458af8ea61fdc3969864b15b084c22758ab88020d6422658a9832e629e3129264b14b0dccc51c3ef286d62869be814cb13f1c1c17a589d84e20eb2c4dc7b329ee138c2f5589988f21182c4bc19f09ca17aac4ac70726655e9e1f797a6b1271d1c35048b187c60a8c39388b0b12318345d4588f834262361f794a8ab630a2cad8588b87c6530aa30c36528c25552a9fc2a9069254fac44c1bf038a02a40d25887822262161498360b1071e8c33692cb07356206210874ea9ef0dd4a7b587f832e61eaa60d4c10c1d61f626f86250bcd61ee3118d7687934d741e45529af7a54a2c3cc049008e0e82bcec1772f3961de0748328b0eb1d442a8878aa4d30fe49345873a706036ac38c74b2601602e9aa980b0bd11bc607481f68dd71bc4375430f81aa0c3ac37d223242a15f48404a3f832a28fabc3c7532f0d61b63d285aab0d703440e0586987f2068494057f391b65fcac33c3f324ad619626c8ddf26aa602e2b9857530161c4a447c72d0aa21462421c843111d618e2a884d50a1161861549332b0bf1544a6c585d89861212c2dc64123b552ce08c8163296561661fc940ab0af5f84286585586d6050c1ce547d8e725894a3e5853898a1212bfdd7fb02955ef602580490d2954a6bde9528b0a307ec0dd584f820a02cac26c6b3292d612e26c850aa8cf0654a3358498bfe17d46b558478e121ed2c22c42d26b5610e3ea9310b083065cc0657c78c3a5f1ac1fc7550d5160f61b887b4b0771eec3f598389af71eec3f58d631af660e62b397e4b06f137c2f3556384e6558ac1ac7c90fc960ce02280470379566e3e3959ab0631e943f2540f86da503ac17c4b710a560b63ae8536b05712dc2a257c78a9e5f1ac14cc450d6a3122c13c7a70fc960963599514b047016c02e86b0b04308941d8581f844a09e2c0ed38503fd606e0b28898abe3026c07b95f0b0331ccc94754b3a9660522c0bc11b0271569608d816b2b49605696d81feb0272424478846eb0231ccc34857e58cce5f92c07c8a910895e661ba9798b01b137c30985e6b0170ad41588038b013137c99b5807a59644dabe4c7bf0e365f243905805817606eac01c4e509c60dc401c8245073552163e49484b00310b4a4f57ff82a2060abfec0d12a5a4ccabfdc84311055fe62b687b4afef186499557f5806e11e4acd57f3830a0f2abc5c75d09be184cbca82b12f155fc612e86aea6a71d749a957ef8902143abf6c27707595fae3ae8530927324e43b257e9885a5e92bf3c615032e5642bf2c7d512d5519645d893b060e1d9c12e9464afc7048c0a257cf898a11f2837d7cf20dd5f8637e871105ed5f7e158827304615f76024804505dd1d6e0d28123038910be3ad842f104554a6a9497d90d1d5f6e22e97d9898e11f2bebc71b0e2e35d2beac54f0a315f4e01a81a4afa3043406957cf8af615fc8fa57cd84960e62837d06f0af241ca8e8d1e10af24742841c57f21055f2e27d85030e255f2649c8766af8f135499b57c5898a1202be1c7450ecd5f0636386aaaf7f071408693f2af7b092401c540b8852502abddc45b08f95bb6b768074af731a3c34984bb08b21ccc23e55d9896e5762bdbc17f02895ed602e849f00715ece35a8e08a8371c1c385871128355ec60bd815eaa7f09dca9f578baf16178abd7c75704e608c4ab786aaaf5b016402b81f6af574c6c13c57a9832a0f5abd3c19507a90b3638e82ccaf4b1874932559b8d2a566c12953378eba4cdabd1c72f0f19510e1559442aac71d5c19595630d555e863598766af3f037c299579d8242057abcdc2332f2d5e66158827104615e5e38f87b90cf95e56bc895b70bca179c2ba84e500715e4e13a8230af2315cc27185e2af1f1364068978d8e7614322b8c15d094250f42d594b70ae24c82bc5c7af0e255e26bc487b30bc55e262f385e30f4a15cc1cd82452b6d57f63a886130a6d55d63f895fca6b71d5c45182770d664d6a9e9c2ad2ae94f169e293d2af0f0aa43978712af0b153ca6c577d87be5df2bc1c3e505420ce493993ef2f0322cc4c0542da85a4c02bbfd55526ba5242ab2c36507be5592bbec36505460f1c46f93cf27de0cd4224567982d659e2490c1751241553636f954ca1930a5486454e18cde538294dc6292535528e3fc94a2a4ab199c92a40b78e1a) (ReplayFast.packedGroup 6 0x67bc52e8d0700ba015c41787c50ffe1bdcb5a4a57b3de2974683805d00ae295c2a7853294af29a452985ff14ad67be317807b00fe1724683938bb3ba1ecc9c559ed8ada5102cf4c07f0b91341ecf48a5d1a0e29a4cf685f114b567b6cf4807b00fe18842e459eb80fe01ec2e44d078f8a67ac6838a52b3d767a403d807f0b92295c31085f314b54d363a8805d00ae13549a647318e621f2ca2359e98c3a26b2cf3c7510dfa144c3c359e5897e132429859e3a66e670cc9759e18d961aa2b4dc0492d35677e41c87e083470db40d159dd80b201742d559dbaf3a5232cecc54f0a1d5026a0480d690cb026443259d782d22202b7bc05d2ded634e38886ff31a5675626a84ff08b214d2ce9c9891192262c9e789430e460a8c1b283df0f8208e4a4a85bb85920e24cc7838b0cfe12cc14693cc861b24742dd4305861a1bbc18259d187c60a8c20799cf8e96260ace6c3ef2675672e12e83b2b3931eccce3c41f11b1212e231850c8de718342b5884b0de60f344c386ef103160b626a982cb38b4c7c9878962b31366244c559c3897a128ace0c79527a960f63e487f70e121394c1e58478fee611c2f559bf8fa22062a18c569286166f627080e50a75209641287feb377032428653178cca1c7c98b93d6909b21341e554bfacb606fa980c9432929260e4c193010f2a52fa980d3010f26260acdcc71927a966de20f81f2b36b1c64bbf59b385320952cd8c3730f920fac1cd492588f21432376d25b124a15ac30686ed27814a6620c9298b35f02a401c57f98fee5fe2cd6c41d06564f8c0aa83b2b09b0974c268970b357188c99559a983e602bc0fb59a78f920124023839eabc7154caf159a586d662e2aa8c3632aa1668e83e857f241d6686142833f1182227c429800b0475540e1119503297555461529550b24b101cc92599f8e76615accec51708c1666e20692d4b3330df41db55998e5e5662ccbc2270575563e397958eb32b1c442825993970a103c5ae545b84ba516acc8c7510a6162f6c5e9750b31f0b3c07c82c8b31b0a1cbcb5651aca22212c77c40f31dd662e20f844ab313250c3905987893614c2cc2c1713307081c9a3d347076d57f626f95fcb303230c19f58ef854a25d2643c8a3190d2d46c778b50b2ff1d2c40859418846650297dd2fb102d65f62078816b2f763ec250943d296e056c99054d3902e205437794d28a4b1c4429283328377077c0dd5979832e377acbbc61d0a6565d645088d2b2e7086c32e41a387d6068acb8c743102d65be10681bab2db107c96a596b8f4e5fb21e4c3c9311565a61fe98f0b2cf155c3c7596580aa014cc4941a38832068acb1c49b0b55516e19a92f4905720ac30d543f8436516aa01cb5d06722d12940c3fd0436111a683c40531752e066838b809a8714c4699c4bf094534a609480af0349344e10d943e9a0f344c6a192811a6634a4bbb8d069a534a046998d43105e500c2f98d28b2c3137cc975403a50234cca018d42a5034a042fc8d12b2bf182ccaec7d3267d4a066838d431a2617b46948197080a4a026a1cd4332ba34cc2fd8d12884f109c3a744318862207acaecd1332ba17d4694595d9a265f9c2ff8d06b2b71acca4a595985624d4ac5bc375075d44460ae862901d210b40fb98b7222209accaa85a532af1ecc1d7595583020254994c4bf099214ca888c42d0c524444994973109360ad4a7b58b781d21d740898111316d654e298853501d218b2ca8c4e72d99653e0ff994da6fa587aca5d1e320d615f48ea594989aa651e2a88504a68315443a89340a6a30acc9a85945a5b604f2c96c11910a9620e3d89882afeb1cccbfa55fd8aae57f2bbcc28f2ef15cce0799732aabf0fecaaf553f883a54fac49c7d131255e9e20c97a6b0c71cb4c3147218f7e1c82bebc7192fad60263129808af270dd4bc954958e4652524b2c3f903420f643d3992d12c9650e959809500ae14cab1fc1d92c7d24a61068928b2830834223493d8e46525411c893cab131cb43c4546f880251ba6b3c5f50bfe359aa01c1970c2a500a494c4231251100e39c84028abb1574285850f2a36135cb6a9588b27f1004627593d85320e6230fc7590c3d1b9e3739554b2770f7c6275939852e11423e6c4090f99505e2ae9416b26f0614bf459358e625ef2c4ad7dd0fee6252c99c579211564c62428460b25f03a4951592d8dfa4a42c95c5f91b0164a641a942eb24f027c440592581a20bba422c92d1089648e95083cab243065c0f854b1823252c2c8fc2a5078d647622c847e8de7236c49386f2ab871cbc3a995c2b2371d4429a591981d207ba932c20d084618a493259178a7e1c6c3b55915841a065c21198a6b2271d0c3b2591181ee4d22c87c71b182964366be85f91b59559e3a19566b2171354286573fae7e07f29a9c7f726a557de0b495f68de71bcc2ed59098fee137c9a985e903364c32c83c20d032e06fac82c6050aae1972c81c5570cbd5fee382850c8f9b1f34401479b82d25fea2ecc79b0bb264063f882a30e3a2532a3ec7f328f963fe2ab98fd8c3a19725f2c2a317c95206074842306921d74a4057e984225fa2425d25f131e2384425856b0c1a2064376c6ed0bb50cb6388832cb1f712842d554038bca179c3d29402b1f3184c32e58f78106050cbdf58f58dfa1c143c458f385a60b8438958f184361142366c1232f6d))) (q (ReplayFast.packedGroup 6 0x58ac07383050e121be4cfa8295106220ec37193151c0637ec2658db12bba14146c04b158f6219b433787a3162a33c4787829b26ca13343f1843b08820eb4ae498829e1f58ac3d899a70e1619b437c86730f460ff41cd955d33664c3406382f499e3039c37c87a3288e33f258acb15080a2c540738ca387fa33f258ac0e70f6219bc33987a308fe33f41ce839b162a092c651834904f2574c1d64ca381ce1c2ca4c8d4916563cecb1587b10df219bc3398f0f05ea581c75583c31e8e107413c8ca9076257ec09080a726192c563d187b10736039c182866d0ce6313cc418255075a0a5c20e8f0f067232a223fc6f92c45080e7018239189d039e182962b1946080c0739433162a3c84738847f2b9e3b9c1439539022e046c9868eab03262dca23fc70b0cda19cc33894e304ae0964787809308023cec999968f070611fc663962d19e12c561828ca30406039ca19962b0e021c2438587b10cda1be433786730ce21e8ccfe87e1274e2c54a71825704b20e8c049808b08020bd41d683b11dd64ccc063841d2cd200e4075815b094614d29d3c66d0cde680a58ac3050f46039c3f0883b1946080ca19962b0cda399422084430802571c9d38b151bde2c662f896011bb92c5633786b50d7a1afc11c8b1516323b5c76a817101fa4b8aa19c66d0cde01245268b072ba22c5a073c66d0cde039c04380850dc5039e65199f3305256f43d887a301ce1f8ccfa84cd1dd65584b0b85c902be59bc10d802d2866100406981bcac2f58ac3d785bf0b32056c986989710b95586338866d01ce5b543d187e3099a67ccade962b2ac2056ccdd930caac31be4ab085c881cf328c10195df33e658ac339867101ce00e40ab96171cca2dcab0bc66f0ce267cc339962b01ce00e40ad96d3025219b441d87010e121ebc3d88437075a0a5498c86e3099658f4ca940e79076328c10195df0e021c2c3d896171cca110421b83ad052a4c64073832eac2f33b42fd8cd284071ec43d18202994758ac38587b10cda1be433786730f46011c65199f302424b9498683fd073666cc14c80c70dc60bd426683492c2e1f8a651cca30cda369c6b5883b0bf637ba6b5c7a30fc133de020828726ed217667b85f110b933de6eb85fd1ad5328ed0083050e161ec433686f90cde19cc3d192e5075e53a4cf9841d083e0c541d187e1086e0bc4d0286b5274e33dcbc18ca2b40b3c847738f3b07022dcad00c7a30f620ff41cd823302865574b1587010cda6804d0287e10fc667d4c1482992d361334a9d5a05808e4c3438583fd29320c1441d9a05337668262fd85fd1ab1580633986712c01681e0f49652b3771c2437c99bab4035db4d005a058e321c2c3378df51b4634e43a086b50bfe5e5c6b9893312c225f43b3988b066a4ccc6205a0399e21ad467b5a01ac561ec43d187e528da56f4c14931505320a54a4299ff886e0eb2cf9c7b1075e53a420e99f2b3fb1e8c35987e4b3f70d941f08388b3f3397c2be8f04b3ef1be43d181b7252167ce14a9318b05319b433797c9811a022c371562f824200e2b00d5b726a94e9e336866f30513c663038ddc9e270fe45c04f038ec63c4a774c6b52f91381e3d8831b062e0eb26bfc66d0ce60b745f9c29704a92ca611c8c4c964708e477446b7afca2372182c70b17e60c14a4c8d471afe4e9c3368e0116462c9c3378e0716523c6475b8f031e760a3c0b880fd0d6e4b8a594cb2919f60f7c1f08c4d2c4a382a594c45116522c9438586f90f4620c470583e3189a0bd4ae0d55d018e4c329d3cd7f0f464e9cae095d388761f829d3c70b060a52646a3866d1c021ec433987a3069e0d2412a8c4d073633ec1ef93a6ab8319bc3d886732b820eb26bfc70b060a52646a38bf30f6267cc6bf83ad088e0a54ae4c349263135fe5f98305286620ec6fc870b2932351ccf996251c1610ec2fe93331afd50ce337866d0f461144208c7e3099a4d92182c4110cde19b41828bf30e021c2c3d883af075a67d414a87dd088220ec37193191bf2132c197960103d22f6a182d391060a024c25f84c917b62ca459287010e121ec420f95d3075a055c98c930d01c614d29c8c7a30fc9329e094962e860b2ca459287010e161ec41828ca7263210741d7817b28660252653c7b10f460eb421b87e0860b0f741828411883e2f6a182c27b17e619b47008b23164e19bc70387b1075a097413582910526329c22787491062382c38f87b927ae25fc4a188bb128a4e4435b8411060a576cae444118cda380475686772bb63af2182c17125c60ef407880fd119a0c1418488a5054a10429c8cf211d963c3c33d869f02e203f49c84bf38f621e8c5f9843508860eb43f099f58cda19bc3d182950fc64b1626686e297e719b438587b10df219bc3d194991a8e4b14cf999f5291a0e6c12586e3099a1f8c2228bf2b3eb577c67d962703663992cf9c6b30cda38043398c4d33661c8ca428cfb0f8239941b283df026a232a962c70b2932351c3368e010f621e8c3f08831087a111470583ad258a3134965988307c63b6c11c8cfaa58b1c2c33686f90ce60bc417a92c504ae06cca4655fbabf63be2c60c2a1318167c637f87070f1167be3e4987925ad624e07b96b582d607f29b5c4c926d54c3e9ab930f31254cf60ca81ee9a0f1cd4363951294bb190431f924a885710ac99e4a578dbe1b8404a482f94ae) (q (ReplayFast.packedGroup 6 0x16478d816d007e0e14b2c81391d46002400a8ca7109e011444e8e29058208ea703cf1b026a574c76e96591d46076c7039748a633040407f8f052bda3af251cc39d1e9a228451c810101ea57247828e491dde331e1498317263128e61ce8f4d11863c6c0b6803f0f464b7c02a8f4b147212fc26087e4947300fc1ce8f4d11863c6c0b692df009e392402a8f4b1da614ac7a78f510c6e014c77780091e3605b43368cc707463b741c298b31472081c10d8ebc998f0df4a9c48c3894a12d425495dd1e9d0e761ce8ea302363c6c461837d198d230e1ce8ea302363c6c4618cc7b18254e24f3c09b01f202f2461c39d1d463c6cc60816d026a00fc3d787b10f5219b433987a3070a0e0c76e8f270092574caef926704b20e8c1748f051ea60af47778e2901f2014cb05885f10a645046638f4b0a364fea1cecf1b11863af41ce838303563c9a1cec1350e121ec437c86730ce21e8cc9d8e29073a3b741cf973f1e4e589c16289e713ca56dc2868bef17d617cc5f4439d91863af4c9d81350e1619b437c86732ba60e7412c81ab05e90e763d881350f460e74b9fc8c32e7d64ee46181a91d79230e78d816d026a230c07e80f701e23c147148e492ba601140d880570a3e329c7328f511d0a581ca5848c39e3605b446181fcb18319b4337827b051e0a2c7a98f050f06132c37148c39e36225444b88c331663b74c9d837d318164ee78d81352ba63c14145816d007e19b433995df04b20e8c7a982bd1dde450419f8f4b05fe146c72458c19e3604d4c598edd2ba63c14145889511a205b41db58b3912a2344b72c16d050e5b92c41c66d0ce666cc1fd95deaf67147c7245769813202f2b9fc1ab1d7958be18d9670ab7b046cade562d870e04e2ae0c7090df20b8cae055c99e9a19b4339810101ea03ec07f8f051c9238a475e81b7297257247938edd057a5852b11c6450b91585e07f81feac0f160c33786710b0e16347a78d331e9557ee0298283109d57b62228f54998f129466384ad2bbb3b4c7a555d38f621e8c6bf839d29c5574646683b6a7fb04649fe55c98e121be4ae0c505208d56f60b58138a7eb01649fa556183264c32aa6d73f067d50ce07880fd1c854fae41d87e0a74f39f40908e5e882319b433787a308221f829cec0470ce619c40578123007149ee21193ea81b303c406c8f49a7063cfe44881fc90bb21746a4993b19f93c3e73d8e910d323a1a76ac7b1334e1e8cae0479da5f21e7267dccfb1d7d3abe1608f4899f73abc34c8eca998f12cc25c8f4e99473d2c33b8ede98b738a4717857d1c2531261828eca965367e4785419d9c022ca467d40e78e161ec40ce40c581ce03143d19768988b22cc1674bfba92a62ccab24be78cda19cc5f94b239c5213cc7a64b199d620afc75b485da73a0f941f18cba8f1321746fd47819c323ac41608eac84070a5413c40c581ce031410187b117f610e41d64203818a58ac073821310721c0437c878d0f12044caa640c5818a49ec1018be70f0231240738c452c5619b41f78c5b081a10dc58c8b231a812c6633686f92aca237c4a1949516324f0c6f74c5b86b6039a624c78101ce080c6228be724f619b47019495126e4a841f78d492aca10341ad478184061e046514c458f6210cc5fd83ac8f031e041014c17850e0a2c76a4bfb8cde19cc622478198920ff40738bfb0f02316a5fdc7b1075a0ff407382fb26322fec1ae8cc70aa2305a624c3fd01ce1c0437c8433086e1e345fd8551198d2fee2ff8cd297cf080c5f3840107fa2fea5f3c20307de64fc07387b10cde19cc5f3840d075a20e42278c4586ba0d4c13c4be7840610045f34c178e021be441c878c97cf1ef43f5927b01ce1c24331866d0df219bc6228c4918161c7c76d8be70e92524415288df1286253433d846309d2651c60b4edb883a1e061a9835b9072113a101c0c501ce1ec43d1839b06b60c541ac8203274e2fea101c7b101ce0d6c1a9835d26320eb421d840d06b21c2ca4c80c504061e8c06287b1073633f465d83e31e7d0d6e073883908a1080e336835b1a92080c787435b8cda49cc1f289771db64a8411c95651a81031633686730f460d6c3f295df3366031420387a330a9031607387a306b61f8c3f287810cda19cccd986df2bbe0124b1587b1080e0e740a080c486b750cc07387a333be0124b1587010cda1be433987a30dbe1b84cd987dd06b61e3404a93bd062950ce024962b01ce1e8ca2394330226060452b99dea88f1e8c3f2877f0fc550ce073866d0ce61e8ccef88392bbe1e0ccd983fb08a149ee07387a30d66677a790c26b05393b4e33786710b36128a678ced30cee3bba58cc66d160e2c62062d30d0df219c4aad80c524f52c569399555181506760ce83d8862b1ec43378673075e0c54a744305abda3ab2073c66d0cde1e8c18280e7162a1acc3f0883119535ecc7014b158cda19cc58a837d19523c84678962504b23b9c1c084051e7533c66548f21162a0df407387b10cda33c41d683a31dce080c1c084011e7533c60738ca9082a352467884371ef533c60738b2b19523c8458a837d2c561ec433686730ce23cec1c1838107be39c47738c4f0746589c1d880c72c5d32a658a837d01ce0c143d899f32bbe33c41d6841d19524e9e9728e649e1f0f7c76d4ca98cda0f742008405189e380cc608ca899e360a4ade866f0cda) (ReplayFast.packedGroup 6 0x5726729851f1eed571628d8e3aa94f529cb625561823658d29fdc4a925bd4fd625692dea73b605409e5375820e58ba98cc11b10a9361e336866f288e1b8a3efc66d0cde1e8c6c48d871b0a1ad43ef88371b153dee02c93fa9eb712d42a293750b693d5607e80f71c3d3d4602a80531de13d3ec0e96309e9b03fcb144f03823a57da1a0c3410cda19c4b6a8f029e970df49724f279d5a045c72c87af0f6239dc09981b12a623adc438962c9e071e8cbb687e49dab0e54aef4ebd839e5e7240ec7010872111440e4ea382c652c24d2c72307c62692745c1912ac13a1e0b1992c9d0b173c2c688809ccf1c043848534964719b43378b229c5312acba54b238f064d9251ccf7b1e063db2486c40f0189219eae288670b0a161c74348679eb61634745468582f25aca291c0590252572223fc0992d620e7643380bc86830e742918685073a148c23f834110c71c2438085368683148c1ce83411ea21a163238f5486831a147a6931910c63a14b0380570682399c9ce8ea30a4618bcb5f8ed51d79218e3428f4d00ae0d04733839d0a4618bc0238121261a025c0538e29164603ec05f8863121a5a447a584bf1da51a161ce852308ff193c7aa439d8a4618bc7a78ed51d7a05cc23f839d1d461a14742811d1472052c724c87d31c11a161a08e670d0a011c02c8121261a029c7248ed51d7a03c41ce8ea30a4618bc7a781732df91a161ce8ed51d7a0d0473380471c5203dc7938e8502424fd41a08e671daa0e743d78ebd1c5203dc7938e8525ca1c2437c850d0bd21a143858f1b0242011c02b93e126193c9e1ce8ea308fe3b5475e8f4f0a4618bc51c96be873b3d3c76a8ebd02e6148c31783411cce2f9c0d781ad1c923c9c71480f1073a0264af9447f9e9e3b5475e85230c5e0d047338f4d096a03fc23f8ea317ce06b47248e2916463b76b77970a88ff3b5429186590df21c2428287af0682399c0c285e91dba06e423f861d1e35535e2c496be9e373c6c7a98ba30bee2e627a9c5f30bfe2ef278dcb93171a17d45c44edd8a463b5475e8f4f02e618bc7148b232be13b5610d85229473160c2c48a388a470d047338f53024205dc2918ed51dba011cb008f1a9ea7148c76a8edd0e121be43d18e852e7e535c9488d4d2bce1412777c0f72d7d3b763d7805900ba169a76ac5230b063b5433795d70b323d2caf48e851dba015c02d8e491dde57ec75e816501e25dec7a984ad0d320a0c4cc89d1108e589443e97591d455dee3ee8f54abf70d0473387090f5e53b60d385e90e121be43d197b29e37011c37c930d028a66ec3428d4c9dbb1be42918ed50b323a143d194d725223c9cb9f83411cce05fc02387090cda19cc3388d4d0a0a66ec28684c90072043c06881170282025412c827b1dba3c6c1c0977aa9af148c2c183411cce06d40d781b91d7a3a8c714816501ee047404d81492c8a220443f85ef29d92096a6b8df31b5217b46f045238a460d04733817f1049148e1a08e672bf65e7474280471e9e148cb00935500ba069c7a58ebd0b1218fc5d448258682399c023882533d25802412ced52bf618b438486f90f4617242648505104a3532291c3411cce1c2437c87a30a465ecc75e45238682399cafd979d1d0a3d3c76a86f90cde18fc5cd8bb5175217cc2c48b8f0a463d2ab9fc3411cce011cb0055fb9daa0d0473380470e121ebc38586f90f4657ec02c81770242596c0f4930d017203240dc85e92e7d57ee74296252bf63a8ab12ced50682399c02387b10246064c0f29389261957eeafd83411cce1c2437c87a32c4a5ece0d981b50a1a5cfe9488d4cac4b3b5475e96252d9d51ce02b9472ad9f059408e96ceac4f21f479f562581fe03c4bd98f4cabf7065c9aa55ed89921722aeec7852a454fee090930c9e0b0484d034ed59ea23c1475185cf0e121ebc2f183411cce19b437c86730f463b54b128685252209640da8edd1d7a18d49fd4ed58e121be476a850d0f5e53a62f18d4ca7f7373c66f823918613b567a88f051d46173c38487af0bc60d04733870b0f621be43d181b303723af479383d9252218d45648d271baa0f841f18cdf1daa30c2782c3411cce3c140d68e289e0b0d047338be71c923d440d38ebd0c6a5ac49c198e09c0f18d4aa34be780ae4e7251ccf4b118719bc33899c2873b0af416282c31dba2f9c782434186823c6c09a828b050e3c14ae98edc86830e747a68f1b02da0d047428119147238a470381391186040418a8f049c0f3c6c336867306fa0e141c18edd1e4e0ba412c4a3986823a1408c839d1e9a3c6c0b6866d01f6230c09c837d070a3b741d194e8918704640288f4d1e3605b401f866f0ce221c443b887d25be12942548f4b0946160c0a54341873a3d3478d816d007e01644618a3910ee4c647038e49009e213c9bd83411dba0e14b2c81391d46045c9fd95c98ce619c402299ae86830e747a69319007e230c78d816d1c0e3924027884f26f628e443b80590ce619c4024834106fa04e408b811b00723a8c05493fb9c522c8cb854341826a574c782804f1e3605b401f866d0ce60e8caef82591dde3d4c15e83409c0f0e747a69319147221dc46180591e3605b401f866d0ce6381c78293fb1dba01246538ea3023604e41be83830746577c12c8f271dde3d4c15e82e92bf638a49bd89e6a7f728e443b8e071e0a0e747a693191186))))) (q (q (q (ReplayFast.packedGroup 6 0x6e0088e19003638ac1a3879f1c5a03d4708820f0cc51e7e328858a8cc7006c71583470cc618bc0088e1900de1e7c3298e348f3f0d0423187090df2146c2848e311c2a1ebc33786711c5e16942c396d31c6619e470b8be718b61f7a33cc587068219b408e95f7175611ac5c546638022386432686628b17579c4614347802238641a084630e121ebca76801b1c560d1c718858b1186198a2c5c34108c6006c71583471c62575c62d8e130b163852331c52b1c5a03d4708458b8b060464035950c88eb49e46a643479c26006c7158e1500d601bc1a083470b0615fc75d8e12868f384c08c834108c61ec43d4866f0f46117c25f8c5b1c5e161c2db401b9c2a006c7098119068e16341a0845501490d1e00d8e15068e38b40808e1f1c2604640088e1900da10fcae98e211cca54e21a3ce31068e147c70843478036384c1a084551c2a01bc07a80f31c5a387c5918e33068e19dcae98e1a868f0d042bf847111ee21ec896401b9c2a004470c817d0036160c2c685891c6238bc32483471c2203d4af68e2c868f160c0088e190e121ebc5f3847503ae38b408085e91c3e2074316401b8036384407983151c3d006e1a084551c2a2f9c70b811d01490046037834101ee03c478680112c0638445918cc71c66387428d8e2b08aa1a6400d8e15068e385c08e8475091a14e4af544758a3638ac2c6851f1c610d1e1a0851b1c5611545f3851f1c2638c42c68265adc6256200dc0f700223c34b018b231c6603c47088cc71c3a146c715869904ca015c653801a84cb0d04336866f00920d1c57e401b802203dc78680f11c22331c70e9603164638cc28d8e2b0d32015c1a087af0e161ec4336866f1c2e006c023817704ca38941ec8b810786389c0f3969d0a3e168c9b5829717960d1e33b8e1a84cb006c0238f7b002203dc78680f11c22331c70e9603164638cc28d8e2b0d320d046bf8e1b0cee10cc380870b0f6219b43378e2707b62e045e581e901c6208c4868c98803703dc0088e171e1a03c47088cc71c3a580c5918e330a3638ac34c8057068219b433798511afe386c33b801b15fa4c340ab8bca8037004407b8f0d01e238446638e1d1c36088c1a09603164638cc709811b0a3638ac22a80610086025c00d8261920659ca008cf0d01fe01ac076834108c619b43398045297200447a695c11dc2015c0538cc71e5e4c347798117068e11d41308f7b04ca39ac43c838711aa0b4478e44758ce619b4a5c8ee10682118c38486f92b7e39acb0a82bd0a0a034a130c0ff00223a2478683410ce619b4a5c8ee104c219dc7b5829b1e9a015c02280a7261a03b43d787b1026611d443e8891040204fc04a84cd2bc111d60088f4d00ae0114053930d022e0f160358148868f03fc00883410ce63c3433694b91dc23d3402b8045014e4c3408b84632b8201ac44d88a110ee0994a988e8884cb3cbc0228f7b2c5a39aa130c01101fe3c347a68cc71de60d0423195c11e5e19cc33694b91dc201ac0368f1d0702053eb0d96388147088c036964e8023004405187010e1214ec0a7967b1e1a2c8c9c8414f862a3c32052c06b00de50ca051c3411e1a2c8c07880111ca619cc33694b91c8219dc46184bd0a2e39441a0866d24f20c542918ed31c7a393c2e785791b21004628d86f91e1a00440d887a325220d0402b95bf0f5e1c2428f85e30a460114053930d022e331c59186730cda52e4078806b0cde16ac05180a51cae39bc72d8e5d1cd219dc34c858d1b850296035806f068219b42bf813b10e221dc47c88f3014a36446d285f708e902961a08463194659cc67840a39d223b9cae48e711e763d7c2c68387296100467788057008a029c98681171e1a331c59186730cda52e4030806b00de01b4076834100861c04331851f0a3634ec0a78f5f1d223be47558ee71c1e11547bd8ee5044639c44118f47018a20344078261027221c443b88f9111220fc4508489014a028c00896390b1618344a68679031a0f143cf42618ce619b4a5c95ce829f19cc786866d2972029c778851f0a3603b40a78cc706821c0438587b10cde3a6474b8e751d4a59cc1118ee50d32240441183db1d422e0445480c5081e09820a7c6731e1a19b4a5c8b23014e015c022930d022e3bc428f851b1a761ec43d187af308e331c03680ed0682118c3808dd91dca208c75480c501d60bec0a78cf1194659cc34c8901115209920a7c51b0a3e015c02280a7261a1ebc3368bb70c1a18245d58bc10b46053c2a7936b068e411a772c1e7063603aa6ecc3410cda19bc73c8f0f0cee173c6ec4ea9814e015c022930d0a3e07ec0ab81f29a771ec43d187af308e3c3466380610682010c385866d0cde3bdc7728ea91d1a3d747bb822308aa19dc34c96731796376447d81e710820f6c0c38d3a9647132c5914ef19e1a029c02b8045261a045c663806b00de0d0428f851b274e3bdc77884550b1a50ceb70814aa74f045c03581491e1a01bc441887d11fe22449d38f5d0c6a08029d3c1470682115424496730b1a219c7bb84c916453d5631a85cf0b1a53040a54f0d81fa3d54a1980ff1e124e9c02b8045014e4c3408b95f30a3e3c32af9c6350402224443e95eb0b0616344618f06a74f015c02280a7261a4e9c73e85231d3657ccafd80ad2c4b21ccb03c893040157ee02b8045014e4c349d3857f068157ce28f86351e19) (ReplayFast.packedGroup 6 0x1e7e02990b104ee10bc07080550e76282c98789fe8cf3014c858804f1fc20c5c85a86790d4f03840278fe100a642c415e82bf058642ac7c992cb0e66411a33cc04f1fc2014c8588317216a0bec030806300ca5532331c6770a5b431425d991c85cb146c86640e1809e3f8417280e1009e3f844628e8f1d1a59840278fe105ca041c02990b10a5a0424866808b118a1c1c11582790d4a43543c582d5144210542108a65164e12844b387d3157914b6296804f1fc223147478e8d2cc114b60278fe105ca041c85a90c1021243340818f930116014c85888c51d1a1c1c388822b104609e435290d50f160b545108b27081e4b5453292bb1406567c16090aa85cb198c4628e8f009e3f8474682e52cc219e424e852d01661a9c20f90c08d4f013c7f080b1081a01341d783d329ee264420789968cc723140278fe11d1e014c85882e50cf23a3429680b32cc208ac35395b5093a198c058804d133e0254a7b99c685ab0b543b190b48d4f014c858826f0cf3231402990b105ca3a3c0278fe11d1a5984115852d0166146c866805504f20a4c14a95b5216a1e2c86a876316164c3c59346638126125c13c42e5809e3f8402990b1118a3a3c74683212cc10b563af804f1fc2014c85888c51d1e3a340838293062e0d84172966125921d7c02990b10526013c7f08107062e0d847468e8f118a0b94b3082d5217a02c433190ab009a1a9c059996d2cae107c85c83af07022654a7b42e58ebe014c858804f1fc20c5c149810706c242e41738f93009e3f8415e800700c20194a7d82e48cc70b4c170966085cb23140058e8f1d1a0af4172966105aa0b4c33142e5857a0b941708663a17a42ac1c0823a8b6f00f402795f48b171d8c25b92d087b30a4c21c83b280d7250cabf401b80220d043d787b10cda19cc3d1801b00d639dc0d981a9036e395c0998e830afe16dc71d80f307b239f474894b91cf24ac433b960487b301ac07a80f31d122c8c73e406b862a006c03581ad002206cc3d8870b03720f643d787090bd21be43d19291068219b475880f3020238fc76085b70282162c2bc8ec5060a1be43d192910e160bc47568b192a96193c767458b9d6e1c2c37c858b05e23ab458c8beb18460f845ff458b8f6219b4182c3a3076101ae00d801100d601bc1a08305035206c472c81190afe04ec43888f90b163ac407981011c7e3b0428d851f1d7e5a84763458b80223adc72c801b0682118c3d8866d0ce61e8ca5c858b1d5a0e843318e3e860b006c00887af0f6204cc2db83051c7e03cc18a8eb0868f15fcb0e43058f5e1ec40998305003601ac0c099f7068e03cc4068651099217242c1831506823a6c72f811d0afe54321a3c7b10e1606dc1ec87af0e1217a41a081810b6e19b43398e390afe0d1ca5c8e432c12194426485c90b0658da1a3c3410b6e15fc0db8e4733ee01143d886730ce21e8c9588e41070e28c46568cc919a200e41f185f7018e032460643058f62006c182858b0cf21e7c0db87a30ce619b4a5c92b133ee0d044068b23068e3dd47368ee31e6619dc1c395e4901b1ebc38485e90682118c37c85050f5335341078f1a868f19cc00d866d29720d04af388c316460d1c72d95ff1ce215e4b8943478682118c336857d068e3d7c7958edf194658121a3c119068d1e7e008806b06823b1472c8e3f0afa046407a813b1d8221c4af388c310fa030475f46798ce619b4a5c834108c61e8c00887b1035206c47628e591d5a38fc75b83a10afa198e1c380f5199a3b045918c488b1719cc00d866d2972004403587af0f6216dc09981a91e4d0c1600883051d623b1472c80f30202046471f8ec10a363afc1a3c589068d0c1600d87090f5e1ec40d499f70bd204cc2db83050cc6393c2c4858a8cc7160c07a80f31e123c2c46185891e0d0c1603786630b1603d40798f092bce0c122c5ce431c96162cb0446638f5e01bc24385a7060a03cc71c8119068e393a2dbc0450ce619c4a39434780de0d042be85b6860b0d042318f0b1cbe2ca408c92b51b1a17c46c1401b803603e418283472bce230c18a8f071cfa3c2c2c4834108c61c2437c850d0cc50d1e00d80f901f600447608f09088a3db2182c01b01f60c147b680fb00223b0407c84451e110c1618a801b01f203bc721851b060a060426483470f5e147c2d585c8860b006c07c80ef002238fc758851f0a3600445918cc719f63b2c75f80571cee0d0423187af0cda19bc76385ab0b1a370c55d8305052e574c0bf936a868f006c07c80ef01f600441a084630e121be433783470f3e19e432888c30c8a39dc71f8eb11d7e3b1c5918cc70b1a13d467d850d1ab919e607d80110cf11e7e33c87af0ca2191471f851b0b5519e676086531ed90d1e3d783470c2e16921a3c01b01f203bc0088341068e19e4406880f0f521e7c73b480f868219bc7628e4f1e1619345918cc710ce3bd427a8d5c901b0d0423187df8e121be428647a98c5e03e4077801100d601bc1a0866d0cde1ea471f8eb11d7e2c8c66384550b1233ec2468d5d1b8623e423589190b691ea61a0879f8c9a219c3314679868e006c07d834108c61c2437c85091d123d647b185891ec60d04331c4f50af2352a1a3c62f003603bc07d801100de0d0423187090df219bc33888c32da614247608e891c9a3d8c7b5852b1ece161c10786791d4e2f9c735857d0fbd)) (q (ReplayFast.packedGroup 6 0x28ce20286630f8a28cc9a78a010a5a06ec024804b0f8a20c4400934f0e6e291c54383df047211ac8c44a3393da1a043e2934f15fd28863e487e0941727ac3af80810096021c4f985630a7e48f2501c8df279e4fba4ffc04900961ccc34a49f78e861d9a4dfca67265a27623b4c04900961da239cd3ad14920f74a058a6707be1ce450241bb83764eb404280830102021c03186a7145a2aac4df89ef24e625fc4bb894324b64d5c55297291146656c55049bf83762aac4fb93ad145a1ef404280830102021c03186a705524ecc55387430e324f54ac5897f12ee1f4449d925b154a26fc40b49f7a75a28b41ee83e1281629524f6c04b16061fa458e49d380a23a1a4e7c7430e32562a4dfc40d26b526e604280830102021c03149ab8a5a28aa172ca6305ca28020ddc679145a198c4f7985914aa0f7c3408aa1047202140418081010e018c0238045009210148c790571366587410681bb215124a641984051251267e02380490096465c82d4997a4e64f541f18a28932b0144a02496586e65fb2486c665270d23ce1619174917f0fb439c48ada1ea0e1c88f46a7884a49f4353486785662592353caaf275a293459586a710ce2c1c2fa8ae1115a22fc462c21b306522fe11c83e5030a068453583650546648c9ed48ad955e17ec57b48678d4e0af4010804b2b361ccc2ff8a908ed31f1ca2746a7941210be200873887ef05c4839439d94be1a0453342e587ee0b9216ac21b0389038604c80ef073a53d2031c605085e018c04a82d5155e0b540708063012a1a9c3b48a970c1a2a52411c66512a222b49f7476981d210b401186053012658429e84a3114609dc359973106520a7c15482b3066a1e0c89b8a9514aa28b44f78aa70c160d941ef87430e3a2a6c3b497e92fe6257a3cfc83528010b5616a86a781c20574216860501d2633216ac063012a038416a86a70f3e10b40118605085e208c5488a810c1a29e4cb080e90946228c13b86b32e620ca49d6829f05520acc19a8a2b13d62034528482381c210b403180950046181426a99e304ee634cb98481d9412182c4f9479f885a29d455c879f114609dc359973101d24eb414f82a905660ca451989f114b20cd4406d49507be4ee23cfc0230c0a1354cf146a780c6025435380e08a4b1ccc29242d581c2018c04a82d50d4f1814b94802333c61bf4292c7c72f790b56070842d00c602540118605085e0b5425185250f3e1d740749747065e0cd4353860b0c1a2b1c5658ad127921d1c7748ad48f3f1814031809501c20b5401184a332c1149601184a30c0a17cccb08ae085ab139c2168605085e228c3ab925304ee14940749731266e0ca437f87832a463bac41d87b30bc650bc35382d50be62b82353c5f315690b5630685ff15b5038603180950c0a10bcb4a86a713be1fb43ae84df136649e40af89b90c161f4c2b389c50eee26bc40689cb08d61e7c16a80e08f3f272c4dc80230096181425189cf0a62155c4e986e30f3d0b5633282d5114609dc3598721126e215c1b18365076a10a44d5480fae52273a406c6810bfe27623e5c7c906d65fe23cfc6b5247616348634777808a012ccec473986925f72353c605085e018c04a89bf008a012c4ef8609138a26cc2f999d9135d1a063e599348cf31024296466388160b92296c7c906d661e2172c2a90e72583a16ac7c301c34eb44d440638c0a10bc02b805d00c64a8c033842d13bd019e02d80570e221c14199406380ba016c02b80590c0a1d7495184df2e8e0ccc216806313861824ba989c880c726ec30689c280bf014c02788c521623f84070805f00c63e4c03382e50e5a1ccc9658065215643541ca90b50582280c4fb82d50cee433427e90c4872b041cc4242e581c2231417287290a5a0e5486680532162019c07082e50e524b2c85580631f2613c44f68a83058219dc85a877921a90e5602990b100ce03841728729259642ac0318f93118a12f43be8777323a42d486a90c5058219dc4fb42e5809e3f8446282e500c63e4c462839521aa0b5454486790cc50e561ca806700c63e4c02f80e1009e3f8402990b1052a1a0434190c5215613c44f682c1216a1a6e08383608cc7018c7c988c5151213c434d90c4872b019c0318f9300a642c446292cb00ca42ac86a82d516022a2433b8679323a4312033c0631f26038402990b1118a1cec397873500ca435403384bd0cf2433416a8a8880cf038439a873b009e3f84462991d218a0b94462805321620384397873500ca435439d80631f260b542788a8880c703840278fe100a642c4462851b219a018c39d82eb0e5e1cd4855806521aa0b543318b0080cb0a5426086a50dc5018e462804f1fc2017c28d90cd0206584482384e700c60834850406380c6019cb7c405f80be1e7c7c9405f8d4e0af402f804f1fc2014c8588317216a002403282c12156567c1be8395217254e481c479f8d4e0af402f804f1fc20384030806700ca411ca6d81b70372140c86690a120724314320857f2cf11a9e02f80e1009e3f843538f930206029c176879f01a51a9e0278fe100a642c418b90b505f6001c03288be8cf312f425d90cd09e2431202fc0532162013c7f08317216a0bec0038065217a1a9c02f88bf1f25017e33c90a100a642c40278fe1062e42d435382fb01c2017c030806300ce1e7c82382eb036642ac81c83873341) (q (ReplayFast.packedGroup 6 0x22ec9e289fc80430084031801d14460ffc296802180c628540318a0d00c60074511802113c6008e3e292928043018c00e8a230d02286c024804b047220c48cc846b27e2284200ec0630102021400e875f0e861c6411a846500460ab41b08389142a278c0dd8a0d24e60f944bf897d128624ec46481370042286a09bc0631322011c01d80490472525435e86bf08560cf409b905720c60e342219259207d04de03189910076012409b92e307de45ea215c047008a00ec024876b1f5641548b780fb1ec10e26011823508ca00743a18389067210aa276c04900966042215c719008a012c28798d30a7a1dac4af884933720f74a4c4389803a08d401184650712261c42499b907ba634ca4c4389803a08d401182ad10120e244f8995d0eee20721c4c23500460ab421589a0804708d4232801d0e320e2427693ad0d86008c4f446c3846a100439d80450092012cc2b46a787c20b92276c06309da4eb450644ed80c60074507972112fe24ec11a838913c61cec38c8743008a012402584e9066a1dac29e850908025f82274c4012fb90e2611a8465003a1c643a1806300760af42748991142a283c1f182a3311625fc4be8943279e24ec46493ad141a0d94276833b067a008450d8239292a1af41c48f610715008611a802100961cccacd44ed80c60124025876727de1accc088a1a89d308d4232801d0e321d0c024804b11620ce49d68a29132e5e0c4bf8a5f12761cccbd0869088cb1edc3dd87b913fe2a821f6c047008a0654cb742ad808a012415683ed2b2d0b9620786a6846b007438c8063046a0b945088a51081e1a9cbbf83dd13550b9611a85ff003a1c640318a1514aa103c353977f07ba14b45164235a65a26cc2ff89ae80ef1f4c172401d803a1b0a00fc3e50e4a199411c801f24d613a427a8c450de9007e1f28725126e24fc4a888b309da0b3a00ec04b0fd208d40318a15101e08d44f7880f003a08d400f8aa1046a01dc1f28a2c80ef0a843a58465046a1fb49eb931712fe250c03b84eb24d628b203bd3d712fe4f3c23282a10e961fb498b84d30e4a0b3c11c988f1469008e64e87fc803f08d400f401d846a203c23284e7003a06ec00fc063142a27bc55089a514a9007603b801f003a008c3e7480f808a012420089568f3f1f4c305958a88cb08d423286c28e731d34cf046c3846a2a9a353c2a5339d14961f1898288cb0114025986314dd0b963058810846b1fec031804900961eec11a87e910720bcc39693ad0bfe2a041728a11145622c41f28239285229421fad08b070a47da1b4c3ef293108d61fa8977254225f4464897f279e250c0318a1f0e96266c3dd87ed0076008404293ad148e19e4531944514021c9c15083e50a4a199411c949524d64fbc4a682cf331e0a342348465013a253c13c86970d86251c4988075026e0e2c11a8369107d14962ff85248cf3103ca4843f5a75a291c2ff9273150e28042fa83f515a910be023804505a90fd6025978e873b20e417942e58e5a1cbc4f542b387ea5f720ddc7c92769018e9d6879f0cf2018c21789f32f8e2682031c0630d4e1f443e9867903762adc9988aea83771ddc3cf406385661e7c172839d03761ce440780850106020404382b30d4e1d0c0dd87bb0e4e0f94031958a901f1e7c33c8a372f8e26a23cfc79f056617d40dd479f873a29e415985ff03751ce62fa8ad485cb0acc3fd883905c919e615985fb03750e7615981bb008e01142ff839d0cf2086c0de8197135d0e760dd839d0afe0acc2fd842f275a020c022804b010e1364287850d0e6649e42a785c9146e27cc5728239133d19e615981bb0bfe17ec53e452595fe1494543439da6b210bc1ce991513420acc9d681bb0f761c9c4cb897724b61a9c9d680830102021404389a900c608e49ab880f13950e761ce86250cf2231415981bb0bf6271233cc39d0096011c024905b0376020c04385df0af2417c93b8663a4f217221cec047009226e483042e58e5a0bca159c39d05660fbc99d89d885670e741728681082e0accbd489ca85cb0e741f888310f8a200439b933b135e0e7443387c50f3e06ec418943b08d60b940dd8663047228dc2f68a348cc706ec235936e85cb20c43e283f110021cdc9a788bf0782282c172439d8e720e7453386791452198c4f48239106206ec024804b27e24bfc528473994664eb4524899d0d4e00ec024804b085e281439c883b10722bc458e871d14b229d44c599d312762c0c34989ff0d66559c5464a7590722c7441d8af1083a02140418081010e018c353935732be2c3c560827713b229960ae83b294b310bc50293ad1492107404280830102021c031899d0d4e00ec3e3996b16062c3cce993568e7310bc50282a3275a29241b281bb0f861ce420e86a70fda29643d387c732d62c0c58789d931720834560844f0ace5f9419a88af27dd29662178a0505464eb4524836503761f0c20e86a70fc21f8c3598a65163a296438e85bf04362b0422787d30ace0cd44068b030d8e27fc5878a8d2ae6134c4ec984115b529961a993bf089d296604380830fc6172457887e10d66021404080630d4e2c7438e8a590d8e27fc5878a8d26ae14fc4c5893b322529663f187e1275a292404280830102021c031804916061b8c11c92530b2e4672519ca330ebe20c43e2868101060214043879f29121f842e493310dc5) (ReplayFast.packedGroup 6 0x2ab23bdca990bf62b7a3bbc831285d1da637b86fd0a691d662bf811902c654ca3a4c7a50b4d1c1e31e915a8deb4fc459646c383d6057a1cfc7c9073d1afe9c085b88d0305cc31f81fe8a5b007496e933889db0b0c4f344eb8b1a5afa18ec1072822135418e44e9895a0ab2233c0f11e9d119643588ff01ae004c244442f8cee15f4666442b88aa129c238440b807a214c423885f11f25c2c24484e708a611f2204c0f701fe3f3a1f8c3b3290e0eba139c01d0eba1284358992f337a09cc99093f702b216aa1f6c4c92bb90e3607b96c487131c74150833905910ace6d382390f821c8c1be82bd15620f041b282a307be0acca4a880d119624f449b893f126605b414592a1116625f41e5998f059e046c881885510ee129443096c509ce119c2428389080a2c546d84389a31255bc90942b38566369c39182bd1b620f045588b1505ab0f7c151836504721f04391897f12fa25dc4a193cf11924a8493582c9331e67ec1c583cb09660a2c0b6931885671acc418936c855b0104a5541c7835604a40e386852b2602bca059279034904de0b4814a81b70bbc17a822704ad021e00e809505361f82042c01d25561f82041c1b5035e07ba040c0f501b5018e01884db31d25734286404b808613c4257941e803b4eb400e40498dee1c1c17b40479ff60bfc88440458e22142200ec137009249f400e82f316562c941568a6b2e4200741798aaf003a018c1798a27055a29ac152897f11760124592804514120ce43a28137071a2bdc04380850106020493e8b2b12ee4a84a4889df0c3a0f841b283cb030a103410881f501aa0c2412e97f7158a4f3c9f78b0712fa60ec58b87552f810116022833509d1011600e82f3055a29ac09b8049164a012c57b8047008a100416a404ba4fa0074595871900c6289c3a28045009655544bf893b0ed614f429f8a9109aa102a156c01d00920bcc592927d165604dc159838915ee0e3450482ad0bfa2a421c6d27d003a2cac38c8063144e1d14939978312fe2c1c49d876b0ece14fc35984ed15210ace00e8063144e0cd419c82b314110e261f7842e85e7108411ac7592b0504de00e8a4d2b6a26a2024d27d003a20e4179872d31022cac54885ff155d007e3f582a10e92007a01dd1c91f760b148bc40218f8251e200ec01d00464eb400e803b00421d2c09b823507da0e3450087170f8a20c4024838907e227a420782a50376256c40994e70fa61f4492f895d09a227c44fe87e1131e1acccb899130c0a14f4a1e43898f8a012c400840924290126024801d1062008401d93ad046a13ac1f64049803a0e3441887c5004200ec9d681370092012c8cc83891002102639b89eb08d627ba1c6c02100764eb411a83ed003a04dc11c883107190fb6523833913c908d601d801d275a0204031808506c2011402483ed13ca20c48bc8fbb058a08d21f6c0810076018c0428361003a011c0248831073b45e4835838523890e26202801c826f0204031808506c21a040248aff13ea28f419c883122f204dc11ac405239104de0238045058a0e1c7c5401da75a007452483ed071200ec0318081008e01140248085026e0d8420483dd046a5f841ce906288130084040803b00c6021409b83610812007458e876916061c5c1f6874b288a299c15281bb12b61f4446f8b0f0eaa5192204c01d08c908d6040803b00c6021409b836107da011402483dd07065f841ce8234826f0fb41c48021008e01248bc9055026e45c41fac38322dd04de024801d086e45cc207813687db007401d8b1d07da00821c4c01d00762c74010838907db0cd42044389803a4edc00e802107da28141c482a508550e2600e803b163a0fb4502876916061c5c1c48047009614b44ae89f70cee0fd2296c38900421d2c00e944514ce103c40984eb870208d21f6c389003a00ec58e80210e961fb40318081008a012c04282bd05421c7411c8361160647547dd8f110f8e0fb44ff895f151a13ac93043898076018c0408045009202141c4833506c21104bf0839c88cb103c215d44514cd0e7600e803b163a00843a58045009620ec3b48af116060e7438b895d0ed614f429f8a8d08171cec2844389803a00ec58e80210712102619c84e914090e2600e803b163a00843a5883b15e20e744ae838916061f1c1f6c04900965ef434987152f410e7600e803b163a00843a5925b116a657c56089d9137e057420f840f33964bd21c4c71715562bc4041804b010e1d9c35986b50cee2c3ca4b8ac10b9216bc8e7413787de299a01dc03b003a4eb452481370ebe012402589ed107208e417991990e5a2a342358aaa807700ec09b804510660e241ce82c1080a3f0a1cec137007620cc1c6c389009210148c84389808a01249ff433d87020e0c8314235808e01248c2838720e900ee01d83dd2b0e00ec1ee801d046a14b45244235803a00ec1ee813707be299c1f689d880771d7c00e98cf007627b20ddc36529c900ee00e98cf275a29244ce8021026e0a843a587ed008e011401d80490e4608e49f78823115e24cc9359495096606ec41c917920c63ed421f918521fe05b41479910837713440228049009646448b88fad0f0a1dec2758509151904de09b801d008a0124ac38957140904de00e8137140a1cbc1ce41378816102439583dd00421d2c4f2883307e227a420782a506ca256ca7288df0fa2)))) (q (q (ReplayFast.packedGroup 6 0x4e2404e87c5046e2eb41fc8a04846f49a404ec80b081a1f4c3e887970fda253ca22932d17aa2d0404e8ab72ec620e455a92cb336250ac568409d86e64e245ea8bad013a2b441f5836c813b51145a0894f04ba0dcc04e98a316b10276939897f127622ec9e783e50e320a84bc18339071225343b382cd0ed60c2411b809d096e1b0407d80d72706251a568d32d16d92b3e147998c958f1cd4a894ac5807e05ac07e88468b170a342c54ac182fe5b2a55ec5991577074cbce498d8eaa1ac424e80e9085a0ccc15a82b1149a00e40ab980091c3103ca56473f852e0e6a011c609131a2054304898d0046205a395c6c72d25008e55e862f0c12263455c99710be21cac6f887d32662372c3048abd0c5e263455c99710be21cac6f8873f30461d2c37787d30f3223842148abb078e2b041ee83df00452af63178609131a2ae4cb885f10e5637c43a587d315891cae55e8ac70e5626343048acf0d9652846434acf958e1cac304898d1b922052563c72b0c12263455c935f16262af45638ca0957b18244c6948e8e5720cc3958609131a2ae4470880507ba534c7898609131a238440b88150fa61cac40283dd29a665c41fc8abc95971b2c9b64ac794c62f52418c20d3315008e3e28023106252245f18b430fc2650440692ac958b3214270862916b52b0613b9331175e33642169136957b4f1c55e4abb9576319255ec74b18be4d7c6324abba662348255cc747337d2ade9968bd2956b4cb45e54ab19052189a557c3b107362aae148981e954f66a45264953829a4a2cb5846cf8156034a137c26f0d9e254a552c2af018e064c9f04a678996158a270c75530464c74250949704ea0a542d18a0109c250f429d84cb02124eac04a45a3a92e4c7414a827509421d54c118a670b4663ec0ad817b13d22a0429d4aa3a4da14d2550c3392f852a6e06897e128692a5e26b84608837106c3a74a95842e084c52b437b86f627a2548c10d06c12a1641d87e2865b0cb4ba84a35824a5eda515c7c727d528763e3883b2ae127ee41d87e30f4e1f9c10889f9338e283c32f499984ba253a165c2cb24fa2c32167c41f088d0b2e55182cb0bea2b3a165caa30fee0b2c58489990bfe17ec5428ae90e5a223cafe97e71456584a165c2cb150a17fc55142cb8e320b2c5c082cf152227ea167c03d00820f8c16742cb859651144fd42cb859625fc54a99b9146a2a5c56742cb952a24ec9e7894309aa1c640218341008219fc57d8733134a28743a282cb13f6517c38c876b0a7a2a8c2fa944b159d0b2e01e804105952a5e2fa8aa2952b1eec55142cf85460b3c9e7897f29862a8a548d78515d217ec5514a438c0a67b251ac99907ca0f8c5218a351701062608e8188951b58541c388a1151321dc0064a8784fe0e0ca9c401d803a3a2a541c01d1ef52a0600e936a81cf00740734a7d803a580252bc01d14ad29e600e983c841300741044a75803a5bda537c01d335929ae00e925694cf0074cbd4a63803a44423c8c01d0f21298600e995494bf0074ca14a59803a642252ac01d2f69294600e9528949b0074a7b4a49803a626a523c01d301528f600e98ae946f0074c324a35803a619a519c01d300528b600e97be94570074bc54a29803a5e522b8c01d0ae1289e00e97889447007453040dd803a0372128c01d04a10dc600e8370943f00749b14a1b803a5a1250ac01d2845284600e95b6941f00749554a0d803a556a505c01d29c1282600e929a940b0074a514a01803a4fda4ffc01d27c527f600e93f893eb00749f949f3803a4bca4f8c01d27c927be00e93a293db00749b84561803a15824c2c01d130927ae00e936893d3007499049e7803a4c4a4f2c01d261925be00e896e93c700749594039803a00e204ac01d0129267e15f899e93b30b0c15f8f7e939b0b0c15f8fb093973f0c1609190938b054c0fb49bfa5f666e24dcc01d09924d824d9c167029126be04984ff2cea0934242477780aa1dda3f7c7ef286126b607b8e0693570154714436d86da67ba4d4c7eb262d1bce3e986f290cf1c3c43344e980aa13a2139c62904e526963fc93509343132c6c3499f84fa540a4cec4d52bc520761ef881c801b058c006499b823658824b2c4a72dad0e5618b8394885310a44b2499784fa5c024c8c7c930a9255e3e49452927f1f24abc493d8f9255721cdc7c907350e863e483a080bf014402f48cb8392564a463c7c921b523160bf87e6917f10741a7826b065122d639998948abb1cb42ae48b38fa255ca458c2b12f5d219e37f941a9047576c95c481d8f82231a05bc709016d204e0219686901f1164a8e480d803a133414d937080975dcc31d981c801b046409c400789e2003442f80bf000e004c02547cf8d0e117e352845e8f2b590ca8346878f921a1a3bbc0ff27f51ba642488db06ca555437483c687e700743e483f328ce6154aae92d525ae057a398c05700ba14cc4f087770c5a017402b84df0a6a1d4439f9751139226ec4d389d50fa6657c4c5893b0f9e26c43fe89dd0e621edc3ca98bb07ba5394c3489ac8e63137c02b805d0ed214d439f9751134e1d444ea875513a2657c4c5893b0f9e26c4282846312861cc4aac89cc8e631ff439889dc8ffb17ec4db47cf8a7e1c6c3b583391346008c2fe89dc8f0b1f14948477780ba015c3b49279138626dc2fa877713b91dee3bd85f10bda) (q (ReplayFast.packedGroup 6 0x22b41c1838521ed3b9e2c38ee58b124794771c52b23b13b86b2d90e2975718ec32191e0964b2c945d54d8781f603bc81443f79b0e0fda76fc0af03c20692769d15d228e4544b3991049d9f03ec07f8fa89d971da49474ea181fe3a82762c16d02d6058c84d4ec3895e11c264fc057193d3aee8f28587216d3aae4f492a2843308647f480ef1f3518062e786009d53445488d9099096e274a753c17102ca40da752c05702060252750c0f120513a6ea6794cb20153a660b5994503f91dbe31f985a8edb0a5c1cf421981ee03c47c04215842a086404a46e58ede1b943b64e978c82477a503c7190e3a281a748d90b0ac53a3e37d870d0a153a369eb87b91ead3a2e0b3903a9d131d5cc114e8788a206047274e7d81e63fd225dc05d0976025273cc11d2bf139d6320863f249139ce0278fde9ce303cc07c8f7c9cdf61cc4484e6d9e92035a735c05527e9397e0b5939c9cbb4d1c0fe4e5b821e158a729c16d2a6e04f2728d05113a6428a640c72d32912f9e39a8bd38f8e4a3a45bc8b706a656ba24ac4950c6a19047b44495892a3b0c3198ec88feb2f9c5e947f382f6172224ac4950fee1fd431787f3041a2eba3f9c495190218bc3f98e510c7a3dca3f9c7f70e1a1bec3f996d89ca30604b654e4f842e025224ac20d092a320421e86331ef11256727870d0e0614dc2988487092a50f43d599dd190218cc7a28e51081e04143d68e5304ba4c3c5ac83af04d605e404a4e538f5a0eb2728c7ad0ff22e04bb5930e99031c34381862f1ed2394430586091902394c298859b0c623d92640cf690fee1fd438687030ff22ebc68d93370a6e32040ea8e729ca71eb472983ae9ca339447298f429caf027c0c54e53887a3dba728c7ad0e1a1c0c20685371c9e073c1d74e4f8fee1fd43f98bdd0be22efa726c4ef2cbd392e3fa87f70c590fce257845507e5038617f82c301c1389e97287c91c4d391e3e48e4387261ed2720c2df2fa138fe71f8e41051a09fc8d34e419c7e467c14191c29c7f0a04147828b234138f68d4827f238938ee8938281220d38e60e895849c6b0e0c1c3917c9c6713e4069442baa1e10aa67bc17119ed38c60bd8a749c5f0a3cc174cdd8b12030429c848e98a732bc66e840f18a538ae0b196512c3d27f61b989fc934b47048fe8763240d0dee20b9437134a0adc1bd4e29844a1a52713c5952d4d38960b688549c4306d44014e1f9c3e13cc2778fc89c3f48f427a8fce93970a1c1459178800f12bc003403b80764ffc4e54aff854a2bfa70ec4c30ac5386e36d86dd0129385e0ed89ff0651329e2e28ca69c2b0f8c151872733820f1a154c2a90cda1cd43894525854614926f6d27d1bd9384e2f7970a95031c9cce848f180ae2a02475c45511d623c4a77848a9c23130ca914e0f89525a7a16cc2d91c0f089c1294dd9823a12d44054da7851e00fc0b691409b0f05bc0b98175208535fe344972f2ced3576028833101ae00044234d3b82e654aa697c4af30261512692c2250d46016c2638689259663cc4f396889a4303fc27989ad1122224c43e937b2a0a57aa67dc1192bd533c6aa1958499b306042e44cd58fd65182663c08f31ad32c63ae9952994f171c4ff927a8fff1be43ff4c119012309c6088c30985f320c3068c88984f30bc304860b184d30be61b8607185d328e69286071a5d297ebcf8a5e993f041c04a4c9d846a18b25d7cb27175e2f22632d12b240a190c8ff4c5f8d1255ba62dc105020e113a624c4d50eaa14d2622c40f169d310e35a8d6e9873016c14a8094986705741f84c2385360d8260ec1e50c5930463068c288ab307840e4844c8aab15642aa809497df1bf437b805700ba14ea5f3cbe70c12182c66a4be799be183466b4bd399da33943038cdc975f62445da48f3ab2a23cc15f82c51f7123ce4798fb29757549c9264b418f8a200a59fc7bf0cf919de162867716112cae046809306c127664ec8fff05823e0a594c0e92b5d0ace6698c2505663462593cb27177e181c5d94b278c1618245d34b258c7618e49254a4f8086010401e8fae8657567c12d834f06550d9e1b38bfa948b2914cb28a4e963b024c04785c8962f262455c4b15864614543894b13a30e47a41c29076961f20ec2254b09a4fa310c5848c330bea3072586d13725963bf2584cb0924fa310c5878b0d18212c3e2ff8c1c961b5f9c59f4b09a4fa310c5848c388f231f14c5d421f86de095210ec21f043a2c3452b85c50ca21e42586c21f043a295c3f34b0b89a6176a53cc4e314f12c262fd8c1c960f1ad4a4a4b03b2720952580d07f070a463a57fc74512a1006600c826295fb0244a2a4afbb3c610b438889e904e25cc257bcbef07c632c2578c3fd280d2bae1b2890c95d3182c3048db895cb182c3068dd4931b09dc4c64ae18e8e1d0c64f4adb898e2b5622e848095a317a40938144956f03dcb674ab582325882502c0ef2c15274601e80f925bd25360b484ab0b1216e2102c20526fa26ca405c1690b724e9409b479781f65b12374c3e10dd10fe62b686210b450fceb6484f12a490db608e818a8613016c1128a28846f19b43e387b4813b1f4411b932d13a20c2404e8bd486130dcc3e289fd2af902763e88237013a4cb4a228b41129e10544e8837307de0fcc5028ad12b3e1f1c1f2918704722ad211bc7d30fa20dccbd38bac813b1f4c3e88373081a) (ReplayFast.packedGroup 6 0x61ec2028d4ca1b70ff497247ff8f461ffa86cd18b22fe143c74784c52bb6436426295db0fb2436a8c5d17f231606d41fe844f25ca5edc093918f0a3607b42d5518fa2fe3c341fe81b525ca18a40f8518ba2fe3c340da8629086e0ff4c5f517f841a45fa8c4c7c70dba1f82564c29904611dee3bd8a9f15ea17d45645187a8725b342d5517f9e1a06f28a3d093228e4822786c1ab1e1a27e28bbc1dd089d3c36786927d03c606c40cb91770d1e35328bbcf0d03b607840f1851b0b561ecc97e4f0d835645da785cf0b1e1945f69d4917b8c5214ca8bbc4370c5205740fb517583623a428b9c4ad26910db604f836ca2e303dc7b5516da2da17b42fd8c8ca2db32242fa8c948d1f1464a8d86fb0d1d459eb5b9030a0430a2c7b54feb9c7e567c7844f9d9f3a5adc7f5501fa04212b480f515b81a235328a8cffd2d6e3ea28a6c6412c2d451e1c2919ca28303eca53512995d237a2892d24d24a24792891d0ef21264824922816d2cbe4144ae59242a1fb310419c8c96a0a340bcb5b8fd29f031d747c04939896e1b0233ec9390cf930466088c2718813c9e87e8ffb20a2013c970432186424b0278ccf27284936d66da94d51e3237ba193c46306820c9c19197caa23f4c0c98289f6a23719c433787090e02350a889cd731aca18346ad511197262e545ba86a71699443eacf9425075940e68b391190ec6456a7a1cf4301fe03f48ee4f43a23204048ad41a1832a068431642bf857e0b0c7cc4047a0723d0c3b1804698930f941ef8d089047567c411825895473124551510d852e43ca661c2972b3e50947754cc199821ad46615109849a2b1a882c03f27994406aa9876aa1ef1c5c38e8b08a1eb2dcc5988b7116c22a045a450f3843e096a551c4d52a362a8c28750f182125042218c4312f39436686c87db21b70ff451a50d994425a4cbdb90d5806a12027cdc03b2c1519de7cd90f32226443c33b911aa19b15fcb474973a08e25cc0695051a2520e1482850c7848e1a52862c0f50202403a860d0a926ed42e607b80be962b2c5405950b581f203ec8ef50b1850e0a048b64e71af8a545cb4942199ce20862855cb5d169a17fc5a74f8382d605c483a4bf58992143a5f0cb8117ea2f84bbf8c4687eb0fd47c143a186e20e827acc1b108993c1e1a093771e0e129c7ac43cfa1e222b41e750a981e203dc7c350a386de294410f509f97362f1c2ff8b8ea13710040e250998a1e1cdca0e850b09ae120284ac18f071942360b1816d217541ce5b88b3107c62d82833c4d52ea1415683991e687eb0fd4833838120a942263a0874516b139c607e8e7085eb1cec17a507b82ca05c485d5077a1b242dc3b190cea0e7468c34c91d89d37033c10581c09cfb1bdcbfd46b19d3639f21d2c3a50d6141c68348a8f0bde2b7a834ca7f15ea17dc5645061821a021a82fcfbb1faa1d8c7e7505da0d642543b1908ca0af0a2c9a4504ba0d615fc8ea5045ad6e403a821c4c90ac53d267a48f45172617c45c65041820e021a81fc6d3012940e65aa853f16990e3e1c79424879f0f3c03a8851120623541df910122524494b399122950f046454350378bf617b45de4823806e04c2347c50f2a5a1354262882308b214c216cc7330d1e606416c97caa0670774b37500b8152034a022c6ff0089401ebb68fe89ca339f472844db8a1e00c426d944c9fff0dd411583ac9feb136c05c4fe98df21c24282421fa80e087c1cc41338f621ebc0994ea986e2501a1facf83070e0fd2739c0511ce539467548e510afe45348898763228d3c4e26297ba9933131422e975c8d731af435c8c989e1b3c34789916f0512470a5e5c6b90d7a2f2a7f0c29b193d399eaeb8e669fbf1354bc64fc982e24b827dcd48d04520c127d9c29704520e8c1d64fb185ae0b9c3894faf8df21c2c17a4017802e13d4a994fad8dfa515a762c6f7313d3a9e7538ec49f570a8caba4f93844e09627c5d2c71e4202527c4c9e90a693e0e8b891bf070a41a2175c2eb2e0d3e0619787110a693dfe59983e116893df625984ad247122b6456903f20860e048224f79ad6a4b6c0564f699ef23da483d838523153dee20089f3088d3de67b48383070241727bbc7190e3a643a7bac7192b023db27b7cb811a46610c69f4f6d8f7a66e27b5c1712d553da68bf9071070e47aa7b3c05500a6013c8034f65ab3e0eca7b1d4e3052e0b74a1287b49e9b00bc7a64f618802111a739c0551ce53b16762903302ce410a786cf131e193d7601f8041007a3e227abc0312fa53d3e5aa8b69178e5e0c59e4f49971e3d245da4f4d806606927a4c5f7178d3d1e01f804321113d162f785fd17793d0e3208b8f16d22df45aa8bc70e365dfa79dc6ff33293bd604f8e6c826704cc4f24b0581fe01440b296ff1609394675492bf25a6394477a4f2f8a6e14cc26e84a29e0f010c07f8f069d3703f474d43d187de0f440df4ea99d52412a793c07d149939f673e8e9a9d4f05ac7534f1d82ca62840fe4e7d820239f2789c28d050a0a2c78591829e234b649c296b09e1f3c3c8e984a723ad3c3e25984ad23993c367848f0b84f656b471f4f09850e0a3c8bb4f07895e4dda754d0410ec64142728c53d1ca21d8c7544efda21a1d8c8944ef9850e0e147294ef78706394a77ad2bf13a6427a621cc431ad93bce44e823e9de33f9c1c08fec9dd3016c1498094915b))) (q (ReplayFast.packedGroup 6 0x2b846e48811179e262c4a292ad262235e42fc8da8a60b0f840dd52ff898612f4230523190724bfa121c243073532b61f183e51959448e393912294f30e6c3d98a790bd102ae38980ab332d2616918864122791cbe3a884df0e5e2612980c83914ba4bfe3bf87e6a5f717ec2fe8b888eff1dfc3c18450995717f42fd8cbc97fb2ff48974b33b3262cc45b083e516652cc61f083e316612ff62fe8be919560f945fe4be987c20f8c5f44be586ca4b345f283cca5e70f9c9c683e8a53b4a6c6a652359e6618fc75b45db8e864a742ed4aeb8fe22baa89fd13f0c7e48d296dd9db25af0dacc619484903b2e1c5e88b73103a2d1a969c08d01224b460a289f4a43b5e74a5f4e1591b6212470a5159b04e0e6a383d1590e0d44a69689128a25f44bc31f864124394b061558038a48f60d49724305b04e60d41824a5d94ba459431e915e8e0f491c3839160a49f2e4c2fc8ba295d34b0457451598c6218d43199158a48f18fc32092469deb03c477a4dcd821e1b3a574d1690c7e493a303cae90c0e3732968c6310c6a44c2897d1310c7a44ba894d1330c7e4882303c60722514b06318863522c94afe911863f22694aee5728dfaa573346c69c47258e4a1a9a95ac72f26494ace5ee92b18bf62e92956d90d0bf617f46aa52ab883207ca716c34109ea13bc716529b8682118c06887dea04b10b41d9501fa03e12cc25390249ebf1c9c7af5293902a261c46d884925264a6c3748e1517e14a6e6759565187d4a4ec6d8d36a51f34dc7468d30a4f737ec7468dee9ebf0a8c4264f0d9fc60bfc8594edd899a13243c74bf5898a2fd2573c3410966129c7af4a7f9bee30f469a8a811925268e54f8ae708d629fa417c4f11db9188e1258094810f17042e18f0d010e10cc96389ea810f20bc3118087178920bec3f85c10b863c34311882f24f618a44d1528ba4be5c9a4d1c623105e3c342e185c1134649ee4e489ea934720bc78685c30b82268a558c05700ba14ca4f0c2750071268e21f84332f5a27aa417c0870c46367c93e8dd30bea37da311c3ef156249f493d8f0d0b86170431189e106b227ac1a9882f13ba268c54089a693c3188c93d8f0d0b8617044f089ea8c4749ec78685c30b8210fc21989eb2f5a188c3bd527ba4fa49ea296c3110a592d6e5c1840f16b549ee78685c30b82021c93d8daf1b5a345455489ff13e631ec5408c20a4f749e404392658bda17ec6f24aa7954e0eba926c7bd199534463f687d128264d5a396c72d30e9007e67f8cad17fe34445c0801f18b9484e93788e0a2fb238c64a51238e3e2c2263ac5ff18e943062fe8cfea0a308344fc42d592fe0b5498050419a8a103c6524a6f9bf21a3e70585fb1b5d142e2f88d94810f101404343138626142a26bc05720810c8638c82e48627135cbf740878642414423a84010ebe3c341ca8433010e16641d940879e1a110421984010ebe0e540438c5b00ae1a3c9c796131a9e12fc1898a6e810f10043af8f0d088210cc62d805701d22cac66380870f4e62e2828cf0d064249e421f843322fa46627e5c0f12d9d189e313915f0c6a4932313c6330c8245a2190c75f1e1a1324a91844127e20c84313875f1e1a10fc2198fcb080241446634fcba4f23f2a828d2790de246627eac3950765189e1908f0d088249e4219843f0c4e3f2e31491988c4f49e48cc8115099207dcbd6851b30da021a190c6270ebe3c3426495230b3267b40bd805913720a5c13d81151dd2283c2cd81b1087e110427383ef035e0c847ae8f6720a23f548a886351f063f2c25690c08c4f1d7c78684c90882548c9f886271e1a10cc200875f24ea448c66392652331448e264811521133ba41d9462787de0ff42028f0d02f6016426489ff13e6110421f83dd25ca05ec02c89b9052e166cace8a0f099216643af92750c4e548c273853d066a06f428095cb0d2243dc0ae9613224643d484492130ed64c1c7b64e2ba38a42dc715906a84cb12a4132526988aa129c246525789524d22928d37d19f5492e31d81fe871f0a64174838ea49327a4bf5516fa0a644ac85290ff070a52ca8b3d6b1201d0a26144828f1c7e0e8c8b7486f90de035a7ead1671fa93f2e7e596b7204d4916448889310fa4deca82814aa4774dec1c65239823a57aa524d8971491484e9f68bdca12b425496c48e39bf634dc67588e31be51ffe3ff91fca40f29341d751fd94fa35328f5c0f103fd001e07d8006809703fc02549bf8e8626fa031c0c900c53b762548edc90cb05ac4324f1986d63c621fbc16b07ed3a3638f8e8c843b20e410e4e6782ca0532550c71d154134a613e94fe8643076c69440b181620c82431ce6710c53df625b8f7c9e130a2c78451e987f65f326bfc2991afd475e261970ea3a709f4baa51cf89ae62621f6c64f07d9442636e9108881703bc205452da58e14b2513c407144d287e39a8a1e9dbb03ec76e458b8202162a432c0f710c9291e3fb8a46946f1fdc51b4a338f9228ca2b8c6290ae12f2e0278bcb28b9473693e91989e1b49e493e8f0d233147064e191bf8bea26da8d3d27d1a9946863d683aea33f2e0435a8d3ea33340dc8cbcbc7176a17d45cd4f4f9e9e2f0281bd037173217c45d1518f8c6a5b028c5d16d18f231f42f88c76a1b3079c2274f0da1b206dc78689f8a2ff23441de4f0da1b218a40db8f0d086e4caa86cd0d91e1a) (q (ReplayFast.packedGroup 6 0x1cf422383250eaa0f3c3894325811a121493e8447081a1c1c30297c9255a4304728833f1ce9011ea4682bd04321c1c2ef927d038a065c2f0818514ba285498087f7064a0bac29787550eba14a411693130e0e1814223840d24fa4ab402390c0845b1f5c14c8eb8808f262c49d927d2fae111c35883a31ece1034383912f060a38fc90e809102c21214116867b008e27da33dc53f2fae0fd68888cc0845b261c46d898b1276644c6558f7d04590c96223841d2e820714066927d088e086438385df0bc2285498087f72ce214d419283e7893a28441559792864b59c429a96cd081a0c940b081832b760eac71f92ad26265f5ca6386b10e0e181457090c1131624ec19f8e750eca3bf49678f26867f0cfc29f876307ea330219fd7d71ed232ac66085f919a10c9638385352d9a121c0c2860514ba596c19286b30fae1ed41b1833f06874c4c86092551316261c5c0893b11b64b34ab48c70867f1a3c92a8df0864b1c1c3029827076209741928e512fae39d43b787631ed2680c860930f195633d2192c68f261e37c2116cf4700ea214c48188c111ca3b4c97983e70ede0a9419f421995fa0864ac881c11bbe15d4064857300721ecc0df87f730fa1474bce84f904560ec210ccafd26021fdc0cb82190a3e042428d8a29288250442a685210f4a1ecca3182b10fca59ac399822d072a0c94223422d959254ea10cc219032e2bf411681c52f3a0d0c57494410876655a1a1c22d038a086408a819b15fa4c0428e854d06861a4433d84d90fee1ccc50f8713028a0ac4663469186de050c1cd8297012919ee2a68037038a066c24081452f1e331c9b9979886872bf40cb822d038a5e7410c84e706861f9c507816122a242a431f81fd21a640b4205c33111210d0e9808a1515fa086411681970a2e177c50891cf2632118c93e854d038a5e7419a853d08760d0c3598a0f05364d940b0814304ae494c03892b316b6664c38c86e5199a25844ae85fb1266496c622867b32be347a038c0710c7e47c48c9901b1f8a0a1c0778f6a80e339cc038909d1f4244e487c913d22423fbc2c4828708150d0e10c843b142a2bf4116819f032e145c2ef931909fa136428e87f70e260714bce982729160d0c15d862386220eca1a1c43b038a5e741aa92c907650ceeb9198ba845b08640cf819703362bf450a93010fee572c06881ad0a024c6401b8ea9045a5104c1899592e6d08b628080d12b9614f428e851709f20ac4113822b2e6e331c34886ad02be18140688335030a08b4985844b081a4afc42e8ae12182262c49d833b21ee1daa19dc85d2182261c130c8db06862ce4708422d88760eca10cc19704c20714bce8afd0c46136450a93010fee0864bc898d1225228a4a2087a50f661f94223840d045a143473e86ff0a76432445e422d8d665b54a8b94fd0d8e0e6cba392a310ba08c412e86b911e643044c5894512c6311c403871917c1086657e8261038a188c0cb819b030a136429e8a15260218142ef851d0a2e1a5428693190e2a1cdc399979d026a1fdc22888bd044a08b4a45839b028a0584add8447081a086420e87e50f6e29bc40e8a4f32e22b844c5893b32261dac4cf833b13b20ce45e54a6f9be229bc1a187d126ae1d1c4c388db1c222ce4a164e1199f22f946a24b398bf632b24cfcb090d6a2f8245ec37507611a5628e8afd04c2188c26c87f709fa1c4c0cb81c52f3a067c50a8447079f0c7c1174343989617ec610422f883a0aec11783b084c32bf431181972602572c06781ad0a0209845148343044a089cc689129142a51043d98af110ba4d4c35c83cf085f18fc71d9127209e15ec77b4343a8821e9431186950a9a63448948a1528821ecc578885d1452065c0cd844730620d0c0c195bb07561a5cbef842f0d73182c87a8b3907ca2ec2217d129079e10bc1fa91d119a232b45f5442f8c7e43ec88388ad133d0f3e900908f23c2433491f434382be30e41d8426195fa140498081ad2b96188c0cf819709b228543fb85df0a3a145c230931909f20ac4ccb822b045e0e842288e1102c20884a5a87b50fae1a44130927d06860f3c1fa90f4879f03f407988ad1fe23f5c7f3842f1ff50d0e7b394c70c7e0f3a130d4c704bf097c13080fd01e24032130d11701e63fda12fce3f1ece09847878e5b203e097c42c88cd117a0ef41a186b924050986971807523ea480c8fc82612349396e8d884b3237538460cb819b02be0ec2311c19b26665e3c06888b50556130c0e282ef0aa663740a1862295fb4a0c98084df15fa070472d84cb1c2139b60788e6c9c2360c42f44afda5a64c0457e819b02be067c9908e11263200dc9035321a5a6111a98cc4df145228442ef999ca5ff18c431a913ca5a74c0497f92d2a62768249895317821e402a969c19b25a62bf40af836b290a4c34184c30907614c361b587c90fee177c3da501f9e1e0bfc80f52d395fa4b4c0a28e5b03894bfe20e92fe999b1eec3dc87bd19994bfe206930115fa066c0af84df142a1fdc97f8145261a071472d8093097a132cc1f9831304e0ec42f192c90c0a1474389871519566824860cae1102d32ae4c38cab109255542fd90c0a5ff137cbb29485144e09142ef851714224bfcc98530da6022bf40cd815f09be05140e295cb1cb612f4265983f24fa2f9cc1898270762178c12e8605261a4c4ec958db0a61b) (ReplayFast.packedGroup 6 0x60c04a868f0492188e0ca903684932ba421d840d2a9644a40c290370846462c19d885d0492188c19c863f23c11a3ec9e98348c470cec42e824906724462199c0470c5a078c0ef8191183a0e9403883330c46546ca96850f1d1e5c545514623911e071431685172a96111c2a6855309ce1a3c33b86228d1f1a3c31f8fbf2d6e405a347cf9f2d6e3fb2311c4e70c4519de0a18a0f012a0a5c8ac4623828a023c0b08cc70cee188c7ce83e70d1e5adc1628fe68d1f3e3c7d18f99095616241c08287124217ec66d46238c7e188cb5b82c5200519deacf8e072e61188e7c28f9101e2144e1988f3e8667135431681e303be064c60e81a10c0a06b40678513225e111c0c184bb21122cac833875d090e4af424b84930dfe2094754833310ba097498744bb89aa1d44640835d097614d2289c1ad0c5a077c60e84cf8aa21534223818308ef27fc13043a79f4e18fc7e8432582ca07f2038c04700e253646a64071808e0e9406881c5074e01c48949199032a0c941fac17725ca283cc1a432595d210ec192946301a2139c15e81f709aa153428d852113e605840a1833b07ea3b2489391612142454cc79858908ee43ea1fac63f01863f42038c047074a0e9c06881c528c618b40d0851f0a2e3074289851d03be15344f9814313e63f7c273807081875d14a3d407182c20af4ce387ad31e601c4061863f1f3a0fd4b5b8f8f1f463e7c7cc858908ef0e0462943f59fba3fcc778858918a5030e06183e79f4a5adc7fb40c387ce07f4448889326f6030c7c283311f210f9e07b80f11f090e9e06881c502461cec99a93331f5a0abc155850d088e00e460e8edf08b25d1a1d2c0471a990e66a4583f086ff1e843f2433b8c0e0cec3fa83e119450d0e20792cc8677346c30383e10fe90c9697f913e857f130c2864261822a5cdc1b0982705260eb210cc75d0551011e93e804730fa086498080472c7a15cc2ba87b309be06fcbce81c10e0e18148978a1530620984a2580cf019200e415f875d146e1ccc192841d25a90c9656888b12b750afe15f8c23088d0afe35985730f661e94bce840d00ca2b6c34494fd076252dc53c825d10ba43044c589451276258c4038b81057e0f8c5508ca0857f307c2fd8c4684c360c42b985750f661e940df81c12fb6019426f87f70eba291c13086db0d8e0aa425190470ed1098652387f70e7a031c175803914f25f7cadd8ad080cb5e74b0983b100ca1b6c36384a304061da4714406589be019429a8755040656ec1128a7915a1011e10c87070bbe067c0cd87f7008e0c94130804704321c1c0cb85e1142a4c043fb82bf06761cdc18e98bc867709849808a150432011c15f834f032e297421d944b225e4b6c887885d06760d0c5988b390bf62ffa1a1c7ed168a0d0c65c8d231a7e345c3e9995f0ace16bc11c8989121a0dfc8c0434387be2dc219dcbd91662301c1f28cb6857f297421d82bf28961c1c0cb912f198e596c19d839884c3011c10c87070bbe067c0cd87f704c20c96528830586ea08da130c447083a111c2068219008e512c38381970bbe06143028a5d225e285498087f724fa4b6c42e824932e2262c4c3893b11b60c9413083050eaa0e9424b83432ade208a1d2c3a529150d0ead5849d1e765e4c5084305860a0f7c633919f15410c962fd8cad17d61ba45ff430598b233bc67a86b5154109865fc8be5181109261308987102a205c3e9874b1909011e10c8707032e17843028a5d225e2854980804708760c94adc87c7060a0d241a88a2d2f3a092442e972906864ab2124d8f704910d0e1a48f770e860d2419a87e507661acc12e839513ee5d444b0895d090e4bdc92d869f267e657c6158b8107c63722182ca5d08760afc38385e1032e1fdc182912f14ba1c1c302843b057e0d0cadc9312868756e4cc983a7145a5e741a143a78f8e0cd41d3875531e6341a1d3c7190fca1acc4fb895d24b617ec9ab995f1b110c9610c8a5d008e10ec38381970bbe067c980927d064a0d24516873d2f3a188c52c4325a4fa086452e804708760afc0cb912f142a0c94516979d07330d0c96a885c86874b545994325a602285410c8a5d008e10ec93e8355064a0cfe93e9312864b065cba487070bc2067c3fb83250eaa63cc1f38534864b0afc182870707e24874add83252f3a664cbeb81c51c820e642fe83f4863f09dc1d9430596b62f6a15fc9850c7a18fc89d404784324c042238047083a0afa124ce1b22b209241278a11012a11dc24984ce857f56e43e38447081a1c1c0cb85df0bc2066c0c28605225e28543fb947f0fca08dc35986db0d8e1b741b183a7255a0c1415f81c51d8a0514044967106850c1642e9971131624ecab48b351542312462842bf835a03340c18094808f111c20e927d032e011cbce81ad088e103410c87070bbe17840cd860514ba44bc50a93010fee19ec34797d7028a0244242822d05de1cf442e9971131624ec182833f057e1dbc4fb86b30ced0c163838605081a65c44c5893b2fae0c14359956917fa3052182c40d304e0ec418f87130eaa267c192422d8cf608b4182468fa4fa4c04956467b8f9255aa19fc67b05860cfa33dcfcd0c823e9215fc9cd0c860afa19fc76f222d0c9673a915d0c7a458a023c44704321c1c2f0819f142a4c043fb81c5008e411c4fa841d225e49f4045821f10ba1c1c044965b21e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45f45be83c9167906868eb96132e2d023651484df0bc65e4404686070aea137c0a281ad0122023c286825b30621bfcbc992c2811b56ac240808d0a9a4e3a058c0650162066c5198a268163011c03284df0bc61e9451482ab0162068484f422d9b7e34741f08cd68163091c0588ac712965f6a0d0c0d12f1e592c0e240ab80ca137c05585e280cb49f403240c78ad62c2a044c3e1085e17d466f4065811252a403240b18e6a431a032c065011207040df841f018e03346a68e9b09aa068422380b103d205dc972837b07ce60d2058c1ef323214bc05841a1907220c2066d15b0381031e312806581121814316963d1c961774b1e87b3037e5e74023806501560ebcb1e85730aea1ecc3d281bf2f3a0704206841d213e032401c87e507621acc12e822504ea29e4348917d018e37e46208971192d031e3488a7f25261e4c4df40ab8f4a20e43f14065ac7a15cc2ba87b3037e5e740e0872f30d603340638039055601941d740a9848a5212032c41d2c7a15cc3d987a50fca5f6c3b88064811302ac05481c5024602243168c1d0492353444781a08457349c69b85f51a1d068696a8447028a331c048808f198623643ae898d23420eccbcc87a7304e4b0c2964089a61a065c05481c52f3a067c09181a10156011c0a2909f111e022404780910bc21fdc115844707660ebc663831104ee609c96193528457223c206841d178e50441e7822b0a3a1c4c38a87331e9e0c12115c507154502ae05481c50156050c1158c1d1a9a111c7ef84d5286a130c4f9422b8bbe1fdc05481c50156050c023822b13e608b42a6944a845b065c84f422b8f92071472182ee815706840c28605008e02ac3168c1d29023534223918b09aa617c19a94350a7a0ac410f85f51bae349c66f83e1252d087e69b8ceb1bf60d94207831c815702a40e281230342061430280470fee177c0cb979d028a023c0558349178e427ca25978f0a3a145c2318a1f0742087c225822b0d66609c1cc422ba4f63a349479297191d087e21d88c50d663a345e040ab838a065cbce804705de11443fb822d116a427a054c0a9030a06840d6822b043e18b40f1819122b602ac6a68af10d1e428a055c04722b61a446a6954b0156419c150860707ee343a150d5ab2e5249b2055cd4d2a961a448c582a104be0dbc30388e30eaa02aa1b7c5f50e4e375c1728d268157135429a80ab29fa0dfa190c3e106410c766ea86f31b7d087e11581ad0152011c0cd81970c460c74578868f043e0dbc528909e863b188c11581970bc206b40d08047213e1a445cd8607063a1d7434acb7d17922f1c59e8a8116a90c7606781970fee5f2c18e80ab10cd1a4634a869107ca4e7a18ec1970fee140ccac8a1133aa0c7419384468d2b33ac65983e317e102aea7e85032b5602aca894691987e0f7c69b467785be111a303d9a30af215ec83c4483890a120c0499648899f20e4a3644619a1e306c1fbc2a304bd0e865be8bc707c22da2182cd3519d25dfc649422b835a08ac60e82491a9a034426742b19b1e36146d197671b3e1bb43a1932684bf5d9c6878da1199610bc117c7bd06ca2132115c10f0a3e06b405480470fee17842ef81970a3a145c91895cb2632118431193171c66089c11583a11ece08bc5cd85790af63f6482d9087209241bc07884ab19ed08be115822709ce145c28f822f2262405c90b918d20fa483c8d580f102d615fc13e8812845f089ca6382b10456088428b851d0a3e0684217885d0c0e2ccc1fb8677060a52d4117965b198e56ec12f4677a10648aa311c197008e034484f4607a09a15fc8a444bb8afe4242217cda11a1e0f8466543f59b6a1fd411c8c2686470b7c886400386623574423886900065322000c0012691011e93e804680e3107c0f7404780e20c8c023870706f60c8c03881bf059e5e721bdc3f5037d011e03880470c5a0c8c0df837b038204340bb81e907ea353406884bb248e0f9e14d89e320ce0d821d2c0f10f390dee02383230c5a07ac223432380e2011c1f38ae9064610ec0f991988647111c1f38071038210bc02383232556650421783e70e0e1454290851b00e207040539129037e011c1d284e709fe15341bd833b074e181c31f80fd21da5b3c8684607a2c242848a9914b0b1215e49c943238e0e1484053810f164e03ac19187070d2a13e46a6442f80e20f9c023842e8a03010c9a4442f83e240da1f3c0710382011c31683e703de64642978527016210ba23bc0ff2d9d02c60728103251a0ecc14991a11f625f441b080b12e5910be22383e7808e107c316437b81a213fc0878143012a0dec14c839b0f662a5c1b8437b8a020dfc27c80ab057608ac14e43338efa0d646e6424983be18b2038c3330e0e0e940388249038a0dec0bb979d083e15442a68477088d0dee1248333074a01c4023837b038a1c1c2a9854d088e154433b812323321bc4663814486f709240e28333074a011c1bd43a7a3c218fc88c437b89ce0dec59386350c6207841f3437b8c460e9c09184e71dbe5adc7fc863f20550926199824900e2011c0d68707074a552c28091290aa2111c130875d085e181c2fd85f107c60dec686442f89fe1a5427c8311085e480484791b9247e15fc1c182811ca509260d680470d22092234acf730c7e3b22348c1dd02521054c44424986660e9438385510a9a01c402381ad019e) (ReplayFast.packedGroup 6 0x27649c889810f62267ca0395df1cca28ec00e8b68933f27644c093910682118c37c899f13eb2684a2384cb011645d24cfc34108c619b47f4899f134600747168b8e93b34e443d187e313021ec450f89a100fa0a644fa839b13b206fc4fad39113ea287e4c0834108c63fa49aa91a6942b14041a049f593421e8c3f193910f620a54cff49e1acb254d4b7249d9a5ca273641495e7003526fe0088eb101f238624cfc3410cda268c53e86f9036226363c28d4c930b004476081011d6126063d18a8492f30d04021884f26ee4dec7608e952dd23862486c90d182e0a1476b492185324b12486cc171dfd23ce02980511cf50cb63ae832c91c701fc03c8562918f231c75981671ced231e0b281711cfd07ae0f5979c918b059c0b890a4917b392c45e48c38e522fca158c2b11c7923060888360917b25e431648b5a44618f490f48b182f2223a44fc66f0fee137ca57488f82be00cc09595768a6b3b147d68534894312842d34869850639aa433d08d1d15217601f80432115208e9ef89e30fcd207685482a11f510c2e3a5830a902716fc9f44807810e4fa237fc6ff275d0e761ce8e2a8faf1a94101479d82ea05b483e42ed8a3607da16dc2db05da1c4a3c9c0391402658a2d2c7a50b491e260ae841f03ed1e1e31b911685830b0411e400b8a8a5bb4484805300a2002c44f90a7206a551485746ab8ee21aaa3bec5c30b8202523bac6c717a51dc6368903e8edf0574a5e92fc8e7b38d482c838120d91cde3218dd88e5f0aac50040db8e76036a35bc7c30ace1ada392d357100d1c564168aca8e0b103c945991e8ab712a42ad46fd8f8e5fd2379c4cd06751bb64f584488dcb1f1c36d8be7098a1f9233ec7170cf91b5e26685c88bb715ac2ed44a3806e128a24ed83f2d0212744f046b984666092356d0930afe490a34fc6671a21125e3aa84970da21aa2136c26d0da61aaa347c6b30a7a3dd2345c25d226d188e744898c8c0f20dc10898fe8bbb1fc41b287c3255114c62b383f68a5f24d436044e58ace2baa271c4e509c6019c01c452da44642fc2c392268a3b263457d450b90725aba283c25d30ed11869eb93d50e4e2c22217c7470d3a159c34543f78f7a33521f3c7bb24990f3e3e3956c87934b1c18f827702a2385a1dcc4230de10d363a9834d2f450e9e207921312b50e864708343a4de0d0a1cccb0123d90deebd68aa686df1c04461853a868b1bf4382878684cf099c194433b8f4a1f82199d9e73235097e784825f23060a148e1431da58e481a188c631074d0c2607796dc860b00fca28899a85630a0414591a2854342a40778ffc8513089c4634275977a2dec1f08b6681e70a2c0798e2484bf0a341444241a4ca090212dc4592ced092696383af240e1ecc54b42418a1636b2118c9571eae3aa2044c231164a0222118cb2522c908b636c86d7012908ae26197ba843f026c04f8f8683430b0c1a284ec82c3011c83940e7814e584c1388038819b0ad47fa40b58a625d5c29940b1898e30e2055d2fb249d023608a878314cd02268b4863722bd01c63ba833280cb0db4ac694cc80bf090411840479efe0f7c1f28b848037017c023834108c61e8c37c929101ce0194038801d037e4a746a68fe93376230c4f28a830282006c3488f331d6e3cac74194d71d3d01c63d186f925220d045d7862d1e6e3dc494e822b2a9615e41f18da080cb011c073805f0682118c3d186f9252248d4044801d037e3534cdd89e51506050419d806501120d042318fe90a3e01c2044cbaf0c5a0196763863f1ee1017e53e8047a4fa017ca54805f142a011c0ca919680bf011c032805f011206840df80b5019a087c0a1816101d202349cc80ab1a9a0dbc0588c10843f019402f80470112068406680b5038260dc95c80e9011a4e643fa821f18220dbc055421fa7320344a4091130f121c94046416180be05820d0d837175d033620f81f48113019402380b5226603341be808882c30194c1b40cd80ca02d4899922100be439c0df8047019a4b94cdb40cd82e65e7485e811d2bde080205ac06500be070405a80470d2260dc6a680c90342466205ac06500be60dc066408d985e325a044c16123d9017e044805f016a02340c981a1927a52340a1841f290a60d42239137259608945078a50811b011c046919682c3080444a88d10771017e044808d030a011c348805f25721fd4608836505460f2c92f898102c249cc6fd4161a4e64e5a02fc04701121a4403292212266080444a891d0d22061423085790af6484483f92e5035a017c85e8fc123da253401e80f72e9a4864a7e9224818715ec5cd4089811202d406881c5028602c639d80d10a3215342a989f3012a092cc9240ab9b0a368c3068d8e811302ac0c882bd011a06140328047016a139c0689463038a05140b0808925721fd405883652316087c152825f0bea36cc6eb87d329c90226044913301863f02044c42f045645b4044821e816b02346a640b18fea4ae411683e1257502ae0468f4d1eae3534068873b038a048c0d289e7016a018c286894b0f8e545c3f2408d832e019404684df0bc61ecca03979d09be178c3d983090735023602381850162019423086912f2228a484f808d0e66656405581ad0342181a055c04700ca02ac0588a29030a427c3488461011a1ccccac84df0bc615d40e28145198e60c422386c7081a)) (q (ReplayFast.packedGroup 6 0x187426e851c8017002c45e48638016613a16dc00b05b520b60058e4680e3002c038481380164ad233dc00b0cf50b6600582d8900f002c58a42eb80160baa400c00b1c4d1ffe0058cf08fbf002c69246cf80161b3a3e7c00b14691e5600587948f97002cc7947b580161f2a3d8c00b2ff11ebe00597868f47002cb96412f801604ba3c6c00b2cd51e2e005971c8f03002caa4439780160e5a27cc00b09f102ce00580b2824b002c092471380164b72385c00b0e251c2600587b48e0b0a949c647018e861d1c70246f9926a5c6235fc00b2d591a86cba96e48ce7137cbf54671976218345de466f86b21142298c7d30a6119b63d387e28c9f17fc68c45db972a2e942ff8bdc8a4b204c40345238c1a176a117c3e1045d11fe3a5870486670ccc29943118b5a0c42073c05701cd10463d98a48873f2ac4924420582ca0812150c0bb05410dbe077847e86830a2c7f542d182ce0b42195c3fb01510c563d28c9884db1d5c136422b89ee08aa178c1730d7d0b8e7c9832a853b20ec653425989821f3a0d0c0fd20410506055909e826712ac66e40d38e4e149205cc4b311d5007607c81a0802341a483893950bfa29ea005d62b017229f4008801d0016194437c8785041a466205cc00b003a1ec43d187e32722268414a843d0759007600e8a7d00220d042318fe90df2263200ec21b0015004600580110302021c00e86512bd9007600587a3003a110c3f0401d8022021c00584cd19b2192488d401180161e8c22187e2801758ac008800b0682118c38487b10cda1be433980b90f0a00741cd94b90a1a47f200ec01d25ca0c54008401d8022002c00e80d3037e26041f6834108c61f7c291831481a7004400580b90682118c37c87851fd229f494e8a2c818b0a1c7e440b99076007600887a30fc22c8c00e898100ae218a00ec0110f461f84591800b003a0d042318fe90df21e8c40091fc803b00443d187e11302133420885c713d5004600587b101a60044a03839b0682118c3368673253666ec0a0825500fa2792008c0d30cda19cc00e834108c6034c3ef8011035a4d544c080b91fd2193c00586f90f0a1c2c178954b02660044069834108c63fa43ef810f13021be400599bb150602e43ee81ad26aa1e8c785864f0f0a19bcbdb88252df60a7412e84471052103406299c509660dba008c0d30cda19cc008801da5360962008c34108c61e8c4c080b90fba3c2c00580111cb23acc75b857f1ded004605c800b01a61be43c2834108c61e8c4c087dd1e1620a40628447081a39947f4864f0fbe043c27380430cde19cc3388011134666ec0df8523003a097402d803914fa045c412931f0fa21d1cce2898b0966251452286a11f925974730401d80220d0423187a31e160a7447982e30c6a007451885fb149500760088341008619bc3388a7d003a1df43168d331e3e2b9c7e4436f873e014402795c52bd10b8e1a080430cda332cc728ce681a702e441d80d300161be43c28981107259a423a92a681a7002c37c8785130202e441d87dd0682118c3d8867301a60b8c1cd836f28ea01f48fe436f9f5e06b49aa8d4c85c7034c05c86f900161e1441d98d923f9034e37c80b900161e1441d87b10cda501c069926723f9034e00589810df2034a099cb191d59034e0e2870b05e2411c43140b988a2002e1a0846302661e0400584410f461f844c08087017204cc0bf86d681732604099817f0f46002c2e284d701a606bc385870901722a0c18a4133801626043d18133139a401a099c00b08822604043836f0f461f844c0800b01a606f4591865d2cfa0c52069c5c50b8e1e8c1719061004a5f42005c981010e002c06984c90e0204ca1cfc011118e2852099c39f1302034c264800b010e67ac2e4817b0f1620b409991fc8f172604043800b01a613242e4817b33d64a9c1cf81332cd11e060dc87de873f0e7c4c080870016034c264870182fe17221cfc98101a61324005808733d617240bd839f02670d0423187df036266ec099439f9302021c005836fb3d61ffa069c00b13020d042318fe9010e49f4cf591fc801726043d180d30c9e1f8400583fd25ca67ca069c83b0df21c04069878b0682118c7f4800b035e4d54a178a39037238b46aa8d671af9034e4c283411302002c0d7862f0cde19c40438d3300861c0437c87dd1daa1e3432e890d33ea3d440dc844f03d6231c4bc8f0722a9002e41d87a30fc2260400586f90b8a021c9e198830c8a18bc33786711a6660a4cfa8f510a9e24343d8839f0e121ebc2f1866f0ce234cc1a08701089e0fbc200836f12e606f44df90331dbe3a9c08b80d31cb2571c3c0857f17d5034e1a0804326ee081c25388931cd221cc2bf9770801735ac32e87010df21e344c085c70c5e021cc41982933ea19bc3388d331ea224344c2834108c6010c227840101a659f40d88ea71c5a3c1c8a28ec10f02002a069c34108c63fa402181bd01a600b43618ea71e0e3b0472c8e951c9a3afa043c5bf010d273659184410fc1268e0b581711cc1267e04385c893030d04231866d0df219cc3388981272227644cf89cd13ea26843c28fe92baa268c5088d4c93eb1ec4047829907365f8a4e6c99f035e27624cfc9d927221e8c3f189810682118c37c899f13ea57544d09447099601f40458e910a4627324fac99f13b24e444c0834108c61be44fa95d4933f) (q (ReplayFast.packedGroup 6 0x47642c68e6b248a299c8f34ae182ca29bc448938315c22b9eb588fba95c30594537889110fa03c40d6906b2b662564825858d2e724762275d11d02ca477c32e914d1122224c43e937b09d6438c570900f2e1a3eec0d6961f20d52b8654681e302ca453444b890b01fe18bc30985270a8a139c2798fbb035a584c823906b28fa3d4cb5244eba23a477c07f862f2c89029688e90e30c8a479431785cf014a13ac03291d915a7146c80740a5823a0594078900f0a3647642c68e8500260292566d0b501362b2e279878ba9d602fa2d4c58323c615e48ea878b216e185c8f2865b0cae16a40d3973921c63eec553c5cf0136675a3c5cf1502ee4b943e493430c320dac3c54aa3898618fc5538fbb09fe06b4871851723b212ac2c48f0313ca17fc2f994392f7661742f4941d1b7129f60b9863f01ee07fc4498ac923aa21cc448887d007a5314af8906b09ce29f485b811d01821dfa53ecf15024205dc44d8a7d0b3a2a8a53ec177024205cc0ff889502be07a45179377238a5d344e594dd23cd096e31f825b216e5e742ce8a7c959312c42bc969684b705cc7dd80f703fe225448e894d23b222449c1852b22cd030e54e91e30c7e05cc0fd91e50cb6030c85b8587175226842d4906b035e06b47dd80f7135a0bc44488893248a12e4258887d26f6139c8f391d52bd6096c007803b0179030e8f1863f153a3c5409480c320d606b4bce81771f76160c07b82f1095647642cf8aa38cf60512061c1fb0cb62a748f1863f01852a768f18a9d035a41ac564900f01e22a8a564c1e303b64794563d0b70b0e2682551d1e3153a06b4835857b036218fc0fd96a5216e07742264a9da3c618fc0b98fbb01ee07fc448938315462a72553c1730c7e03dc0ff88912706147c8b34aa3a2ce225448e81db216e253454fc51b23b12a768f181730c7e03dc0ff889326f6477c25a970d05e2403c0f181db1d752a6607f80f123be23c48074a97aa2e00dcba74a8d89523b8a542c57b0bd52a0e07f80f123be29fe28f900e94fb3c5453cc67b25c9226e255877f8a2e476236cc17123891b3e27f84c32f7613fc26184851e2a043c27f84c30d9e204c15582eb22f20b6c8e487af31be0af433a98b10db2080c8d191d311364e0c3bf93151d4a016480790b7151a41ac0d981ad223a438c53bc0f129991dfe78a810f09fe130c36782131e2a0b6c3bf98de8d9f1b3c394976094df18d48f54a6789ce0a6c8e2829922f20a548d18a6f23aa13bc27a91df1f76299c111889d2c0d088e82382bd044629dcaa2906a94df139c5374a77a08e06e415e91c9070252ea537c0932285299e31a851f23c929660dc8450942b0e0ca5946e18b7e20dc3f386170dbe285437082150b7e20dcc814a158b7e185c50a4a4f959a2b4c54c99891571292e5568adf0be62a3a524ca93156617cc571455d906e505c2ae8a490dc24d3406789ee8abb292436a88370ab9292641b9340948f13ccaf84a458af616d2497c92f11ce247444885b5147701bc0ff41898786062251cc4cd327a025251acbcf0bf62e72519d3bd0d7d28c65188af707ca0f846014a319a5a30d41ef8ce2945b04642bf813a94231c9c4e69781059127f63e489fd1421285602c929494230faca4c45eb973617ac9968d0e940706cc17745eb973617ac665836b1406367cbb398b9083e36141fe820d088e0cd45168eeb142209746d187d313ee447c4b0840f25ee31e44b18a14945b28b435985eb19962e6c1b598b907fa521420f820d088e0a5c4c8898514061f2454f8eeb306a4b2c1ca8ac10b9226e425f8eca945b17ac6658b9b07fa107c10689911406367c54f97651ef6366c35a84971b39285613b8d9c94072a7c2f58ccb12530ff441c87c90fc251b497589910dbe27ac74345eb8bd628546d18b9b041a28b46cf8a031b4224a42028c79255e107c2078d9b31565df460d4a0387c228b46cf8b9b041a28546d185eb1db6107cbb189f918f262ac6cd8335081e0a94a488a03183528b65cd820d142a368c2f59767153a1d0c93e8da10d4e555463c897f084651bc49d8c1b05aa27e46cd83350f8e287e9ee8766942b51642f5c8390bd60f8493e8da08bd749f450a8da31b3e287c2078c7906fa2e6c1b287f12ece2a746d083e72aaa25dca40925b18360a8c16a884d1b360614b948d9d0cce1f449ab972b07ee18142ea84d10aca17ac6c74a1f942a368c3a18b9b2ece49f46d0955513061ba44bb895f054a31e414f87432ece496c98f98451b392856ada8b9a918f083446349f59a1e17d469342718b7e083c138449db07e017424e49e593ca2e2c4fa861d13ea181c4fa861f041e358c53b8d5f0e324cb4680841f13f62c3c14e83dd05ca31aa4fad27d13e92846414844a93eb35846ad85fb1a95279693e8d6093b34d5c6f846d786d651b451088d90dad1bb641c85c1010e170c37649cd8e4e4f52267c7c91072133c3f085c314ad13f615792c089ef13f427b870a937f153cb6649a3a332377c0a049a182d204644ac857b2a152636a599092930b0ff4a464981ab4e14cc3aa8d3292f3112c9ba845092e727fc9dd4935a26e2aaca42490d8f4e0eb2337c4010cdd193e3278d0a91e732b45ff83e117d50d361a687af0a2a4d9a138c61924fe1ecc0ae842d31da09c2475c6231b2509c650082710769231e1f78419089522f61fe8b0e8a3b) (ReplayFast.packedGroup 6 0x4dda367c017223a03c486c900e83db47648e290b702ce1b3c88e879721c604740f68f5523c907b688e879721c621e480781ed089d21e685b94df216e02942c18589163a478a3cbd11d216e471413d879723ca078c80780f11ed51e5e88e86350b1a392473346cfa38a42dc0b391d90d9e403c3cb90e3039a47942c6814d110621acb5889be8f2f1b3c80790b709ce47648e2811d013e04f40ec91cb136621fc9bd888b2e16062457b8fba827b403c04f91c5216e059c09e46cfa38a42dc0b384e723b2075c0e491e521c6163408e814d10fe221c44588e92e06477c3088fbb03a24754b2f81b320d51846871809b0c21119608e89b2861b06b487141d1814a572c3a886ce82df09ec0d9906b036e3bdc8e4413d9d0a4792094c017216e047408c8ac921c5005e18691df022604f48358179041a119409481a9038e06ac7dd900f01de074425284c9098612f48f191d5329647640b7801683a347247dd8059012a09ec8e2844902da07441c183ab119a233ca9c8e5323462164a8c80150af600ec13191e3053254f482a4465827a41ac232816d238911968e290e3061a477c232887911aa1e5c26484cb23c65de48f3486192ca47623cbc17900b20c348ef8113012a438c232887911aa04f4835879723c62784bbc91790532479a402c7e324ba4f7a3cbc17900b20c348ef8113012a09ec871846510f2235409e906b014a2c7404383bf0d870e0c8e44611a1c647942e7818a88cb04f4835811b061a477c052899b0276472482594c50986180c8f1430d827a41ac052830d21c6046c23291c502da06dc7dd84f30f2e217c43a813b298a412c8f184c50c07021c66c4465827a41ac8e291c9061a438c4cd887911aa07460b683dd03a10c360d48fbb027a41ac0e381ab201e4724b86885f11a247140b681d1870611241db83ab056104f68e28f15034e048409e81d11c7206cc40083ab1f76478c8d182b100a60c34807860308ca42d428d851f27bd180e25a84ab153e477a186c17521c60294077830d23be119444d91e51aee173c3188bb488cb05d401e8f4b25c10c36077803d27365c3209ec1b508910296052821b0db24472052c0a5216e0c34871846503ba086c88e813d23c659f4317865d0b52403c8f5889127065ac47ac8fba88cb029485b813d23c60c34871967d23ca086c88e862f0cba16a480791eb1122239c9c188f9112e03c4094817b293a54f42c191d908ca5ac44b2860f095a3eec8ea85cb23ce06c427f8f1b2e7620122d4c12903b6145487880af2d4618440d2854f30b23c6a186c21b13f204f48f180a5216e05ec186862f0436447432291e50a4e403c478827b0b9e0614c06854f0a3626f44e08b8d23b2299c8f384ad26ee2c042018f1a8a4f03c4b7e430d843644748ef914d11224e0c3178a471f7603fc32e8185027a478c05290b71e2a533480781e90a4e2a347828d4f113206fc27382db208d04f610d813d20d616b4317911d0cb61984541889b061a160c2d48d3a861b447431780a5216e16b432d8a8303fe2254468813d20d619840bb81212f3a596c36181e921c6472c8078a7d08ce3eec181810f23464714bbc91e70447132c61c413d8af6471411194c521c60c3409e838303564722186c57b0b5a18bc88e865b0cc22a0c44d830583fe0c3444a42238b5a18bc43988930446447432d8a8303fd088e8e286031f7615ec317887b124611b48f388771142029485b81790216088c18284cb144630e413d8299234645e402983852c7258cca5d867523aa0af427f9760860b088c05290b7238a180c7dd857b0c5e21ec491846d23ce21dc485803f0b5a3c548ef8657096a074c52285830d0a56148718035060a28bc96f82b113960eac3438712860b18bc29581b723b247242a280551c9a0c1427391d52cee272a111d1c50c063eec08580a5216e05e42bd862f10f6248c23691e7125621dc450887110b2222409a85ad00de29142c1868521c6046c11191df0cae431429581d32c264764ac281b705f63934019948d23aa5d3c0589179132e468a111c10b014a42dc0bc862f099619345118c3923ca0a648d185cf0c0245e427382231cae403a301c57b0c5e21ec491846d10e6224c495887711422184585860300de03dc0778a45223a403c326851b23ca16148ec4603a3ce132c05d80a5216e18bc0ff911d02f219340898a23162a30e48f2829921c6468c2e791790c02582c30183852c7213d41628e8c962b132c0bc8113144630e414c91a322f20e14a5d81ab00752c2e43d892310ee21842d680a5216e18bc8ef86610cae12d42798179148a1e5c2c18ee0960303dc0788fbb208e403a57ec1fb0899029610d80a495f7477c25a90e303663eec85a809b09e65bc257bc1b723912b260d3906a954753e4b8649bf83523eea275c1a721c5029688e80a509d619144df91e323aa185c28b8aa323b241ac2c489a0937f029488e81650c5e19148f18579137e403c07896a503fe41ac4498ac91f7606b4570d64521c526fe28f80a5a23a0594028862f23ca196c32e80a515c2403c08489bf23aa010c578906b02fe06b40d788f11f7609ec07b89ad09ea4ddc44984b3094e4dec8f391d928f65a6c01d4af182ca589451649bf95c2403c578862f137e0804928906a95e3163454f49bf95c2403c0b2817f035a23c47dd827b007a03dc4d68897137e)))) (q (q (ReplayFast.packedGroup 6 0x2b40ee900f040a220c47f81d10a3621848ea420583ce42dc106911d12b248e4186906a8207079c85b808b23c60774773900e815b477c07f96de8117077480780ad041a447404591df0c7647940f190e301fe079cb6790b68117083488e81e7216e05940ee900f011623c40bf906b2c3e21fc43e88731122624c7dd81d1145a4752056c1e7216e0774807808b0206477c478817f20d6587c0f390b720d604648e2820d223a21fc43e8873112258848e4820501ee3eec0e881b121c6412c056420583ce42dc10695472239040e0f390b7020641ac08c820d223a03fc1024103841a447407f81e7216e0774807810323ca078c5704205840a4712081c1dd201e040c87181af0ab1040e0bf820d223a079c85b8165014a040c7dd8eef2be2160c2788ac123a9040e0f390b703ba403c106911d0116040c7528a75098a47648ea858d2e3e08b629c923883cf0774807820d223a022c0f491e503ce41ac0bb822d11e2477c31d838d1d4a129426291d509de1b6444c438d83ba403c0f491e503b6438c10681e720d608b488e8177011623c48ef863b1f7613cc1c6937b2c0d08b60ee900f03d247940ed90e3041a44748f181730c7208b41c891df096a10c47dd95f105e2139c278858523aa5b348ec4431a3c60e448ef84b5045a077480781e923ca083488e863903ce41ac02b80a505e2160c21881b900350e4611681dd201e07a48f2820d223a18e40f3906b02ee015c0458109012a129425e91d90b0a0bc2116c1dd201e07a48f2820d223a18e40b981e720d605dc0ed90e300ae022c07680ff012a477c25e84c323b247542c285cf0af224bc30741e783ba403c0f491e5041a44740f3822d0722478c31c82008723083488e808b02f62a62116c1e7041a5ad488e41e783ba403c0ed90e3112621cc0f394c523c5079e0ee900f03b6438c106911d10e602b409a80a502f6079c04385c9098a412a0f3c20d03ba403c0f3844c83bb08b4871820d223a4ec40f291e503ba06bc0d8839120d507768e4820d223a08b487193b103ba42dc0b281e523ca29bc449887308ca06b48358ab523891196106911d045a438c9d881e523ca077485b816514de22449c18ae687233eec31a8864845b083488e86d9041a08b2184c3910e1107b60b58ef483c312ac17841d582ca53420e6d00f0a2e533486291de839713043eb86a5094506362c386371bb1022e04580170319022e22781d520d6471404591e302ea073487181cb03ba07940f0911d216e479480785870c7203c49d08cfa83ab022c0e690e303aa2a7488e41d5839a13aa045c1cd21c6022c7dd81a903621142045c08b03aa166c0f6818da16e073487191c5034e06ac0c641ed811607542cd8583223a03dc47341d5814a2c720e6c08b238a02940e684e703aa07b488e8017216e059c18481b31f76026c2328ac10a1e146c82244658b06165c44085cf23c907b60e684e7238a07ec0b881ed212a3eea1e1c087163907b60ea91c503da42dc52c8309814a41ac58e8583010e1b0c75141ed83aa022c052859b163907560e684e7238a478c0ba81d5216e005c1848fbb03da224c43994c514b241aa184c017212a44720f6c017223a1b3c34041d5a38a478c0e684e703aa44740f6887d112218fc10041ed88ca47120eac11d03aa21fc4d941d5a6f621cc44581ed1f765c2c80781d703a907b60d994c520d5076685b81672d79073604591c5039a44740b881ed1f760c248f283c30a36477c31d95f109e207621e1d11d013639b48074309861207b47dd81cd223a022c13d851b03d2477c85b8a8d2de90c260e6911d238a05c4807822d9dea44720f6c1ed238a073488e81710116447428b852b23be403c35892f9229907b68e281cd223a05c48f281ed216e18d4293887883db47940e6911d030a022c13d814703e2146c8ef863b160a0766b6691d4839b471400b8129216e073480781d7136621fc439888b03aa3eec0db81b32392266c83541d58252061430841cda38a005c85b8167039a0c247dd41cd802e42dc0db81b3031b472409eca1520d5022e8e281cd21c6022c88e8017216e04740f6887f111608b47dd813d03ae076480791cb013e06dc0c491c8827b47640e690e3011644748e28017216e04740f6822d1f7621fc44591e50b9e04f40ea91cb036e06341e191c8845b47148ec808b223a07348718017216e059c11691e501363a12116d1c5011644740e690e3002e42dc08e81ed110621ac0eb900f01de53320f6c017136642da045d1d900aa471413d81710a023eec01e80f70116495c8ef408b812601f4045808f04f647148ec81ed0a023eec07b803d00aa02942b1879723ce08b444d84ab094e478cc2991d4913703dc01e92588f2f47140b8805504f645ca280c1fb03da1e5c85b850110f3403c82381e71ec114068e28171039a438c8ec80f110f2477c0e891d5094e140243cd14d270a5dd2280d1c502e2015413d85008f2f073487181ed23b2226c43c879691370734c3e4879828e100c8238879201d1e5e0528d4c839b47148ec889b216e059c3cb90b7035207240e68fbb201e47942c6895291cf3c7485b489b802e45da0f6d1d903da005c44d917721c5226e00b911d238a05c4273827b0d9e226c31a863f1d2e4794b3d91e29137005c88e95f103fe3eec44b890b113647540e8969123bd226e02a8043094e) (q (ReplayFast.packedGroup 6 0x4a41c0900525c63c646c390c505be3e1a094c05d204e115402184a90f661e9c02d9009050201647f1816700fa39545179019025240141148f63071e19d48628f87109e13c4a104129870a63647ed40c380ba409c02c8fe30b1240b403f807b0b061634b11902e815b016c804827d00b23f8c0b380ad1fb663641be814e815b0e1475140a585022652045c387001901963a895ca802f014ca06400780ca447400b90b7000e478c0b48129011641ac05691e5018616248ec857b027a438c0d4852b1f7602948078aa323bd04f6032911d002e42dc00391e302d204a4045906b0af604ec4389383018616248ec80ad23ca14ac0e640c3811641ac032911d000e478c00b89a1216d02b6045906b000e478c032911d002e2b1a045c00723c6019488e8017216e06cc0d38fbb21c6026c04591e50b0e173cceb408b80ca447404591df03663eec0d390e3013604a400391e3002e42dc05299d7026e21fc9bd80ad1c2629fa056c065223a022c8ef8017216e04a400391e3014a04dc4438923129a1dfa052c065223a005c061408b80ca44740d3800723c614f431e8afa800f471400380ad2392019488e8181002e42dc052808b20d60e0ca888ea28117019488e8129238a001c00b90b702ce022c0c080a50366069c7dd90e3013604f42e785ef23ca17242c1814b10fe4dec70980bf201e147c85a413d814a019488e81b31f76069c871809b000e005c85b816703025444440400780ca447400b90b702ce022c26484c5099a12fc09491df23aa479c8ec84ef051e1d6483581b3034e3eec871813d000d02b6032911d002e42dc05681b5098a41ac825961c827b17b456640ada38a02b4032911d030210d49638e4e815b019488e801704f604a40ec408b80ca44740c08017011602944e480ad23be044c264809504f604f40da843507fa10047b2839c827b471404580a5139202b48ef813d1f76019488e8113099247240c6906b034e438c04d8017216e059c66c8583168222042e59198831b019488e8181012a09ec00b90b702c647140b7c3832a6e2ad209ec065223a060408984c9012a06cc0e8904b02de4712056c065223a005c85b91c5015a47240c681b3027906368e4853d00ca447404580a51f7613cc5c7952d26160bd45e38b3d07ca0f8c5b48b7d12ae069ca0740ad8a7a019488e808b014a04a40d581b721c63eec56684f30b962e3c5fa90992331019603291df031a3eec07b803d015a478c04586d903f602948e2914d1d2e13cc44a89c7171e38bc5fa850f2132118c5e3845107ba3a345e087333096466209ad94d2d690196032863523ca147c807818d1f765adc0c68fbb015a478c04580a509ce13d40a091d5283a614a032c06521c602b48f184c9031a3eec07b808b0db2029478a81ff026a41ac0bf81af15fa077485b81e12a2249120f0c06521c606bc04580a509ce2d040a041dd900259ba09ac18d0116019487180ad23c607ec09a81c503ba42dc043966e83bb06347dd80f70db2653a0c6c06521c602b48f1808b03ba06b4835818d24f259bc85b81e10a3e07448f291d50c6a2bc20f0c0ad23c60194871808b1e2a07740c692792cde42dc0d6906b0362584c05291df1d2e03fc57e96a520960c9c0f0418d80ca438c04581b1014a06320eec06521c606b483581b1201e03c405691e301161b6405281dd23ca29bc31a88912706035c0079635031a412cbc8927903a226020eec06521c606b480780f1015a478c36c967d216e07740e891df081645320eed06b01e21b648ea96a9145906365a0919880cb07740c68185015a478c04586d903f6029478a80651f7606f40e081e7216e047410291d5010e2b02102c09b2d1a13d442d95f1111217b40c54065831a02b48f18065283a4fc4c29904b03722d02032c205201e07740c280ad23c6022c05291990282268c2e5954f0aea5ec403290b6840b061404586d9014a078427384d527e246642f3851f23be3a5c546889883c3411c201814083bb061404580a501fe03c454191df201e479428a81e0831b061404586d903f63c540c680ff01ee03c48ef8fbb201e14546a781d103ba06fc16d851b23aa41ac82391d909ce597a0c6c185015a478c0c6817f015a478c04580a50bd618d474b91e5099217242c980871682268a0f3d79d25ca165433d41dd815a478c0bf818501160294478851f03ba47920f0c5e7231d077658e85eb24c649d45d28609173106367bc906a818742dc28b858923b102b652080ad150607740c680c321c606e4835863f2ac107760c681b90af641aa0c6c0c3015a07ec045825b0379030e05281af20d618fc54240ada3ca18e404586d9015a160c2c291d9031a07fc44988730b0e42dcbce906b0b5a030ca6290e2831b03fc0788ad323bd02b62d691e50c72029404580ad1751040e443887d1246224451d85b8815b479404580a5018635dcb6090e281170774807810323be146c04591e303ce42dc0ee900f031a438c0f191e50b0e083488e8639015a3eec07b81e123b106360ee900f0206477c106911d015a3eec07b808b23c6079c85b8165023a146c8ec96270181040e04591e303ce42dc0ee900f041a447408190e30e6e063477241038116478c25a820d223a190c0568fbb01ee079c85b81dd201e078c8f2858705e102b6081808b23c6083488e81e7216e0594102887d1122) (ReplayFast.packedGroup 6 0xac026997722f6108c50b99eb2831013620e89a680573a8473783248007017402d8057041a10e419689a680034b1c00882f31562181402b80ad00f601e402e805b00fa01fc0008003236a46dc01589df041a07948858fcb21c100ae07a84a91df61d1420687ed32e2262c4c388bb128a00ac00382fd0ec61d844b1926108ae0284437848a8057103419a8439060e442c153802a800700040088057015a017417f8007087201348ab915f225612a41408167000501360088057015a3a840b285128003004402b80ad00ba016c0268059219e42cc8658f0d01ea12a40038439214a42ec83d8281000239b2015c1651cd900a619983b5005200ac3a7805d00ae646c388836900ae0174c8d806709be17dc232402b80520ccc015805d00ae4d34c8d8a9300ce284c20789b108d2294a015c333002220849a6862b136100a6199875f00220174015805700fe02b4919922f095200a4842850109ce13bc23e922c805300a41be8333002248cc02e922f0952015c05680f500b2430c1da875f001a21dc48585490bfa151a014c333002248cc02e922f0952015c05680f500b646bc02c90c3076a1d7c026802900fa6364842803f02c613ac2a3855b120e09fc13e937b000e4654b85825305be3f1a275c05d245e12a402b80ad01ea1d7c2758507121217f42a4450780b2430c0b1803f00b646bc00b86d5246d140607a8547120a241c9c1937b299a5c2c87581ad1f8d13ae933919500b646bc13e804100ba48bc02b80ad00b2430c02684eb31b24212275c0f502c624542fe855a876b0ccc275805b00b210149a787a7076913ae02b805d3236137c9a68a4a8857103c2158a688667017402b83330c0a14ca199c33300ae0174c8d84df269a10845244333a69a017439c840d0022015c199991b0d661b5426f927d149613ac53d85f514e513ae2fb8a4e89b326c42ff89b6894717fc2f5401190520042231caf9089b17ec5594011956220ec22687fb00221dec03d802900fa01fc3fb944b09b21cc4977819732f212042e487a50f6610dc3f2990715a20e6c12a81290e661412008c46300211206106819731a900463fd801088d3015c02c820d08324cf2215c42b08322772215c9dd041a10aa1c8c20d032e0e42232cae314b6103c50c444da4fa20a441d8ab1089a118e3128730889b2ab456f85ed15e910c620097fc88570654c6a440b80ae01641079920873b18141d34391883e63521c7c73317a50e360e086cd03890dc61fe94848623500c5ec430d8622478431a911685d318ec3c342db89aa0b6a16ec7c906e21c22121c02f06e2090a16dc73b0e150b4639d870b055e1cba150cd4519f20f7c625425b866a141a114c7c33071087e5758988840b137c0cb862512dd07ee343870883c3237c4c594d2803312b434c801909190776400979c83b30a2c147876683a31cc47c441cd94664b5a0a7d27d03a2053c59e94630281053e0e8841d029e2df40e6836306ca0ebc5b489852f3a1ed48cc41cd978e053c5be83e30bd61eec4e6897724b625f439382a303a210742128bc90fe221340e68b69226e4b544c282772f3a2f0c3da86670fa24d5c5da85d512d507360a78b7d05462f1c2f587bb07c61c9c4268185139a25f4464897f279e250c4e381cd178208e4010949524d6663c1c5828f08d244120e6c97724b625f40e88425179217ac5e389c90f8e5ca4bb18bc3178a4d5cc1d81cd0c0a2ea420887b083a30bcc0a78b7d16aa2f1c2f58bc903a22da41b283e10bfe2e3c98287d3175211fc521919883a32f245aa814f13921a5419581d112522f120e8c14f16fa07443e489c9081e46640a087f72f1e512c51484c30c0a1204cb8845d130e268c38488db2aa107464e48251028107365da814f16fa0f841b2871913922f243a195550d4e25fc4bb8b551276496c20e98c7175206e45e186670fa24d5c1fb85d30baa3eac59e94630bee2e3a0dcd35b04ee494c3ab9563056a127c52a8a4d02b6527a066c0c9019906362698522829f49f40a741898bea17aa0a7c9c907de29ac8cc400380a203d4001413d870e56f2094c68915b620b2056c0ad2025030e215813a815b01647f180c3025202b47518fda815b04a4061805b00b240241408fe302ce02b40d981ad1ffa3f94b289238815b3e1c01e80c300ba409c015813d0542053c25684a72062408ca8b96d5200a19d4056414f8252016c02c900905023f8c0b38a2f25c104f609480c300b23f8c0b381b5034e40647f2821f023a052c442887f11aa222c95b813c825300a403e837d02524014129814f05d20b7c80c83831fb606cc228414f80fa0df40148129200a094c061805b00b240241408fe302ce01748138a2f1f0e00f40a78fdb12b20e0c441901905ba001c07c89d11cd6129c818974f2045053e1be98d8827b06240038439203904a606180591fc6059c1c283811fb640640da81b9035e3ff47c390a91fca087cb5f9239110221fc2f7923a8187030c09e837d00b2016c01583b131b21e9c7ed87e1070a04a48029517204504f6061902900ba409c254805900b60ecc7f190090502059c51782d10762234c1b58993027a4b7a094d02900b2016c1d98fe300ba409c804828102ce28bc021812905a2234cb7f813d8eee431421c8ffc8253010c02e9027205212a402c8fe300b60ec41b590090502059c012802b145e))) (q (ReplayFast.packedGroup 6 0x3554213883907a9109e6aa88390bd6355c2b08d5319fe15b41ed8b89084e356430485d48adb33fc2b68d4b171215846a98d55107217ac6ab84271ab2182c2ead357130e175428e8d548bab21246aa8cbd24e61ba4606840d319515b62b696631711174ea358d5083e3084c0f845619aaa106e2b08d590e9e103441387151aae1ce4b6687e91aa21b2c20d8cff0ba632f438f8a712aaa5dfc16a8c692b8630322e9c6cb1441106e2b0841b1ab1158638a8d570ba617ac2b08cff0be2623c1ed45d38ac233fc41b83d48ac31c546ab874d0d9620e4ac78c0d07c61ce4b6687e91aa21c7c17293c718d1156e0c298b48ab30f8c1518a1087b7156c93e83db1a1a156441d85608b0b28fc291c7c90ff2105429189910d7e4b522bac83b07a915c620088308ab7156c6cc45618ac2365c2b88d950e322e6420e943f19920d943de83e1042251bc60c82a3326e21322b8c561043a3b6a2b0cd9718ee20ec5cc8211054a1d2c20786071b2a1c644c183dd3315156eada8b988ab32e6420f8d970ab631dc2b0855905c915866cb85eb0ab631dc152840f17320f741f08cc9334a08346c184470fa6182c19a868b12e9156e6cb855b07c6158460c455b8ab615666cb87270e3e30642ac8d908ab72e646cb85eb0ab61ee43de8d91199215642b882a31831156e2ba879f0ab515d63a388ea8ae317accd28d830c160dac6cb88090fd63bac96a86d704ba09dc13588391b2601743338747261e261c9308487041a13441fe994101d25d442aa801a8ac352045cc45598ab225dc5cc92a11b2e5d9466492991a1a19e4a408c768ab70ccc6c145599b2e35349eb8d9104a233247b6985f1b290f6e9968b98829b05949d0814c87ab5c944a7841506e651143fc83d507b6156422782930aaa1f9c9f39737018e1e0c11b82772b751566089817904461f9c2a8c4c90ca2180a1edc3d5129e1054a22940b08925cdc149855087ab0f54b92949302f2253c20a944507de085ca05844916563ba21ead4932e4a10541b983d50d0a145420587e687ab0f6c1ea843f0dfd15560bd84028aa31f9c26480670895151e3a5997c8a670f7c1d342dd854a08ba000c00105b9090e000824285a300041684205800208120dcc0010371149e0008a3884e300041384523800227f228ec0011251145600086ec899f000426744fd800213f2289c0010a39141e00089728a0300047c444eb80021aaa26cc0010ee11206000877c88d300043c94231800208c200dc00100351046000841088cb0004830446380023dea22bc0011d5508560008214889b0004743429d80020a72215c0010aa90876000821c8817000454a4405800227ea201c001137109ce0008272876b0004b6d439180022032042c00101090da60008a568413000410443338002298a196c00114c10ca60008a5085fb000452642f9800228f2174c001146d0a9e0008a2884ff00042b8427d8002289a129c0012e79037600080dc84a3000412841f1800259b20f2c0011435069600082f8818f000450740ad80022832052c001141502860008a08812b00045004081800227fa03fc00113e501ee00089f080f300044f74067800227b202dc0010ac1016600089ea80af00044f4404d8002279a01cc00112dd00a60008038804f000404a40259756476a008cbab23b9000e88c82e92229000602680010aae000c03c804d13aa004456b400380b200a401287d300ce000429e805b00ae000c38c807d066a10741944003800601e40138ade80f3016401480250fa6000c03380010a7a016c02b807b00f2108c19483350692281c03ec743220101e600191bf13b9016603e8079237e016203ec07b00b200a4000853d0e32019c01287d3267e262c49d99130d6601e44e1804d24ee1e949f5407b80f20134000855713a9016602680010a9e00a401287d30006019c10d805700b22894547874b085620644c3892700f6187420581f115be0614063407b80062772012c02500f226ea001c04d043620d40014079809a1874026821b00f1019e026821b004a00a430280670c1a01e44dd40678c0a013410d8067138601e620f97ac80cf181402680010816153c5f7992909b22772026c04d24fa1dea026c04d0722053a026c05700b2013410681970c4a07c2026c7fd00990176305995f13b1013693e8027a5062772012d38b004e0094033804d24f218a40d283ef0f22185c93c877a809b185c00088e3009a18a402e89dc80cf18a4033404d90660132033c00100f201fc30b80670f8a10149a798bb0ac5019e4ee805d2a9e470202ec9b10c4217dc4e1404d80024fc43e28405269e238a014c00100f601e403e807f0052013402e864b0caa277cbd6807b00fa01e403f841f13bd01760268af900ba49f4596405d889a013641480298052186c0268003165a2acc02e85ff15250176000854f00510136014807b00f201f403f820f13bd00a617980288057059c052402995f200040148551152617e45594029800201e403f856308c61bd2008c615081500060148011000200ac10d800316422aa455886130bea2b5a015c029000200ac93e89d516422bb424085f115ad00ae0148001083e2752001c07b00f2009c20287cd27e2100c96840018022015c02c80ad258e0004001802b214a433c75080812706224483d81fc80574b1c00080030022015c056805d00b2) (q (ReplayFast.packedGroup 6 0x14c78b83a91c1a19ac3328255064f1c2433d868725ca3b6473183850d4208fa12ac3a91c1a1e94096825503f6096679484c108bd095670682551e5a03fc07a8eb51c8a073c3ff425581da0a542658a2304463ad40a880f701e2388c72283172c2507ee0278f31095601540298f170d4a3834335866500ae3c943ef94851db24b940208e63109e0e147794057809e3cc425580550d4a19a433280432c6601d446988f708e215f41dd8f4b1cc5014e78b82871db207ec0968e0d05163c043ef8f25044a1a8c03683a9009e3cc402980570f95014e112829512da09540bb86db0cd2199406380271e5a04440868eb51c46190c2788d2e809f38340bd8259009e014c7768f17291a07ec147828705161e940968f391db23c042668c390746567c11287df06961a0c3ba97aa80a7013c1408f16809f0964731803f02f61a943358667009e3bb4029826310b222441938eb508e614bc72280f1108e12942e4862f0d4a47aa297c473064e0964297457781fe492a297d6a3037d11ce3358667009e3bb413188ab120619a423943278cd6199c0278eed04c622ac4818669064e11ce2c1859b09223ca2193c66b0cce013c7768263114e21cc02982591cc600fc70686690d0a3a7408d8841012e027c04d8e451c4604140e780eb2f621ac401a83770afe3c94be783270759013e12c8e6307523c5ca4686d71d6a11cc02784c519b2194c79e404f9e4a1a1474e811b007e383433586690a5e1e943ff81cf13c2391476c804f013e567c11282912da220fc15e81a510b62814711452f9d3a14bc32485e51e6a15fc2e783da8a5f1a9470686670cca33643c084a5077a3ce429788d288e71b5c75a8f170752096473186690cce160c2cd8f290aee3c94253848d11f623bc2bf84728aef165470684c50aee1e0479c46d98526019a2bbc03f02f615dc36c890101da235401396e505223b6236cc59b1e5201543528577095a5baa36bc17b0dae3dac78b46d781fe03f47968f010526100a0fdce0d05020a3c1438eed1e723b641d481fa8d631a9488145778cd2199c2c1859b1e5212b42464227898a0e44ba78c5f053200dc11383b505ea59da239c17b0cd2199423884731d86129425984e71e5a3ce4328811306d25cd212cd2e504b23c5c352866b0cce0df42bb8eed04c62164ae84577a90a09643588eb5157a048470682250cf60a9c0d985950aee388c75e845d1c8a53c479242599e2e05ec706827b05160a0414782871e023bb479c8ed908060ea49728129099a20b47968f25004e327c2ca810d254e391412c8e230c5e20bc79446b1a5ca3c5c0bd86a51c1a0df433d8595076e234444a820103fa18bc07f86b10b911a963528eb502e23c5a352c6a51e6205d478b46a58d4a3a040b38f168dab026c367c1b31c451b3604f86c3834e3a72352c6a5039e39140ae8f1702da398c0d9820f1c463364b7986b189923cb2355c2631dd91a9670686a52b0a165433d8f1725ca05b473146a58242398c0b68f168a4758f464e4045808a3fd21f5c3eb0a451a561bb87088d170a7420246818d8e28aa0c7c18f2299001607f80048cab026c07d8aca8c5720ec3f087e30532171c10a807f08a1184e5b98239168d10a6309862b2eee184c21485f517ba192e10d883b0a9e63f2315c42924fa17b42fa8dfa885310a4310446188021852214cba50cea10a41598401041a107c58785f10bd510a666994450c2649f46d88c250c5636bc23086b51b5610a4bc18c7e88c336c461283e504721f0433a84608c5749f46d88c2507ca08e43e086750c561acc230d797126625f4230462ba4fa36c41f282390ff21f0439687a3066a0a7c5084621a4fa36c230dcd5924fa61246c046138c36356493e86128c3717cc93e85f71b61185610682ce8c2717d46c04611a4fa3602307c6090a7e01f2303c609029d09a61348c6324fa319c2fd8c5c84d309a45a58c5d0bea61046304269a4fa319a065c56b0c1a1a7a02fc26900bd02b606580ac86870d0c2a346038c0a13845d745e785de22340d485e88bab1d6c0e045d3812a19ea2d2c5a50a2e1d2217bd2c915560bda2e6c7c90d7d161612594848ac312040504125824a05121ffc109100d0c861388d592b6a2e22138d27d04e235341908c69322a2e22138c83b07fe20ec213927d1aae1c641908c69197a1ef45c4820d0846231cc20946f19fe0f6c60688f306ca5554151884d12ee173c92d827132ba352a1ffc32118d251b414e8b888643109c19086b324fa355c38c83ff197a1a9c67f85611aa228acc478d4c8ac3109c93e8d570e320ffc65e86a719fe5e0c2e943ff8ac2109c93e8d570e320c8435987c90fc21f9441d856d19fe0b941ee89911a9a1ed424b85c88643109c3a183210b0a33fc20785cd07fe0fec6ab80d318191736190858519fe0a9420794850466173493e8d568b9b109c3a187ed0e32034c60697651aa21994bcb893724b6254440b84d10c0a173413e83da8b0b0c842b6c3eb0b090c862b68cbd084e175467f927d0642355a2eac427288a30344cc89708adb103c2b645d3a88a30322b0c5610adb33fc9968b888ac3109c93e8d570e32354c3a1840f0d4e034c65e8c0d0ac21acc35a85d28ac3109c93e8d571aa61f4420798711316250c3a180d3181a1c643538cbd2eca24fcbcd8d50884f49f42138d55043a20f4c7f8b88884f) (ReplayFast.packedGroup 6 0x3a0407b814c831f1b0c09d8129009e3a04028866b0cd2047404d879a827701a40278e810b0e162479a85171e5104a603a8f2500d200fc73180411db200f4711807309fe199c16584c3079e1212039c10f098605fc4d7802680d301d479286a51c1a199c3328f2d068e3cc409d8eb500e600fc02080691cc63b648a6889511fa24e479c87db02521f3a039cf2d02763ad407f80751e4a013c74086a50cd2063c79a863b047e398c0ff88911126225c47c889d1216383c039423f9e5a04ec75a818f1e6a18ec11f8e2301fe01d479283471e62013c74080510d4a07fc69088950b062b0432e8f170fba38bc79c418f831e099409d83471e6209b4323897884db063c13281e302763ad47968641029d08fe796813b1d6a099403a8f250c8206b473180ff0d4a45344498897113a242c19b80739e521164b6684e7113260ac0398f392a2e08fa0c7c2651e5a013c7408e45031e398c08c84710132388c0278e81023204ec75a8f2d00ea3c943528e0d229a224444988f910fa21ccaf5800d0b060df41368f2924da5b34ad5925d29fa5c5c29496810a064c6c16c418f82763ad479686a5035a388c0c7970c84cb099474e43379e5a04ec75a86a5229a224447c826d8cd2199c254848a84cb04ec75a804f1d0211dc796413b80ea3c941a38f31098a3cb40278e8100a21a9433586690302099474e811d0276388c01e80fb0136210441f885b04da3914082802704f6213c25496c532a23ca2136c04f1d020474238413b827606cc731413b80ea3c941a38f31098a0ed41328e9d02763c4cc2994392b7217a46a683a90c92117209dc03f00ea3c941a38f31098a0ed413d810b04ca3a740c08f2d009e3a0402886a50cce199428184fb02760ea422e864919b2553c2cb8785104a50d413684d92b3a552c8b68f391e020cdcaec445d9e5a013c7408f3512b2221c4749702875301d479284c5009e3a042c18cd90ca6192479a858d1e524624ad5413b80ea3c94273804f1d02047426286a5027621ec49583a90b06336431786490c023cd21d4c04f2c6e3a02132c0751e4a0d1c79884c5009e3a04132858319b2192479a858d075109960278e8100ea3c940d38e631e5a09941d4cf292b565b3439981a90a310996334866704c90d1e1a38eb51e5a1174731804f1d020ea408e86c287533cb41a38eb508ba398c22f8e45075211cc0d386d51d390ea60278e810b0e0ea479a4473809e3a04028866b0cd204dc43f84731081117e79683471d6a1174731845f08e211ce01e86ce88e303d40278e8100a211ba22fc45d0d9a398a22ec04f1d02014401f811908ba3cd422f83a91c8a03d42378099013e388c0d48e9c88df19ac334940888bf013c74084b512b2221c491863d0d4a16e222ec04f1d02046425a85870c6e202a1d4c04f1d0216242958f28868f3cb432180ff096a01d4792804f1d021a940ff889111f2098c79496cd09ce2262131c6690cce16242464255818214e4131407580ea0d1c12a423f9e2e08fc76c43478752398c02783471d010ea678b845f1d6a19a4332807507523ce4259846f09ce010c22e8f0109de3cb41f68f3c88bf1994334807507523ce4259846f036613d4711445d8516013c74080fd2d150ea63ee8f3c814719ac333817f18721aaa03ac0751d6a23b443e804f1d020ea4731845d0146075474e445d80ea3ad44778893009e0c9474043bb8cd2199c24543a991ee21ec0278e810d4a28b2131c58924d1028e07b81ad1c4501d6476804304c601d4798857d04b2398a03ac8f511520eec47b8043009e3a0402886a5014603b4088807501cf3c041458f1681470ea4796818111ea22a41dd88ed11f2010c334866701ce23dc47a804f1d0201443528667097e29d413d807502023c0477482971dda028c76c43a9830223d445483bb11da23e449686670cca044c2648651004e336413d85830d8249a479c8f2918720ea21ddc667096212bc25984a71e623cb479c8f290302044c11183a9ad360d2e7768d291db1098e47b887b009e3a04131912d1cc5098e476804304b3013c74080510cd619a40d981a71c463a7404d811d107d015e28d8e4480a712e437c81fa809f014c776804f1e6219ac3338f170502098c45388ef04b2398c1a58f250962015a1a5cf1700a63bb4140866b0cce098c453889d04b2398c11f8ed9291a013c79888ab126207ec54b8f38847f19ac3328385047d09660278f311e2e19ac33380531dda0a0413188ab126207ec79c8e0d04b23c9497283278252521212cc66b0cce014c7768263114e23bc02782559e6219a433284b10af211c20fdc6670cca0a3c25c86c081cf122c79440539e2e013c79886a50cce19940298f39051e12e4360893111ae0ef202bc6690cca15f423840539e2e0ea4706866b0cca014c19383a91c1a1e940fd825901ce3c0402982951e2e013c79886a500aa12ac12a8f2d0202015c792845d2a2e521476c92e50082398c1c295b084ab013c79884ab00aa1a942658a231d6a03f402b8f252fb61174a8b84e709fe3b647578e2283f7039c7808053052a3c5c0278f310d4a19a433385830b3e3ca402a84ab091a240447c88d5256e0df49728e63007e2b14bad8eb51e5a132c51140e784aa056c0ae8155018e3cb41a5859f0ade3ca40fd80f501f639140738e228697014c78b83a91c1a19ac332832684ab))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac08591ef02ea05e429581fb145e215413d828f13c648a2020d1ef244605d411e90e903d605e40e981ed243616840fd971b1576045c8408517243e08fc03384f1242a01040948854847f00f48f7922302ea61bc020852b02525b3480c884f045b139cba141ed847a43a404d803d23de488c0ba81eb02f2074cb218f4100aa12ac0f689ab25be214442f8877125a582c05f82bd09ce08b453c908130de5964c0b919106fa5374241959f245219d48d686990d8108b68f7922302ea12ac01e805503da4b7c43b823d21d207ac0e9910321025e742c1823e83db08f4874809b23de07ac0bc81d305160a3c1168129239248a40f680c7243d08fe91184ab00aa00f48f78175294908f68f781eb02f21a14b3e81a70b061684911879d2102486c02a84ab03523f0c0e3901901de15ec11e8113220a09ec1478027099648a211ed223243e22d42798f5a83db4854c3783f283d744d40f581ed0c7e488a0f6d67d03da3c140df41edacfa43a489a901904c607b484041eb84b2486c29582592436099491181fb226a47bc0b8823d021228bc80c823f02ee07acb2d920d21d207fc233889505f60c0c46891ad2ef2072c9144265a26a47bc0b8825924360424b3e90e903fe22449c1852b299a406212cd1ef04b259f48748263210244d40b5803f02f6015408495a503fe4f2c44888952706369cb3d9229243e133414c84a92eea009c82b9019020e4722131d67d21d23c1480c9135074a47ba12cc23d226a0424911817304b205dcbce81eb2cb607a490690e903fe4064448889508ce4e0c46883012eea472490f80c723de5de49144259a44612ac89a8055021208fe840803f226a488c0b9823f30de4ddc094d1ef050e04a211fd13502e60c12094c129232108f611e85992446168490d9135021218fc8409223095644d40b985832ca908f62ce8f4114f108b60bb8f4105020a3c14391ad24524644343879483f712d40c7c517243d036680c913523de026405d8007051605c407e81fd01b2224c44a82ff26f623448d680bd057a00ecccc959e8277411c7a082d705ce1e32099c51f244d04a68f78f4105020a2c14791ad239208fc914404180aa28bc295921a8057059c0288287008208cc0d381b321d23f0c08e80c50056213c8d6937b0db23e6a062c0fb01de039a051c041098a028c89a810900a204cc094921f158205fc317813b21d2048c0a291ef06fa031209dc16500a2010452393771f8609ec1428027021a4722094c4c5014644d40849081046604a2099c233098a028c89a81090c8a2b048408129a3de4f2c2888a88821303fc07880e7a43e147c80c40a38c92336203ac583244e069c87481b3023a35dc5a08fc30b9e353404d818b1102139cb324073895612c490d8459242901a607f84a92dd9019e8a0910280cb132c2a9802680af139c6bf4053852e019a027c0510cd619a41b6809f108500de264865119b100c60278e81006e398c08c80311e6201d479280690cce04cc79480572e72388a018c069006239140328f29009e3a0401b8e630cd2199c28f8f350b1a1244481888712b100c60188e23009e3a0401b8e63023204a4028805280cb00c47118057809e3a0401b8e63023204a403480510a363914029c0ef013211ba018c0371cc6013c74080571206221c4ac806900ea3c948eb803100a613fc26184852e221cd4b9c8f290456013c7408e0d0b1a3cd4322806505d6544a02bc0751e4a01a4b9c8f2923ae00c40298f39095a0eea029c06900ea3c94b8882bd006e398c0278e812cfe3b6402988a110ee00341c28f1680a700dc731866b2a8a3c5a01bc0751e4a01a4261866b0cca00dc0bf805300ae388c27f810f00e6475c24280271db200d4b3a97b7057a51ac11e95010145015e03a8f25006e05fc03484c3009e3a04352866501ce015c7808115018e100c774829702763ce47768ed9114e22a4256889d110a3ca4b1c880f06fa160c0a281170295015e07380751e4a04a4034804f1d02042479c84ad1e525b3428b84e71e6a015c42d937b04b2224c4d68eb480af01a4b8580568213014c01b817f00ea3c9403484c30cd61994084886d031e009c0518299114e3b6444e82c08213039c037805300ea3c9401b80690986013c74088a90146044c75a810911220c920c7c1fb00d1042603480751e4a130c02980371152028c0848e45013204a40278e8100a238343358669107e045c19397b681cf014c01b812900ea3c9403484c3009e3a0402886a501ce4e0c42c813b1e0203e4428892d031e3ce405181fb82125ac4722418f80a6199c33286c0827700dc0bf80751e4a01a42618667022a100c77482970695039e02980370252013c74080510d4a199c3328947108e03dc07c8eb51e020e443608f3880a700dc0bf806904f6100c07340379e62014c01b8e2280a704ec03480751e4a013c7409739036606b47948eb51d3a12ac1168262806f063c76c80751e4a383478b826500a63ce4a8b8689006e0c9cc6e4053827604a4352805303f618fc4a382591d69099609480751e4a013c74080510cd619a401a81170246545c74e8f39013621140fd423faa2e00d43ef418f847e18fc0c78eb4847f04ec352823f1e72014c78b423f825201a403a8f25009e3a04028866b0cd2199c11f8eb5022605f40d380b11d3a3bb408e809b301e34a211fc13b009e) (q (ReplayFast.packedGroup 6 0x15689a80c30c5e012c0208005217e0594330851f203207fc4489383035a5ac47e1404b80aa48540259135018618bc00290bf02ca3d0403390e903fe225446880610fb647bc09499990f9d018689a817f00960104322921f00aa4854061862f000a42fcb5f858302ca07fc44b8051245212dc15691911ce20cec01a80610289019e02a921500823d040d689490cf60e32030c7c9000a42fc7a087e1105a53f48c8921b0952028a02ac0410096191490f91350c5e13bc2578005303642fa025d1ef0096487c02a817f000a42fc89a816500a201842e48ac1097e133490a921b2452010c277828f00d1018689a804b243e03fc02a8005217e160cb5f90e9035a3f0c2798060809701545a0817f0082001485f913502ca3d0426485c90b2647bc03397b70246012a033c17f06fa1f244168085000e272c07e998280ab05fc89a8641243e010402a8fc3071a147c3e4808501b10156020817f099217245a08593035a012e31489a2808344d49138635000a44d4025814f00823d045a080550b0661fc6a684e731d6018407680ff01e2019c073921e80cf1204c3685ab0f9e15bc121809480c3001485f816503fe5afc92290e9035a3f0a02ac17f000a42fc0b285c91582129426492152d32487a025d135018601040bf8005217e489c0b281ff1122224c43e937b0096160c2c6921b2c8a0524874800f035a19747e1968d101e4852025c005217e012c89a4041800a42fc89a852d0082012e061814c808300142969223226a489c00290bf02ca0184081921f026e48e400790e9035a3f0c4d680f711264914178937b09ce13d425c8073017a48549149677011a00ea002c00500aa010432d809700ce17aa002c09700ce00142e285ea800b025c033800500aa44d48f781710342472402587c90f8e4b942f590810186397cb1a93cb02363ecc81990e8809705ec02a91350082489c04284d708ca487c80c8fc30132012a04bc055226a010431a922680df13243f9406780aa44d402092270c6a001402a913500ce488c0bd806f254e2c742e48e310992133490d921f01fe03ca037c067244605ec0028055226a03d425f809729fa1f6c03791ef242a487c0b881a1095e22648e484f108ca3f0a04bc0672446015489a80c301ea2884972908102d607fc4488893270621cc085809708b2035e2bf9214812f54f40028d33093a025c07280d72031042e02a9135210205ac51084bf000a3d0401a8117025604b40988139046e0e8c9e540f580ce488c90d8055226a030c0bd85c501e61f6c8f78171034207fc8e488911fc211949c180f51f8503ce02a913514424b94840816b03fe03cc44a406f82f6015489a80c700de47ba079d22914424b948408da723dd030e07f80c3243d019e2d680f30af64202009d26d24ba53f4ad19680800b004c90a8005243e01049138055226a019c911863901fe160c25882f0800b019c9118055226a05cc2c18041244e18e40099215096216e448e8895000a486c28d91eb203103d6b589018802701040338804800b015489a8067244605cc02092270c72160c25585b91232246c47c937b12ca122490a84530026001490f84c308fa44d427384ff21723f0a002c58300ce488c2558055226a05cc02092270c7216e448c88f9091e12242298965242a247c48580ff000a15242a286bb09ce5f64914406782ba3d042ca817b00aa44d4020922700ce18ec90f84c923de079c2cd921b0cf603d43ed9229034247242aa81151dd2567414b91ad27961a645b640f582f6015489a808500df0684003406780ce05740a7406780aa44d4033908102d60104037865f0b36486c90f862f0b0612a402a91350082489c2bb88991122139c47c97052d86485422997ce80cf01bc020805500ce197a037c0550082196c2c18f410b3616f490d815d03ce01bc02a91351e82079c840816b02f6030c31781ff0b52071444888932032043c47c938310e6035c0138965001e485409c89af2795030e07e80f701e247247e190190a9e04ea037c055037d018607f84b505e10156061805500c2010403780f3a8da4b92073c51b203101be84090e9244601bc91340c3843601849118041244e069c8408631150901c60d98fc280df06146bb85cf0af60f6a02ac21b041a5614096868500820154913406184360184020922702ba01bc90f8633029d01be02080610b2a489c0ae8071035235dc2d190e90b9e01bc840859b2436132451191ef13c246441488299235a48a434c8bb880e33f0c0378061038649e4030815d0082489c0a781c70c66406490f96b70992139c7a295872e6901be030806782ba3d040f3406180c201040bc815f039e082c58e832c80c304b40209227041a1a1402ad2630bca2eba020c1eb03a605e4b21823d008219242cc963f0a4501060208055018a3f0a02ac04100c2015490d40618a56406407a818e80ab018490a81eb23de08f402081b321d2420408d92230af601548e48175018619d41918ef9232101860f591ef047a01040d990e92102046c911857b00aa4724a62887b124603b40bc8f4100c2487c45a80f508da406491484c71fc1018632684ff00e2387202ad08100c201bc079810101cd010691181eb00823f0c0d990810af608f48749081023647bc0ba806724360154255885505160a1c09491c92322485419186750185019e11e90e90236) (ReplayFast.packedGroup 6 0x25404f808d07b210e421f83d32e461114002807102c2070c06880aa8183027c04683d90222084c0138439087e0f4c1d99723041a1114002821b0352200c0b091990282066c03382250135025604f8213087210fc04683d907a60ecc8d09723041a11140028e21028a049c04a9508813f10e404692d4812f47cc1c09194812b0d240b0408d841a05e421f81110872023404a893d290a561414b9137004e025c1b084991555025e0bc8111087e0254a428297004e086c49e95850f6a10e489b808d24fa025ca0a8d4c812f10e404a843f226e0c6418b9485044a05e40888297043624f406389e303a102560468445087e0252046c17900fe086c93e843f011a24f4a42832b2b0a0b7c04d87b51a9902361a4809f088a10fc002927d011a028c0608097332617ec1f08b768183111421f8005087247cc0608b71018717ec5b240c187064b9484240a396e62e1c1f08bdc813f086c0a7409b8e76013415f9434812f2d842078b48812b001493e8161011b05e421f811108720adcc46940b27a60dcc34283ad05263ba4c43849904f101d606384030fcd01ce106814e80e310fc222949b269e2302034c73d1625019e06882ef1536667c261807e80c317ec0a7855d0bfe2dd202ac6772909014e29083fe8057021c3f14013899a30e2002c04b244600ac84080130af6001485f802b2c6e4202009c005217e00ac840961d0096004c911404b8082012c89a80c30c5e001485f802b2102058cca7404b843601060208005217e00acb0e9080808300ac8408041098a035a020c041243e001485f802b210204640b1804b19b2160c0a588831d460df400290bf005642040b1803f00a247bc9e58053000e040414592df2dfe12dc90a82272451012e020921f226a03fc02a4041808200ac0df84c902260604013827b000a42fc015908102c647bcb5d961e8083012c0d48fc3168201042c18005217e00ac840811902c611d4273814b10fe4decb8590190392147ccf69198809701042c1802b2102001485f91352c6e01840258fc309fe035a025c005217e00ac8408119009501860208b4108e9010602087c52b0e206c95390428083010401b91350212015600290bf005604d4840404babd621f444898928083489c00290bf0096486c2c68040809700dc0159081000a42fc89a81c50c6a012cb5280f101cd012e01590810afe5ce490a4041a44e00ac8408005217e00dc89a86352c6e053c6df81970bea36ca015c041011a001485f811d00aa00ac03392148057012c90f802b0082001485f8069244604dc06080610a5901a63288ac080cf01040d98fc30136015400290bf023a012c90f802b00d2216c444818b0b9e489c033804b243e001485f80c100c101a600290bf078a5a3202ac04b243e00ac020805500cf00dc911405590fe222c02a9019000a42fc08e804b243e01040d98fc30136062c2e7813280ab010402a80ef00e1015604f8005217e05a4441886b10fe0474020804b243e044c0be80512c620bec02a91c9018e48a4b239191052e009c26184bd242a486c021845504aa21a44208697235a088413c4055800a42fc0b4886b0082012c90f811302fa5ccc8d68223245212e414685b700e1012e020804b20325bcc038404b8096001485f809521d2047429e802b008201540eb864903662b047e192150a1e387c04d96c910b622240a7818b0bda2e2202ac005217e0254874811d0082489c2e781b30caa3f0a025c055244612d47e180fb09e614f445a809521d25b1442f891d000a42fc91181690082086c2f585b9002715e40099214805701040d38067242a00ac91184b1000a42fc8748069244e01cc0258e7880e700ac91180690c62489a034c005217e43a408e802b00ce48542c1804103663f0c04d9223000a42fc09b887f26f60314b46404b8056488c0338579242900ae0339215005612fc90d84550992487c2528041034e43a42c181b31f86026caa096c8805701040d390e900ce48540218583000a42fc02881b31f8613d40349227009603148f7802b2d8a059c8c8885f10a6014c145800680d3026c08e85cf2ccd019e0208067034e43a426280690c92489c2e78005217e194490f811d230e06cc2738fc3013603ec3c540699e82010403381a7000a42fc5a080750366164c034803508b65edc2f487c9105a1f841c882ef0076552a034c1b3098a5f14be78e710f8e4624bae87cf04a6136c0004067808201c40028067244e488c2c18041217e069c55390e880cf001485f922302d2160c02080551f8601cc034862f0c9a487c25a85b512364dec033808c80d301547e192230b06010403488b5011a001485f8169023a04dc43f937b0a3e40647099926812b069c020408d834e43a2039c0551f8600f400290bf244605a42c1804102fa01440d390e9023a01cc2d988b50226130c01380c504f6211c43e813680e7001485f8041034e43a408e80551f86488c2c1813710fe4dec03380698c52053a033c09b0c9a5b1c90f405583660102025c4b1094e488c2cb921a8083001485f9135008243a4025862f01865912025d1350096010402a90e880c3145c90d4055800a42fc91181650c7e17ac2bc92150026040c91c4013a446001485f85830b12004c90d40418096488c020913500aa18fc0d68b411f8603dc00290bf02ca053c0ff819703c6224c6a6822d2031))) (q (ReplayFast.packedGroup 6 0x49f4023441ba4fa3d22205d27d15c90ffe93e8c8687e749f4beb43d9a4fa552a1e9d27d1b910f2693e89da878b49f44eb43bba4fa2b721dad27d15b10ea693e8b1a874b49f470143a3a4fa32321cdd27d17610e4693e8ac2871749f455f4385a4fa2d721b9d27d1bed0db693e8dd486d349f4579435da4fa2bba1add27d1a450d4e93e8bbc869b49f4696434ba4fa36e21a3d27d1bc10d1693e8cf8866f49f45d1432da4fa31f2193d27d19d50c8e93e8df2863349f46fd4317a4fa34da184d27d1b7d0c1693e8b84860749f45ea4301a4fa35c217fd27d19290bc693e8bd885d749f46a442e7a4fa3822171d27d1b950b6693e8dfe85af49f465242d1a4fa382a165d27d189d0b0693e8d44857f49f46f442b9a4fa379215ad27d163d0ace93e8cfc855b49f45b842a7a4fa336a148d27d19c50a1693e8bf8850749f4639426fa4fa2e4a136d27d1ad1099693e8cc484c749f46844259a4fa35e212ad27d1515094e93e8c14849749f461a4243a4fa30b211fd27d168908f693e8c3e845b49f46254227a4fa376a111d27d179d088693e8d74843b49f46e2420ba4fa36b2101d27d1b5107fe93e8d8c83f749f466841eda4fa345a0f5c375054d078e31785630e0d075e93e85da814749f405141d38bf62dda0e8c98d21ad073e1ba982080bf0dd402f41cd86ca1fac4c4898712d6212437340258cb6100c32e4011a4fa2f72001c003002218e401241c98a861af43b241c7a02240041c09014834305ec35f402180422fea084c7d10211066ec26931c82571fc433387d111661a7c4b5812a804308e439187c105460f7c1b288df11ba250c9e788c924d64fbccc78021071612cc1459104833347fc2798fbc821748142bd907481c7042c25d9240819b064c07180cc831f0cd42ac40af87de6294a4c988d25e20adc38882b9033202bc014849b0a75062e1b5841d2fd905e616f8a9082eb1cec06884010382070c1098071042e019c2188fad0a1a130c013824b049a59320b5c41f075d05a626684cb0cb1059693e882482c31f24184415f835e006a008c011223105665848429186d055668a8ccf07be30820a6c7b50b99052e072846882771c0cc7340a182b21d7422b832f0b360ad405040618b7e018209bc163026d04e6148839a81f703ec99b413780a200fc9fe413386d21e3a098c6270cba053a095c8dd0bae0f2a094cf8d070a3ed208dc37531390466b918694815f02bc87899870051045e0fa814e8227002c1ad41118ce22f72087c1570051042e2bd99328203040407c8fce82131ad488f401f9072007a030c20f0c32196a02dca5d0cc2053a00fd27d0a3a044402d840d003e043c2ae8b7116c617fc5b2405b8016044c76e844f0a2a087466c401f82120444030814f003e1acc0059966803f0f54088811302165d8c005927d021e0874370845107ba016c00f811680b71b2c137805b0f1d045e5a28b850fe20d945fd95651b4a37f435b8dc48217152c005866f0816045a00fc00b0226044428e810900c25d8c1ea801f08161e3c2a8810a803f49f400f82690232323c5fd8bde82331574855401f801611440439881003e053c2ae8119320a046a00fc14f0aba007a089c7e70816044c087411b8cf20e9c46f87d10fa6250c6e194951855046632782b318ea0d94a4885ff1af62372089c5570cc1043e088810900c2053a084c1130ea63b6c20e976300161474c56840b05c61e3c3f388b71e4223c2030d27d07aa6204087851d022243d493e862f0016046c0308119021e0f5493e810b02225d8cc408bdd33262e141ee895b054a237c46e925f12864f3c4a2898f02122f3c46483dd0c5e04a43e88ab915d618149bc93ec82531f041b282cb188e1c8c11c85bb17f50426cb28b1080c30464bb1810f22460f54085811107ba0184172810880c35d8c08783d50a3a62042fd82b2803f018400f411b8d961d3439c878f31ea0cecac4851729d10466005927d0232046c365874d2b1204a42fd85fd083504a663e85f918e5046628e812908020462094d27d18b217f4c628c50823304641ea826907c2001208dc3d504d2147408d927d02222d741f0800502225d8c5ab97632246044428e811b07aa09a4c4086650f7a0f745af8b59165e1d1c3e882a3135217c4ac583f709a22d4c093c6050aca178a08dc1111691046693e857116b9045ecf898f51025044e2a5841d069902ce3a880b2822320e40059050821f1004085c839001649f4228821d08161f9c76e845119b249e44aa8d4c821301845bb400bb102002a081c3ef01cd03fe3d387e08137034404d405587f6015207ec7f115fd0066141801881f70ccc28940f58f560b42079c163145903be10d88bc80bf0aac02f40e7889201c422540d98902208a06bc423079102ae3ec87ce802f12cc00b400b86b220e41ea800b08660d7c20f80ab06b220e493e816100090316044814e81575d8c41c854b0f92133c0e6400b907201c41ae835306be02ac3b983690f061de436f86cb07e24ef40aa8151121a58ec1018fff00f6002a060ce03085237a2005c00b1e5d02ae41c807108960d741a9835f33be1f9cb91817b010e29d439c888f06ba05ec201834506be29d4cc881e93235027e2148bd0811b08dc37d868c80e31114a2c809f011a10e421f83d3041a111400280710692025693e816080e30304106821b029e) (q (ReplayFast.packedGroup 6 0x15fc42f970d038d01ae0c0843d086a149c510404b8c5a2ebc892403585de0252008c2f3002100b61f18f5e800301ac046837d000200b402583d5012900b600f802d029e00d413785f9066d00d601a806b000200b4046814f00bf0df419b85ed01a20d4ca258037071900d6016806b0b86170403f808d066e1f0c01a82f100020df40a78451089a017c88480b90a7a14fc13780d126661cec76280970e1e218a05cc223066e0bcc00882f10e8602e413780d105de3b1411983790cfa1ad418140b989ce11acb9a985324790006046802d000201ac04384010736007c11f814f081a0bcc00882f132be10dc4c3831111b6105c07e40979f5a3b1429b96e70a69023615680350a3a01ac1fe808d000e0c4451084cd0b0a1132046c2ad0a3a0bc419b806b005a0bcc1fe804b029e000420685ad00220cd404682bd06aa0d5c1f4848111ca0e6c43a87d30c16159ccaf85f9131209bc487891304a216442c78223001a1efc38b85810172447a046c335005a0bcc01a83850a3a0bc4000840d00d6004411f8cc716561c742e48a210d66447c3e8819b060500d620e8000805b01ac2e285c7005a01fcc788401005b00b4332866704461a04181402d805a0f54182806b0b7e0e6c19b856705e600443e98001081a10745108385055a02542ee402d843601ac19b802d0dba01e40f298f906a617cc13780cf0e665f52016c6b307aa0c1411f8001081a088c5fd81cf055900061ea830500d60bcc00880e707ba021c1cd87d300021e9c3d68363093203fc0d086b307660a5401694e5070900b612e806b01ce021c1cd801f05e20bcc00882770606258c97b898932be053c2e3821508e1000603580e7010e0eb41d7817b2f6204b4bce8035006600b404682ad0f9228840008485161a133400986fb0e061c3c39597ab0102316c197408d85e6004403580e7010e0ebcb3797b1025a025c0bd83ad04ba0e6c3e983dd003e0d941d3838504ee09ac0818223011a08dc2388081004e041409d410386060bcc00887d305e21fb433287c1262225044b48336812f18142f2811080d70bcc008809706061f44035840d05321f9c33687e30f8e088c0818455003e0eb417892e72f920974135931101b24bdc3028989267d040e035840d02050b6e2b3808885330e6ca3682ad0fce1acc336806b081a0bcc008809706061f4433387ed07aa1f8c1d68305066e1edc12e8365085d01ae03587e681c71fb43058229162d01ae14c86df0db6088c26584c70d660bcc008809706061f441ea946d0fc60c1415683370f6e0d9c11f82f10e2e0bcc008840101ce10741c2806b01c64a1c98140e380e2100450180e280d70bc417980110cc201ac0a74299812e007c1ea946d0fc61f9c18293e7055a1f1c11186e326ca0d9c14c823f08020bbc22880d108ce1192144c229066d03f6ab28304812f1f9c1ea86c7044651b415682f300220c143f18097047e0d9c206996b08a9025e19b946d055a0c141b286c704461f0436582f10e2e199435982f300221fb4a9f838507f2025c1378721126e03f442b84d30fa60d4c93c839a812f1b2c17886c704460cdca9f838505e6004422a830507f21f8c3d093e728da0ab41b287c10cca1b44369875505b60a24253814f01120e6c27084a1263a18141d5809708fd02263f687d32826657a035c3650f821c5c0448c650c0a65c423f806b1315129e10a854f0cc10fe62b3856907360fe41a944a3844a1b1c36d86832f56009c0408217088d127ea3b87b52399126e2648662893319b426680fe818b195c03880c50cae1e94a8f91a6892332fc2fd8320829b1fdc4c8814c891f17ec1fd448d864e31546598ced15022fc2245c54d305909162fd8675091609142fe8320848b0dc412283fd127a2644246809b00fd12361fe893d266600a4387867b0ae60fea245c1cf0bd60dc41fe92cb015a1ed41fdc5f107b5073e10d8371130a0ff4077883b28ee107c1fd8b032f3a073a244c2f116862e84c648b8287f71f241fd893f28da171431540ad86d63bacced83b080531ceca2180ad005112161fd80e6880b16fc20244838dd2261c1f094d326ba49c223bc6090c160d2a23ad12b20263ef483d8f10886f10cc21b800688e302042274161837a07040b0814484cf113c3f387e309964ba2131c7bd0f7232d20dad3d527ae1ef465a41b38642098c2fd85f51a062dd4c208d04834f002c28540a18102099c050415b806a00b40ad831c82fb085c10d81b3158211c4106979d034e05f4cab81b488e70cfc6b984a3063106d629185e5083505f60da82f302f911c601b850e82fb08340d381b3087a01c40be847508ee2ebcbce8ac108fa009c13d847108e6001a238cfc121ce47b48e39211217a03e427a96c502ce11c223ecbf5234d11d621e84752c7d11de2f284758de63362239cbaf0c5a482487790d71fa60a2c0b384ed08e345fc42f403b85de387c01d8c1288df1814270446d893e169a234d7b10d7e00d43868d42845705fc201421989fe5c4411582190909119e03885e6822349f40884465a4fa1ea2060d27d01810c4693e8310854349f4150445fa4fa28d222ed27d1461116e93e870084eb49f413a4241a4fa090222bd27d1951115693e999288a749f4348444ba4fa4102224d27d2805111693e918a828349f40a0443fa4fa43d221cd27d1edd10c693e8f76808f) (ReplayFast.packedGroup 6 0x2f8c939804b12ee326c92d872b0e490176451831f32d64ef426c4035808200d4009844107ba01746fc83ef0c5210046e08c4107fa33b469c836506321fac19a804b1eda37bc4be872b1bea08a42f5405d80821104037872b07fa01742008035066a0f7405383a505960acc15187c106ca08e49f788af1266232431093d924d5029e01a8013066a029c05886250be23772058c04b0c4a10a467240a78c4a0562025c7b90095017602083fd006a02c4053844100de1cac2198071066a0f7420083ef26e6302c1758cbb14da3504bc1823900ba06d41319195230a43fc508895f12fe104c0b886ef279e22943b581c903b254bc16340b1806a1104037872b066a0ff41688e010f7210041f78c4d033a15646a3406f806a004c03780b10c4a379a058c5f105a101be01a806f014f1c6438e8401059501be01a801300de029c02e8911016218a431280b9066a00d40098605088210cc3b380b70d661f9c2d680ff0d6a371c6ee87d5018b555c9a240b1802618940538035016202e63a080b78be2378a058c4410f8e01bc19a8a1e814f0cd403780350026110417387410c5218943b58767322e100429e86b308ae18443f3838f09aa2c74953926d19620d82037c95f00ba00d400986210c4a17b415f405d909200d41ee8f6d0bf60ff46694041806a11040a780012562110400080130c0a053c020806f0e320cd4053897f12ee24ec92d89f700ba4d5c3598bad010e1f9a053c4410002053c1ee8f6d0bf60ff45b2406f8bf62e82020c44100021cac02087190e3e2f32020c401008211043958001029e0cd41ee806f014e02c49eb83ef16fd02c64bf89771276496c4fb995f0d66525c1ea8b78814f0fbc5c1406f80821104395800107ba0b9403787b90f7a2d5c0c58b6a80df0f74020844100020b943958697029e0cd49ea897f12ee24ec92d83fd00de27dccaf86b311462d42037cb6f16862f34025c2390ab10106220872b000200d419a8bd10f720f545c38401168e15641fe8612806b1104a2c4013888210cc40f800b008200d40258013088201bc59387f7014e17943d28a32814f004c01a80410096110403880a680df010401a804b00261104038806f014f59bc574406f88825e748499209086643bc4f0840107fa467414b910e809710ccb9184410fc601c421984410026010402580a7076600d40988115208660dc0ba83fd175e01ba053c3b305262ba40bf80b0809706bc21983b30882010400980350802012c59383fd00df567c8a381d0809710cc0f583ae8083002c05b8071086601bc0f981b103ee041c01a8401002611043139043014e031c26a804b0676178c14b80ff2a2a06bc14b827b0eda45bc0208f6b01ee3f4c09487f4816f01c4009844115d101be01a8013088201c40378ae8816b53cc904406f80de189a058cae90806189a020d20907ea4612009c00b00821104219814f080202c40098395121a3bac24c84d68163053c200843300e23f540fb4041829e01040bd800b086601c40fb8401014f03a46634041886601c4089814f0802331c020806b81d2045a020c03500e201040af8182806b10cc038806b006a029c0a7815303e5029e043807100d610cc01a8117020e1104a9080d880d7021c220807115d1012e08a83610aaa1bc201ac035029e01060ed8012806b1104292401380e210cc08b84410802004c01a800b1656331c2e48cc716561f8c3f38261121a0a6c0e58a5e806b01c4219811706a20d3c0d8844100e20544283849900ea3bac99487e30fce0314058850e8027076c0ef80710f1100260438007843606042e48497041a086c0a78009000e06ac07387d90d0a085c26484bf012600d400983f0806b039c3ec8e4b193a177c2f0819f0e124f4417e4013892a04bc05a8673073e0adc05b4009830201c410d84c9097e1334003820d0012039c3ec8013006a509c0208f81014e353c02599570a45012ecf284dd063901060d087031c9611a201ac0070012039c3ec84bf099a024c1068035034222c438186a8806b024c24b83f0803b053c5d285fb0021004e004817d0385002610d84cd088606dc19d963d08f9001e210817d042e01ac0098415086a10f4106821b00e206040208007163a00dc66c81a50266131419d963d234e18b45d7804b01a21ab40aa4007843610f421a804100e2001c009817d006e336425284cd098a217400491ff241643947de828d0ec60072004c00702020a2c01a838302da0efc46788d310e64b7c0049620806b001c81e905d003a3e32009c0130d0a086c0c081a9086a10f410b817d00e20ac40038041006a033c07c82c301723b1427580e1207642ec84683832a325862070cec51f5a001c02080cf007a0ac402880fd1e4641d48d4816301c2404cb3882fb2b320aa4c3089212086482c2c591fe81fb0b0c07c886702de41940708fdb077a59c446982fb3301033e7db8f8d1f2a2a1c7de40b982fa085c035821b087a10d40208415041a025204bc7d3074100d610d843d086a0104038817d042e01ac10681a9082a00d2046c24318020f845f64013883a004a01dc35b04860f7c1534013842e0604009821b0352232c01d847d19b100ee0be89850d0a086c0c081a9086a10f410b80710fc2007c3e3849b163a33647dc825f14ea12942628bf51eba001c739803b20be41dc82e80f902c604dc4e988531ed2)))) (q (q (ReplayFast.packedGroup 6 0x10ec00688c5002a0a5c768803d020e4dd41b090dd023a00640288729083e02ca028d37306fa5ae200cc28100324b2c885403d80e210ec7688015001a10cc02c803d051e0a048b5910b044a567c3eb86a3291a0e5c280403d80e210ec7d4881d00b2457c7fe809900a20054006805b22d600f425484af22ae453c22c9516807b00f442792e126f60df4b648c5f229d016e038843b22be3ea440e803d001a12dc9714059802a0a5c08a804980160d82021c41d002a00fe005805c80330a3c140916b22161b1455540178ebe2a4200ac43b002a10cc002841f082a521404a4015857a0034219843b000a01c400c8017214a43fc0b38381050e0edc46688cf10fa227411d80151365005e00c801726ea0d6415e800d086610ec002842100e205c401f8123127e06b40a297b72fc2012485480910086081c449889526f6234402c83812c81016680297691f69010e3178ae914ba006ca91851701ea169a01fc019002e4dd415e800d086610ec0028171007e0e0414383b7119a233c43e889d04760054a9c89b3207500fe856900520c603c409a40198876005c9ba8a2f057a0034219800500e224fc1d592e5216200640b88043200a418c078803f0706394c9709985094a16cc03f817b2335010e1c083b7119e21cc44e8042803343fc8859053115a1a84a5d4017927e107c1a482bd001a10cc21d800500e2006400b96130381006697283ab003205c419e90b1076e233c439889d0086418c4cd90de808708eca5d80152c42419200cd05321ba278487f4017802e0e0414382ad16ca006485290dd02ce0474b5c4019850e05c41db88d1112a17ec1004017a1fe42b48028fcb21bd003620f843b00b23ef4038912b0866001405b80a7202603c40fe889111264e0c43980172176003416f9185011641d40d680b0801b10ec00b90bb00e244ac05b80591f7a029c80980f103fa224c439889127060434219800514ee43940d6900b20ea0034079808b06fa011c8fb9185082e317c9a0805c802f10ec038912b016e01647de80a7202603c40fe889310e63c8c21980050032005cb29967d082a077449e90e500b641d200bc019087601c489580b700b23ef4053901301e207f44489383112e225490480170c6a053a00bc43b02f601c489580a7202603c405b80b9016a0324cb980252e22031c14991f7241646a40218016817305ec086843b00e20d5416f807f1c6246140b491fb09d2482a05ac10d201602c653b90e4803310ec038912b240a006490486390cb6053a00cc43b00e244ac05b80591f7a029c80980f103fa224442c88f9086602c41d580192351016e09e809505be461200cc1bf00b605dc090979d018e5c6c2c1920b003247ea058c43b00e244ac02c8fbd014e404c0788433000a06b483a810b1d320e1c20a918505be011a053c31b2c25016602c843b00e244ac20f80b701ee3c8c219800525b2224c9bd80a7057a02c485d8415012a19ec4c289912c86079c05a40b1887610cc0028071225603dc20f80b725b2224c9bd80a7058a461414b889110fa016431780bb084204d40a48f1d156e41d4007858321ca02fc0af822b0331016621d80712256107c05b80f7017610cc002840d040e2244449887d26f6029c15e82c5230a0a5c05c90bb029e107420a814901620254007811f132202fc24481990abe016205cc43b08660014038912b01ee107c05b820711264dec05382bd01763c8c20a80b9038a0314a368452818b107c21d8433000a01c489580f7014e0b148c282972f3a3c8c0bb80250b3a29e205cc1dd038902de79181731f0641ec0ee920481630af421d80710ebe1a6c23a40a7ac1602f4872809926ea404a02ec29702f1012e0738013089d010627e82f4805724341d9802b1465004e0058012806b189431182b901964a22009c041088210cc00980870cda4bf2009c4330882004c0208035009610041fe805d0c0a0cd431280b10d66029c38e83d88163004c02083dd0866110401a804b08020fbc1fe805d0c4a1d0c30287e701fe02c42d68811131626249e78913016e139c06780c504961c7405c40cf87160a9c1c8835b0486674cb49821c8173110407f8433066a0f741a6824b05460b3416483ad075e5adc148839521b6568205bc7431022262448985ad00e20cd4218807d016e08f418b836d06120c041519345031a25ec2a096451d9902de3a18811131624ec19a991704da17b413840b18f321f4c1e9835b08fe0ffa053c74313ee25844ae893324b620443e983d3054e090c39594950439017619a83dd00ba029ccdc86250f760fec1f340a78e321d0c302833512fe25dc49d925b13ee1dac9ab995d0d6614f43f380ff163a4a9c1b080a713ca14fc3118dbc814f4a9c58e84d501d25d4446c8a7480bb1c641ee808700561f9c3db86b333724c1c4fb404b806a004c302804b08820f5416083a9056a1fb421983dd08020ff4116834506ca11fc16b835100ba4a249ab898933a60b643e3802b05c601be114820a80971104020803507aa004c302843307ba10041fe8cc3009632dc5fb87271502315c1a8805d19e61f443a394712b15012e1ea8071066a012c603927312fe25dc4a193cf24b64d5c6f8872b1a7a08e48c290ff058e2b3c8b8404b8f7a0cd41b2804b06a201746f887d10e8e1a7cac585650e4e51a461e99790481012e241840f1926) (q (ReplayFast.packedGroup 6 0xc403b87d100be001404a85fb00f602bc1b287bd013a022c0c2802d166d022e0458140815f0d94a728b4e80f7053c00085fb000a2dda02fc0770fa2017c002803100f609d45bd836529ca2d4ca31841a80f701dc3e88005000200c40a785fb0bfa2ddc1f0836529ca02743fb84df017201ec5a6409d80020f843e886670f7a1c644e783f70c0a4de203bc001029e17ec5cf4005a88a623c018814f00020fbc02f8b3b082a502c1f2927316a600144bb874b24b601dc5d380af0c0a03749ab8b59013a65fa02fc14f0be20002018c031029d017620e8047a2121cd4372834908023d840f894828063030c000402980021ef43dd8b64802300043f58bd7176608a45d2400180221fb41e483c5017e00a41ee801f00020ff4200814f055a08fc1b280c507361f4ccaf81bb1312674c1c282232e520a24181402980ba00c4156814d06d60ec412e80110f6a0e6c3e992d5066e1fdc33d8573127a02fc00f8001083a00340a783850c1617e4c77826f00521122018c0bf0782004402f8455000200c40239463028100c600880bf0002053c00f8365006203141cd83370f860b6a02fc05d24f202fc008801f0e8600040a7839b00ee261c46d9565047e26241b28337005e17e4071822304de0c0c02f83ce818b49e402e40bf80ba623c18240bd86d62aba02ed1cd000320ec000402b8ebe017200ac75f0055002e005801481771d7c0f1401f803e005205cd85f002902de0d38014816b1d7c13040b38ebe410a058c75f1d2102b63af8cc6814f1d7c59540998ebe0e52045c2f9002901ee3d7801480f31d4400a40758ebe0d82037c717021101b63de81cc80cf468408c404f823a013a02dc40100cd016638d860e809327d418b403f8ade11b200ac05b10760164024803f002a187468985f7084d016e02480150be2016a030c40100850126024806130fe0162030c03f07b5012601f83db0092016202ec83b0fee086c015405b807e17aa02cc03f1741015e39982e8809300fc02b81a3083e61042f58d151b1656d46d787d30c1608340cb83fd088e0cd4056825d31de012202bc197311e083420f803f002a08d46678d151b1636bc1f087d303760126c538c7a807f00fc2fd80148057010c20e844f00560d3c1a8827700f601e4133403d907600f2021c451001a039a01fc03f002a17d42ff804317762e4410d883b2edd010e02180150bea6104695841f0c3e379c10d883b009220c44fc80ef00c21e9c33687e1053a0f746708db70b8e0a6c64587d3073a0092024c83b042227e420f803d00c2671c1d683af05264b9403a802500f6596c08681bc808710643fc8211147e5e9c94c99cd032a0fbc3d383d7088e0f446638124807f00542fa8dd32506053a01ac7c70d8e544cbdc86f70d5100be3e984e4802b00541b9802f0481005600a861705e2101400a402f85e261fc00ac2f1006a0dcc171802f05a21f4c021825d002a0b5c20f803f265a0b0422588e131de261c19a88db00920614382928106890126171803506e6107c108802f05a21f4c01f801505ae010c12e932d0582259c06a9308806b00d41a2802f05a20b8c30587d30086097400a82d700ae0b0429998ef045a0cd423082f0806b0bc420f801505ae00bc168874b05c61f4c01a404380860b8c024860b06e600fc17840498092014e1fe80ac80930d14024801505ae0b8c02982c100af4cb417840538fa61fb4470836500de2622024c2e30fa6005416b928905e2107c89b8345265a0b0447083a713120a8402487a700a2014c16c8aeb0ace082a029c6c90d5e5a0cad44051841a107c1d9815108c5012677582f0802b0bc4171801503164a243ea841d084a0b4422d8035a5aa051c17180ef04160dcc03b85670b5e182c9914015a65a0b0420e8345041a0d94ada82d10092188c94480e905c6032c01a8015057101261a287c30415010e01782d0807f1834c2082b8807b65a400680ee805f56d41784019869a0e8c22e81bb052100560cb81f4801f16fc30b865a801b10cc21d8071000a0054006841f082a003cced979d012a0b7c84d400f883a005401f800d086601c400792e50389003e20f849e801b00bc00a801905be0af4038843b001a231401e881d001e3ea41b78ffc801f0b7c15e83251122003c1988f86807b005400c82e105be10ec01e804301ee102471b841f00a5010e21d801500320b7c038803d1d9e0b4c1708ed10f1a457a01ed375005e005400c82df057a003421d8071007a3ea486e811d2c164dfc4d9403d807a5b3c7cb403d864a003e449937b112221f405e800f136500be00a801905be0af4038843b001a23148528f9501ee07f4449937b017a583404c909726ea3f8a00cc41f08760064749841d002a0a5c01e8fe3020e0d8407580b3005e230a01ec43b00e2006485280431f2a00344628f108033107400a801915564b2c21d872a8033003401e8281051e01b400c841d0086005421d91bd1f6e5cdc8db804920120c9404c889326f65b2405f80572365012620e8015052e041c024403d80321074038843b001a231400a82970866001401e836101da0c9444a88d100a20eda01ec019083a010c038843b001a231401e881d1cba10cc21d800500a3107c20a8046807b0d7c00a800d08764dd401e83b706fa5d7c017841f01d500f646688d110fa22540ea92d91f2d006620e804300e2) (ReplayFast.packedGroup 6 0x1a7412d8766813f0074000808d85e6181420e811b06320834c768333040a102c184401d85fe0bcc18c808d0fa61f44184801d06450236179805f062e0c642078327009e1d0c98181bb13160f7422988bb0dca000430a945b00a1002607387e30012012a01dd26d0a090096012803a808b114c22e85f10bda0f640f683df03f5009604683e507c632ba003c0450c3a001c2e3883b089e027c14d8024813f001c022861d0b8e20ec227807501fe3baa03ac293004901160038b1d254e02bc05980b9000200dc02587dd00ea111c1fe8045013e60fc1f8409f89aa05ec2e484c509924d2c37b876903d26792022d2a7163a1f7453a8e3111b2443c1d983f106ee5454b2b849d2b560dec0c980c901ca145c022403789aa001c58e92a705e602f430280bf006e027c24384bf000e012c3ee8b1d05e64b5488780d7204a545412e80c1261e059204fc2f309aa001c58e92a7017a02fc01b81850c0a03343ae80b700961f7465894270992172496a88d9339240948d0831d04920d8c8e7825d043213dc060829f013e1d0c1e9881107ba262c4c3894511b60f2c21c40bfa54e2c74718967b196102f6c978e31077102e60008007163a02cc39d80d11ec2135455280b90a121554124851705d902e600380b301a2100456081c4816f62941f7844700024a6403a40b3a34e02be9418000806f03a40fc81ef2dce00dc65840a38c4a000204fcbf519b20e3203cc5fb07b5010e179833f05e60c64179862100860afc2f9800f800256d403c800f08e5022e22387e5066a02acc0282cc80f30004007861f0086186a015c14d0055013e03c80b6801f017c027803d009e022c0d9800f003e0184190871917d20b9402185f518d9022e000842d009e083cbd280e90c3a06440fb80fb02a222fc215404f801e0c840d9804f0002103c206820d0bea17ec6b298a918dd02260a581f6809f013c4f280890f6a003c19085fb0bea3592044c00f03660224241808b197d0226044808b864217ec0074089809e27940d9800f08de35bc98f89870dd232fc1b587b51aca62e4303404f809e1814306860b1aca4a14000404f801e1f4c40a898b128606cc241804f09220c84007836b003e101cabd85fb132252146b682332f2e1acc621809d3069013e007832103661f4c40a89871c2a17ec607400f803e003c0274061843620ec030400f8002003c107841f08022c3a007c00f13ca010c136860d00be06cc3e9825301120a0c299803d04c9022630e868a809f0c040458265011209b419080af014627943e9995f0b5e027c4c4825912264bb49978487009d028e04480a2815f182c000987f13c9022618085ed0641013e180995f131209b42b387d30c161f0c12a988f24a606cc1418365005e0d0c0448221009e1b1cbf88966814749e4136409f8f860c0430585ed0ace09b434f8365311e06ca045c7c907fa00f449e808b0d660dac4c887e5013e062c20e802b075a046c09c875d01464a9cced8a75016603a428040a3b34a000204fc7c901161acc3f283fd132200f404e83fd290a0dac5558eeb0001027624b94970b910256a40800081170c8401e80952eca08841f983010ada24fc0d9823301162cfc1418937081e496ccb8931f32be181412c84e113c9025601e830104a610c42b681b301160a0c19c840f223e25c43e987d104ba279498e825881170dac0c5841d04b20eb412e896325ee00044c498b932be279203dc73f088d01de38782af0556174a036c44506720f6202fd32d0001015ebaf8446808761040004031841a0002016c247065100ae96a841d017900a63dd8558802b07cc0004011852e08aa002c41f000300144158005007a004402f8005107600041ee821b00850006000821b0009000600a8011005a00ac3e38005143a0004002801f0e8620ec03687e10d1e197200ac01100022e942fa8bbe802300a4016802b000a000400f9279002a2dcc0518b8733720d944be868100210056002821b00ae1fdc002883b16c200541ee8042802b0004002801f0e3220ec1728015169100b62ba8004805700142ba8005007a00c40158001003e1c6402f802d00f601b403b407b80022edc5bd83db174e19942984077800a000400f883b00ee2e5c2ff8d1313c901de3a180010fa617d42b593c116ee087c5ce406d8c0a00a4000801f00da09d45d387d3139d01b6000801f0e8601dc5cb8b770fa615ac03693c080ef17d4000405f80022d942fa8b6680630014007c83b0436003a015c0050002007c41d803d043600a4c47802b00860f7420099b9087e25fc9e7893b00ae2d7c5a3803103ad015e002883b0436010c1ee8001003e1d0c93b98f90d1e0cea00ec6c7292d00161798005003900c6000978307122a8435c8bd0805b027c5df4005829e00042fd802d000a053c000803107c62cdcbb28245173900c68e680310f6a0012018c14f000200b400f871905ca1d0c0028031172e1e7c3dc8b4f2abe117a018c02d003e00143a1800107fa676c59b999b01a500b60a7800500020fac0e940058002053c2fe805f000a00c4016805700ee54fc5a686a70e32007a03bc005005a015c0a780010bf600c4a318b4f188a66d400f4057829e074c000402d829e00042fd800516ee47340a7805f006205041b280010bf61ef459b89b5150249cc01682d5169e061422f875700ad017e8e6814f0002))) (q (ReplayFast.packedGroup 6 0xbe10680ad059d00b6c54833306950086008832d03f607b40ff8365012d002e068800b011e024c010835500b6093401681450062426a016c73b01a210047d690d50a19002e0688401001600bc0168033038a048c0e040338e760344200821700e2009c7d6847b0a1900b6109802c805f002c01980d10802008406d825700e2016c016c13f0389002e0688401005e01c40e2835700165e1401094450e760e3497281450036024401680b124f216943f2803500c6592c2b085d4806b11e434484fd129500b639d80d106262a6cc74802c805f1cec06880211f5a010449280da804300f401084072eca469c054893d01a21cec04d8063005e47a484d81c3041208c2017c407015224f404d97650e760344026850d15aa1f240a1805b00fe0e4c999870f0e11008626f80a304f9006e179801a803b0bcc658401185e61882004c2f3057d0016002805f015e0122002c5eb001217d41798021000a007c38b87bf015e19d46eb8cdf0e860ff41b8893d046617fc00780111912103c5408c310656161439d80d1003a013413c802f0c06205c4c58943109619fa017c3fd1322083420f849708c500861798005003e1c5c057837d00421a9c2148dd680430bcc00f80012e4225fc4a1897d015e001401085f51bae322401782731b65008600f85f5015e00146448dd129022c1c618401d87fa014c89b8077001a4cca008c371083a518cc03400985e602bc1b68319000a19d40008073083e002419383fd334a44dc22383090022097419a87d30c1a0d24c7782fe80130bcc00085eb015e0db42b4831906ba0da400f80050f7e0d9400482ff011a520434f823d0646674c13998c706110026179837d0002107c2f58073003e0c643a180af06da001433a840f001210047b083351f6601bc034832325ca17cc0b591a12e460ecc00783770f9e09744a584fd25ea00fc45c802f0611002617982a50632103c1b2837d0782114c00483c68023014c9658370801300141b4802104790016002805f003e1c64004801106fa1ef400e845327aa25dc92d80350fee013c3e38047180a014420e811b2e521c4c2718b8126ae1814000820d032e63b401c40518f8e007c38c87bd27aa25fc49d93cf00be09a455083890d6608cc00087e50d260c54b314047809e00d4002801f0e3200443de800906fa017c00e845327aa25dc950925b12fa1d0c3f583650d4e011c5ef80d328920004039840d030a66ac2f58c830452657464886050d8e0f3c00a817b0139011e02787c7006a1fdc002801f0e3200443de800906fa017c00e845327aa25dc92d841d02365ca438984e3008e30ec33387d126ae049c1fb4047883a00d40088005003e1c643de837d00be007422993d512ee4a84a24800100e6011a027c035000a007c38c80110f7a00241be805f003a114c9ea897725421d0c6988b090d4e034ca248c8f000201cc2068047830a629a01ac005003e1c6400887bd00120df402f801d08a64f544bb92a124b625fc49d8743006a34c45848dcf06ca1a9c15180d32892631c647840d0bb236ec0dc812b1bd500d602f80471a4e000402f8009000a007c38c80110f7a0df400e845327aa25dc92d98c71a3a107c97e8a6506c6567c02880351701011e002801f0e3200443de800906fa017c00e845327aa25dc950925b0d4e011cc63800100e6107c0278bdf190651240ae855a809f0004b948333009d0146002801f0e3200443de800906fa017c00e845327aa25f433387d10fde17aa027c009000a007c38c80110f7a0df402f801d08a64f544bb925b318e0d94950897f0e8630a46de82a32892176409540478012001400f871900221a9c3de837d00be007422993d512ee4a8492d8c8918621074b9494491ba20004039818526ae1814035401d803a0004015c05d0e6a1b948848401041a107c30a846311b205443d6837706ea0fc468382d3014900760088005003e002438c805f1a621a9c04a8c8e8023000400e801f041a107c01587c907fa26141b8836b334a65b489b89910c2a01ec02392cb0132128c3f28ac100224a9c7188eca808f44dc1fe836b00f60dc4bb2805506920b841698dcf113e0bda015c41f041a0074004805f19ce32cc66f819730f6335c3e9802b0dca3d840288463008e0cd412e88d918aa63bc302841080570bcc00e8cdf032e107c106805f314e1232014c62909c230ca004c2f30012375c00ec1890009002617985eb00be34e40148ced06ca00143de801f0012007487e8c97188237bc38c87eb05ba5c842ac8185000225f4119987b006a3704c1c8df480530bcc00f8009003a43f4620805f1a7200141b885eb046600a200ec2f3001231046f7805f1a720014b94801d19da0ff41b8802b0bd608ccca087bb031d0076179801f1bde5ca46fa800500be34e40048c4105461c643f583652e4208bc4be81850bd608a4c71400985e637bc004805d192d0026179805f1a7200146f7976519da1b9400f87192efe0004039840d08c66724b3140059bda002400f8371049e0ff44c8836b0f92000400299a51dd6128c00387e480130bcc00e841d064e017c18b83650632013c3a187c72e52002408d83230fa2027c408898b130e4f3c4a2893b11b6011c11e84530e3a0a8c1e5800100e6061405986b300ae1bec04580131651015e3e387e52a26015c1e1910e81670bcc18c87d10e86) (q (ReplayFast.packedGroup 5 0x2bc0098001003614f4001827f068e1f4429f800f002a017ccd280170031000e0018001083e001a001c0012506006c29f800f0a7a00041068013001618a400a827f074600340018339002e092a006c00d0edd002e00d80130696657c4c489130fa611dc29f800f09aa14f431783db254a121c00e80210016092a010c0130746006c1a5995f131624ec3e982bd15421accc1a805f0031006e00280310001004e0098000802b03a43ae8423041a18a44e281f7133a122c0508026802700c40028013002a0cd400d85ef001d006e20f820d0062111c0748333290200142e5801b02a2020cbff85f1006d005620f80130236188c07483330062001430485cb0e8600541e9933f00b2262c007893b019a008401180250052020400d4029890e107c002860902a20ecc12e85ed261e080a012c0e9083e046c06680210046135445f8333290200c4106801d0a7a154c01b876b004e5ffc87b81430df9008e2a6849320cd0086087831c803703a445f86230666520420f820d088e61dc59483fd2b3e006c2a9854d00ca3e2a00dc4d50076419a009c031083e0834025801308022a947b083550052008424b846302a26724033849d0fba006a010c41f041a3d841aa8029066a00c40028017001e17dc1e98058802f107c1068f6106aa0fc40a8802b080224d47d9805a802700c4002805f002600542f681ec802b00c42f880048027083420f80310042111c19a80130c520014304805f0e86005420782a50a8e008c2f7898b130e245c45d88db06160c1cb5b825d075a44dc48683b306c6051c23f83cd004a061c3e9856b0b2216b42d887e51cda0a6c00b8fa0802b00c400285f10029008601880050c12017c2e583dd07fa17c42f681ed088a1d0c207847f252e078437583650ba2640414240158bda0cb2009c031000a18242e58021005e00c400983fd041a107c00a815102ae07d406f80e500960014019803d00721f7401a403d899200f2019c20d1e8600ca01ec031000a0834383854d234d00e6002805f004e4a7c15d899f0e0e02ecc18837f0a4213e40b0402f841a107c010801502a205740fa8031088e029c04c8fe1075a1724c134021841a107c0188021088e029c19a802f032606440028609009600e43ee87d9093a24d4661803d0a7a0fb408a97091dd243dc532807d0be20f4a01ec20d083e00c422389351986012c00280390c12017c2e584950be217b40558045073207ea01cc0b50e0d00860c28031000a08342e58013004200d6036830c80430ff4304805f010e17c42f680208067083438387dd134a40e41a08f6a8063107c1068061107618744fc868b015a01d448680850cb9) (ReplayFast.packedGroup 3 0x1f0002000c00380432506002432580050bda0042003c00100620014057848e800702bc009800300f2006a001c0af0036004c003834b32be262c49d87d308ee0eec1da800300020834317874300be107c1a6800b04961c743b2807d0d660cd419c861507460ff408d829133a6089c59480568017000420f801b0026001c1a5995f131624ec001820d0e8600ac7b08227066a1c5c3b5400780020834009874300be107c0ad815d317229941a698b706c6097400383a300161814044400b854a103c2a383431316061445d830f03dd001e000841f002608342c1802c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39918 : (runProg 6 (evenMask 217) (s39918,get4 s39918 0) p39918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h64 h78 h91 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39918 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3206,Z6951,(R u1 Z4 1)⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4174,(R Z7724 u92 92),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5106,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z5859,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩⟩,⟨⟨(R u68 Z164 68),Z3425,(R Z7136 u64 64),(R u68 Z164 68)⟩,⟨(R u4 Z978 4),Z4490,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),Z5277,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2598,Z6193,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z353 4),Z3649,(R Z7412 u92 92),(R u4 Z353 4)⟩,⟨Z1137,Z4679,Z1137,Z1137⟩,⟨Z1966,Z5523,Z1966,Z1966⟩,⟨(R u117 Z2742 117),Z6453,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3879,(R Z7517 u92 92),(R u68 Z590 68)⟩,⟨Z1299,(R Z4974 u15 15),Z1299,Z1299⟩,⟨Z2160,Z5707,Z2160,Z2160⟩,⟨Z2903,Z6719,Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3261,Z7014,(R u65 Z22 65)⟩,⟨Z811,Z4239,Z7760,Z811⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5153 u106 106),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u103 Z2438 103),(R Z5986 u92 92),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u1 Z188 1),Z3493,Z7199,(R u1 Z188 1)⟩,⟨(R u53 Z1027 53),(R Z4566 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z1808 103),Z5305,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2639,Z6258,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z415 65),Z3730,(R Z7435 u92 92),(R u65 Z415 65)⟩,⟨Z1167,Z4716,Z1167,Z1167⟩,⟨(R u103 Z2013 103),Z5555,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2759 53),(R Z6526 u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4050 u15 15),Z7576,(R u78 Z635 78)⟩,⟨Z1339,(R (R Z5017 u15 15) u106 106),Z1339,Z1339⟩,⟨Z2233,(R Z5772 u106 106),Z2233,Z2233⟩,⟨(R u121 Z2931 121),Z6784,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3319,Z7070,(R u4 (R u1 Z38 1) 4)⟩,⟨Z891,Z4292,(R Z7811 u64 64),Z891⟩,⟨(R u96 Z1647 96),Z5177,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u46 Z2469 46),Z6046,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z251,Z3547,Z7262,Z251⟩,⟨Z1088,Z4614,Z1088,Z1088⟩,⟨(R u68 Z1854 68),Z5357,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2690 u60 60),Z6326,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u78 Z472 78),Z3786,Z7459,(R u78 Z472 78)⟩,⟨Z1205,(R Z4916 u15 15),Z1205,Z1205⟩,⟨Z2046,Z5576,Z2046,Z2046⟩,⟨(R u53 Z2807 53),(R Z6568 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4091 u15 15),(R Z7640 u92 92),(R (R u78 Z702 78) u110 110)⟩,⟨Z1447,(R Z5036 u15 15),Z1447,Z1447⟩,⟨(R u124 Z2276 124),Z5801,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z2955 57),Z6845,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3376,Z7092,(R u4 Z144 4)⟩,⟨Z940,Z4400,Z940,Z940⟩,⟨Z1706,Z5227,Z1706,Z1706⟩,⟨(R Z2506 u110 110),(R Z6126 u92 92),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u103 Z317 103),Z3595,(R Z7331 u64 64),(R u103 Z317 103)⟩,⟨Z1115,Z4646,Z1115,Z1115⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5393,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u124 Z2710 124),Z6378,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z546,Z3828,Z7480,Z546⟩,⟨Z1231,(R Z4938 u15 15),Z1231,Z1231⟩,⟨Z2076,Z5678,Z2076,Z2076⟩,⟨Z2875,(R Z6652 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z745,(R Z4120 u15 15),Z7679,Z745⟩,⟨Z1507,Z5068,Z1507,Z1507⟩,⟨Z2336,Z5830,Z2336,Z2336⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),Z6914,(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3211,(R Z6970 u64 64),(R u1 Z9 1)⟩,⟨(R u78 Z785 78),Z4186,(R (R Z7731 u64 64) u92 92),(R u78 Z785 78)⟩,⟨(R u78 Z1545 78),Z5113,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2404,Z5868,Z2404,Z2404⟩⟩,⟨⟨(R u68 Z168 68),Z3441,Z7146,(R u68 Z168 68)⟩,⟨(R u4 Z986 4),Z4499,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1787 u39 39),Z5285,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2602,Z6210,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z367 68),Z3691,Z7421,(R u68 Z367 68)⟩,⟨Z1152,Z4693,Z1152,Z1152⟩,⟨Z1973,Z5530,Z1973,Z1973⟩,⟨(R u117 Z2747 117),Z6470,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3883,Z7523,(R (R Z620 u14 14) u15 15)⟩,⟨Z1310,(R (R Z4992 u15 15) u106 106),Z1310,Z1310⟩,⟨Z2198,(R Z5756 u106 106),Z2198,Z2198⟩,⟨Z2907,Z6734,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 (R u96 Z3297 96) 124),(R Z7026 u64 64),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4258,(R Z7768 u64 64),(R u65 Z845 65)⟩,⟨(R u91 Z1590 91),Z5158,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u103 Z2445 103),Z5998,(R u103 Z2445 103),(R u103 Z2445 103)⟩⟩,⟨⟨(R u65 Z206 65),Z3505,Z7205,(R u65 Z206 65)⟩,⟨(R u117 Z1053 117),(R Z4576 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1825 4),Z5312,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2660 u123 123),Z6282,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z424 65),Z3739,(R Z7442 u92 92),(R u65 Z424 65)⟩,⟨Z1176,Z4720,Z1176,Z1176⟩,⟨(R u103 Z2020 103),Z5561,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2780 117),Z6541,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4058 u15 15),(R (R Z7587 u64 64) u92 92),(R u78 Z680 78)⟩,⟨(R u91 Z1381 91),(R Z5022 u15 15),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2240 u123 123),(R Z5781 u106 106),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 Z2939 121),(R Z6792 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3331,Z7074,(R u68 (R u65 Z64 65) 68)⟩,⟨Z899,Z4306,Z7835,Z899⟩,⟨(R u96 (R Z1654 u92 92) 96),Z5186,(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨Z2487,Z6070,Z2487,Z2487⟩⟩,⟨⟨(R u78 Z263 78),Z3566,Z7275,(R u78 Z263 78)⟩,⟨Z1098,Z4624,Z1098,Z1098⟩,⟨(R u68 Z1862 68),(R Z5374 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2695,Z6340,Z2695,Z2695⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3795,Z7463,(R (R Z514 u15 15) u27 27)⟩,⟨(R u96 Z1210 96),(R Z4921 u15 15),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2055 u39 39),Z5586,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2819 53),(R Z6600 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z733,(R Z4096 u15 15),(R Z7651 u64 64),Z733⟩,⟨Z1471,(R Z5041 u15 15),Z1471,Z1471⟩,⟨(R Z2290 u106 106),Z5809,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6862 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3385,Z7108,(R u4 Z150 4)⟩,⟨(R u91 Z945 91),Z4416,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1726,(R Z5248 u106 106),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6142,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u103 Z327 103),Z3613,(R Z7361 u64 64),(R u103 Z327 103)⟩,⟨Z1119,Z4653,Z1119,Z1119⟩,⟨(R u46 Z1929 46),Z5399,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2725 53),(R Z6398 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3835,(R Z7487 u64 64),(R u4 Z555 4)⟩,⟨(R u57 Z1245 57),(R Z4945 u15 15),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),Z5685,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2882,Z6664,Z2882,Z2882⟩⟩,⟨⟨Z749,Z4134,(R Z7688 u92 92),Z749⟩,⟨(R (R Z1526 u14 14) u32 32),Z5076,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2346 u110 110),Z5837,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3105,Z6934,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3232 u64 64),(R Z6984 u92 92),(R u1 Z13 1)⟩,⟨(R u96 Z794 96),Z4206,Z7745,(R u96 Z794 96)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z5132,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2428,Z5954,Z2428,Z2428⟩⟩,⟨⟨(R u68 Z172 68),Z3469,(R Z7166 u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z999 68),Z4510,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1791 u39 39),Z5293,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2609,Z6226,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z377 68),Z3718,Z7425,(R u68 Z377 68)⟩,⟨Z1156,Z4703,Z1156,Z1156⟩,⟨(R u103 Z2004 103),(R Z5545 u106 106),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2751 117),(R Z6489 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3907,(R Z7530 u64 64),(R u78 Z626 78)⟩,⟨Z1320,(R Z4998 u15 15),Z1320,Z1320⟩,⟨Z2212,(R Z5762 u106 106),Z2212,Z2212⟩,⟨Z2911,Z6759,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 (R u96 Z3303 96) 124),(R Z7036 u64 64),(R u65 Z30 65)⟩,⟨Z859,(R Z4276 u106 106),Z7782,Z859⟩,⟨(R u91 Z1598 91),Z5165,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u46 Z2455 46),Z6018,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3531,Z7224,(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),(R Z4587 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1833 4),Z5332,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2665 u123 123),Z6302,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),Z3756,Z7448,(R u65 Z431 65)⟩,⟨Z1180,(R Z4905 u15 15),Z1180,Z1180⟩,⟨(R u103 Z2024 103),Z5566,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2784 117),Z6549,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4076 u15 15),Z7607,(R u78 Z686 78)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z5027 u15 15),(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨Z2249,(R Z5788 u106 106),Z2249,Z2249⟩,⟨(R u121 Z2943 121),Z6800,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3352,Z7080,(R u4 (R u1 Z90 1) 4)⟩,⟨Z908,Z4374,(R Z7852 u64 64),Z908⟩,⟨(R u96 (R Z1658 u92 92) 96),Z5196,(R u96 (R Z1658 u92 92) 96),(R u96 (R Z1658 u92 92) 96)⟩,⟨Z2498,Z6090,Z2498,Z2498⟩⟩,⟨⟨(R u78 Z274 78),Z3583,Z7284,(R u78 Z274 78)⟩,⟨Z1102,Z4630,Z1102,Z1102⟩,⟨Z1871,(R Z5380 u106 106),Z1871,Z1871⟩,⟨(R u124 Z2700 124),(R Z6348 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u91 Z525 91),Z3801,Z7468,(R u91 Z525 91)⟩,⟨(R u96 Z1216 96),(R Z4928 u15 15),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2059 103),(R Z5666 u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6618,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z737,(R Z4104 u15 15),Z7664,Z737⟩,⟨Z1490,(R Z5046 u15 15),Z1490,Z1490⟩,⟨(R u46 Z2304 46),Z5818,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u57 Z3010 57),Z6875,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3412,(R Z7122 u92 92),(R u4 Z156 4)⟩,⟨(R u91 Z954 91),(R Z4475 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1736,Z5253,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6162,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3635,Z7398,(R u4 Z339 4)⟩,⟨Z1124,Z4666,Z1124,Z1124⟩,⟨Z1937,Z5407,Z1937,Z1937⟩,⟨(R u53 Z2732 53),Z6422,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3861,Z7502,(R u4 Z563 4)⟩,⟨(R u121 Z1271 121),(R Z4950 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5691,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2891,Z6678,Z2891,Z2891⟩⟩,⟨⟨Z753,Z4154,(R Z7700 u92 92),Z753⟩,⟨(R u96 Z1530 96),Z5081,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u46 Z2351 46),Z5843,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6938,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3237,(R Z7000 u64 64),(R u1 Z17 1)⟩,⟨(R u78 Z799 78),Z4224,Z7751,(R u78 Z799 78)⟩,⟨(R u96 Z1582 96),(R Z5149 u106 106),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2434,Z5970,Z2434,Z2434⟩⟩,⟨⟨(R u1 Z176 1),Z3475,Z7190,(R u1 Z176 1)⟩,⟨(R u68 Z1012 68),(R Z4560 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1799,Z5298,Z1799,Z1799⟩,⟨Z2623,Z6242,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z389 1),Z3725,Z7431,(R u1 Z389 1)⟩,⟨Z1162,Z4707,Z1162,Z1162⟩,⟨(R u103 Z2009 103),(R Z5550 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2755 53),(R Z6494 u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3954,(R Z7545 u64 64),(R u78 Z631 78)⟩,⟨(R Z1335 u92 92),(R (R Z5013 u15 15) u106 106),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2222,(R Z5767 u106 106),Z2222,Z2222⟩,⟨(R u57 Z2922 57),Z6779,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 (R u96 Z3308 96) 124),Z7050,(R u65 Z34 65)⟩,⟨Z882,Z4287,Z7797,Z882⟩,⟨(R u96 Z1640 96),Z5172,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2461,Z6030,Z2461,Z2461⟩⟩,⟨⟨Z225,Z3539,(R Z7245 u92 92),Z225⟩,⟨(R u117 Z1069 117),Z4598,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1838 4),Z5338,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2672,Z6314,Z2672,Z2672⟩⟩,⟨⟨(R Z461 u14 14),Z3776,Z7454,(R Z461 u14 14)⟩,⟨Z1186,(R Z4912 u15 15),Z1186,Z1186⟩,⟨(R u103 Z2028 103),Z5571,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2788 117),Z6561,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4086 u15 15),Z7624,(R u78 Z695 78)⟩,⟨(R (R (R Z1417 u27 27) u32 32) u60 60),(R Z5031 u15 15),(R (R (R Z1417 u27 27) u32 32) u60 60),(R (R (R Z1417 u27 27) u32 32) u60 60)⟩,⟨(R Z2267 u60 60),Z5794,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z2951 57),Z6826,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3359,Z7086,(R u68 (R u65 Z116 65) 68)⟩,⟨Z915,Z4386,Z915,Z915⟩,⟨(R u65 Z1689 65),Z5206,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2502 u110 110),Z6110,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R Z304 u39 39),Z3589,(R Z7292 u64 64),(R Z304 u39 39)⟩,⟨Z1108,Z4641,Z1108,Z1108⟩,⟨(R u117 Z1905 117),Z5386,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2705,Z6361,Z2705,Z2705⟩⟩,⟨⟨Z532,Z3809,Z7474,Z532⟩,⟨(R u96 Z1223 96),(R Z4932 u15 15),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2065 103),(R Z5671 u106 106),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6630,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z741,(R Z4114 u15 15),(R Z7672 u64 64),Z741⟩,⟨Z1498,(R Z5052 u15 15),Z1498,Z1498⟩,⟨Z2313,Z5823,Z2313,Z2313⟩,⟨(R u124 Z3090 124),Z6893,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3418,Z7129,(R u68 Z160 68)⟩,⟨Z966,Z4482,Z966,Z966⟩,⟨Z1744,(R Z5270 u106 106),Z1744,Z1744⟩,⟨Z2580,Z6178,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z346 4),Z3642,Z7402,(R u4 Z346 4)⟩,⟨Z1128,Z4672,Z1128,Z1128⟩,⟨Z1954,Z5413,Z1954,Z1954⟩,⟨(R u117 Z2738 117),Z6442,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3874,(R Z7511 u64 64),(R u68 Z577 68)⟩,⟨(R u121 Z1279 121),(R Z4970 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2147 46),Z5700,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2898,(R Z6708 u64 64),Z2898,Z2898⟩⟩,⟨⟨Z757,Z4168,(R Z7713 u92 92),Z757⟩,⟨(R u78 Z1536 78),Z5086,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u46 Z2359 46),Z5849,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6943,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3207 u110 110),Z6954,(R u1 Z5 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4175,(R Z7725 u92 92),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1541 96),Z5107,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u46 (R Z2371 u14 14) 46),Z5862,(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩⟩,⟨⟨(R u68 Z165 68),Z3427,Z7140,(R u68 Z165 68)⟩,⟨(R u4 Z980 4),Z4491,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),Z5278,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2599,Z6194,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z361 68),Z3651,Z7414,(R u68 Z361 68)⟩,⟨Z1146,Z4686,Z1146,Z1146⟩,⟨Z1969,Z5524,Z1969,Z1969⟩,⟨(R u117 Z2743 117),Z6454,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z595 u92 92),Z3880,(R Z7520 u92 92),(R Z595 u92 92)⟩,⟨Z1300,(R Z4975 u15 15),Z1300,Z1300⟩,⟨Z2189,(R Z5753 u106 106),Z2189,Z2189⟩,⟨Z2904,Z6721,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3263 u123 123),(R Z7015 u64 64),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z4246,(R Z7762 u64 64),(R u1 Z814 1)⟩,⟨(R u96 Z1587 96),(R Z5155 u106 106),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2440,Z5989,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z192 1),Z3495,Z7200,(R u1 Z192 1)⟩,⟨(R u53 Z1032 53),(R Z4569 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1815,Z5306,Z1815,Z1815⟩,⟨Z2646,Z6262,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z418 65),Z3732,(R Z7436 u92 92),(R u65 Z418 65)⟩,⟨Z1169,Z4717,Z1169,Z1169⟩,⟨(R u103 Z2014 103),Z5557,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2760 53),(R (R Z6532 u64 64) u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z641,(R Z4052 u15 15),(R Z7577 u64 64),Z641⟩,⟨(R Z1340 u92 92),(R (R Z5019 u15 15) u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2236 u123 123),(R Z5773 u106 106),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 Z2932 121),Z6786,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3323,(R Z7071 u92 92),(R u4 (R u1 Z39 1) 4)⟩,⟨Z892,Z4293,(R Z7816 u64 64),Z892⟩,⟨(R u96 Z1648 96),Z5181,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2472,Z6054,Z2472,Z2472⟩⟩,⟨⟨(R Z254 u14 14),Z3548,(R Z7264 u64 64),(R Z254 u14 14)⟩,⟨Z1090,Z4615,Z1090,Z1090⟩,⟨(R u68 Z1857 68),Z5358,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2691 u60 60),Z6328,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u78 Z478 78),Z3787,(R Z7460 u64 64),(R u78 Z478 78)⟩,⟨(R Z1207 u32 32),(R Z4917 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2047,Z5579,Z2047,Z2047⟩,⟨(R u53 Z2808 53),Z6580,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4092 u15 15),(R Z7641 u92 92),(R (R u78 Z703 78) u110 110)⟩,⟨Z1450,(R Z5037 u15 15),Z1450,Z1450⟩,⟨(R u124 Z2278 124),Z5802,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z2956 57),(R Z6847 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3380,(R Z7094 u64 64),(R u4 Z145 4)⟩,⟨(R Z941 u27 27),Z4406,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1712,Z5228,Z1712,Z1712⟩,⟨Z2507,Z6129,Z2507,Z2507⟩⟩,⟨⟨Z321,Z3596,(R Z7342 u64 64),Z321⟩,⟨Z1116,Z4648,Z1116,Z1116⟩,⟨(R u117 Z1914 117),Z5395,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2715,Z6382,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z548 4),Z3829,Z7481,(R u4 Z548 4)⟩,⟨Z1235,(R Z4940 u15 15),Z1235,Z1235⟩,⟨Z2082,Z5679,Z2082,Z2082⟩,⟨Z2878,Z6654,Z2878,Z2878⟩⟩,⟨⟨Z746,Z4122,(R Z7681 u64 64),Z746⟩,⟨Z1509,Z5069,Z1509,Z1509⟩,⟨(R Z2342 u110 110),Z5831,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 (R (R Z3101 u92 92) u123 123) 124),(R Z6916 u64 64),(R u124 (R (R Z3101 u92 92) u123 123) 124),(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3229,Z6976,(R u1 Z10 1)⟩,⟨(R u78 Z786 78),Z4187,(R (R Z7732 u64 64) u92 92),(R u78 Z786 78)⟩,⟨(R u78 Z1546 78),Z5114,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2407,Z5871,Z2407,Z2407⟩⟩,⟨⟨(R u68 Z169 68),Z3443,(R Z7151 u64 64),(R u68 Z169 68)⟩,⟨(R u4 Z987 4),Z4505,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1788 u39 39),Z5288,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2606,Z6214,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z371 68),Z3692,(R Z7422 u64 64),(R u68 Z371 68)⟩,⟨Z1153,Z4695,Z1153,Z1153⟩,⟨(R Z1974 u110 110),Z5531,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2748 117),Z6474,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3884,Z7525,(R (R Z621 u14 14) u15 15)⟩,⟨Z1313,(R Z4993 u15 15),Z1313,Z1313⟩,⟨Z2200,(R Z5757 u106 106),Z2200,Z2200⟩,⟨Z2908,Z6736,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z3300 96),Z7028,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4266,Z7771,(R u65 Z849 65)⟩,⟨(R u91 Z1591 91),Z5160,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u103 Z2447 103),Z6002,(R u103 Z2447 103),(R u103 Z2447 103)⟩⟩,⟨⟨(R u65 Z207 65),Z3506,Z7212,(R u65 Z207 65)⟩,⟨(R u117 Z1056 117),(R Z4582 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),Z5328,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2661 u123 123),Z6286,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z427 65),Z3749,(R (R Z7443 u64 64) u92 92),(R u65 Z427 65)⟩,⟨Z1177,Z4730,Z1177,Z1177⟩,⟨(R u103 Z2021 103),Z5562,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2781 117),Z6542,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4066 u15 15),Z7592,(R u78 Z681 78)⟩,⟨(R u91 Z1384 91),(R Z5023 u15 15),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2241 u123 123),(R Z5782 u106 106),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 Z2940 121),Z6794,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3337,Z7076,(R u68 (R u65 Z65 65) 68)⟩,⟨Z901,Z4308,(R Z7836 u64 64),Z901⟩,⟨(R u96 (R Z1655 u92 92) 96),Z5188,(R u96 (R Z1655 u92 92) 96),(R u96 (R Z1655 u92 92) 96)⟩,⟨Z2488,Z6074,Z2488,Z2488⟩⟩,⟨⟨Z264,Z3568,(R Z7277 u64 64),Z264⟩,⟨Z1099,Z4626,Z1099,Z1099⟩,⟨(R u68 Z1863 68),(R Z5375 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2697 124),Z6342,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z515 u15 15),Z3797,Z7465,(R Z515 u15 15)⟩,⟨Z1211,(R Z4923 u15 15),Z1211,Z1211⟩,⟨Z2056,(R Z5663 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2821 53),Z6602,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z734,(R Z4098 u15 15),(R Z7659 u64 64),Z734⟩,⟨Z1472,(R Z5042 u15 15),Z1472,Z1472⟩,⟨Z2295,Z5812,Z2295,Z2295⟩,⟨(R u121 Z2977 121),(R Z6868 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3386,(R Z7117 u64 64),(R u4 Z152 4)⟩,⟨(R u91 Z948 91),Z4418,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1729,Z5249,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6146,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z328,Z3620,(R Z7369 u64 64),Z328⟩,⟨Z1121,Z4654,Z1121,Z1121⟩,⟨Z1931,Z5401,Z1931,Z1931⟩,⟨(R u53 Z2726 53),(R Z6400 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3837,(R Z7488 u64 64),(R u4 Z557 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4946 u15 15),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2095 57),Z5686,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2883 u64 64),Z6666,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z750,Z4142,(R Z7691 u92 92),Z750⟩,⟨(R u96 Z1527 96),(R Z5078 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2347,Z5838,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6935 u92 92),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3233 u64 64),(R (R Z6991 u64 64) u92 92),(R u1 Z14 1)⟩,⟨(R u96 (R u78 Z796 78) 96),Z4208,Z7746,(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5134,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u103 Z2429 103),Z5958,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R u68 Z173 68),Z3470,(R Z7171 u64 64),(R u68 Z173 68)⟩,⟨(R u68 Z1002 68),Z4512,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1792 103),Z5294,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2610,(R Z6232 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z378 68),Z3719,Z7426,(R u68 Z378 68)⟩,⟨Z1158,Z4704,Z1158,Z1158⟩,⟨(R u103 Z2005 103),(R Z5546 u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2752 117),(R Z6490 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3910,Z7534,(R u78 Z627 78)⟩,⟨Z1322,(R Z5000 u15 15),Z1322,Z1322⟩,⟨Z2216,(R Z5763 u106 106),Z2216,Z2216⟩,⟨(R u57 Z2914 57),Z6761,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z3305 96),Z7038,(R u65 Z31 65)⟩,⟨Z864,Z4278,(R Z7786 u64 64),Z864⟩,⟨(R u96 Z1634 96),Z5166,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u46 Z2456 46),Z6022,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u65 Z214 65),Z3534,(R Z7226 u64 64),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),(R Z4588 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1834 4),Z5333,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,(R Z6306 u92 92),Z2666,Z2666⟩⟩,⟨⟨Z436,Z3757,Z7450,Z436⟩,⟨Z1181,(R Z4907 u15 15),Z1181,Z1181⟩,⟨(R u103 Z2025 103),Z5567,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2785 117),Z6550,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4082 u15 15) u106 106),(R Z7611 u64 64),(R u78 Z689 78)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z5028 u15 15),(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2253,Z5789,Z2253,Z2253⟩,⟨(R u121 Z2944 121),Z6803,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3353,(R Z7081 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z911,Z4376,Z911,Z911⟩,⟨Z1659,Z5199,Z1659,Z1659⟩,⟨Z2499,Z6094,Z2499,Z2499⟩⟩,⟨⟨Z277,Z3585,(R Z7286 u64 64),Z277⟩,⟨Z1103,Z4632,Z1103,Z1103⟩,⟨(R u53 Z1879 53),(R Z5381 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2701 124),Z6350,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z526,Z3803,Z7471,Z526⟩,⟨(R u96 Z1217 96),(R Z4929 u15 15),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2060 103),(R Z5667 u106 106),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2836 117),Z6622,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z738,(R Z4106 u15 15),Z7665,Z738⟩,⟨Z1495,(R Z5047 u15 15),Z1495,Z1495⟩,⟨Z2306,Z5819,Z2306,Z2306⟩,⟨(R u57 Z3011 57),(R Z6882 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3413,(R Z7123 u92 92),(R u4 Z157 4)⟩,⟨Z956,(R Z4476 u106 106),Z956,Z956⟩,⟨Z1737,Z5256,Z1737,Z1737⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6168 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3637,Z7399,(R u4 Z340 4)⟩,⟨Z1125,Z4667,Z1125,Z1125⟩,⟨(R u46 Z1939 46),Z5408,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2735 53),Z6426,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3866,Z7503,(R u4 Z564 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4951 u15 15),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2126 121),Z5692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2892,Z6680,Z2892,Z2892⟩⟩,⟨⟨Z754,Z4162,(R (R Z7704 u64 64) u92 92),Z754⟩,⟨(R u78 Z1532 78),Z5082,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u46 Z2353 46),Z5845,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6939,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3258 u123 123),Z7004,(R u1 Z18 1)⟩,⟨(R u96 (R u78 Z800 78) 96),Z4230,(R Z7753 u64 64),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1583 96),(R Z5150 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u103 Z2435 103),Z5974,(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u1 Z180 1),Z3488,(R Z7191 u92 92),(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),(R Z4562 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z1802 103),Z5299,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2634,Z6246,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z392 1),Z3726,Z7432,(R u1 Z392 1)⟩,⟨Z1163,Z4713,Z1163,Z1163⟩,⟨(R u103 Z2010 103),Z5551,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2756 53),(R Z6502 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3959,(R Z7560 u64 64),(R u78 Z632 78)⟩,⟨(R Z1336 u92 92),(R (R Z5014 u15 15) u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2224,(R Z5768 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2926 57),Z6781,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨Z35,(R u124 (R u96 Z3309 96) 124),(R Z7052 u64 64),Z35⟩,⟨Z885,Z4288,Z7801,Z885⟩,⟨(R u96 Z1641 96),Z5173,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2463,Z6034,Z2463,Z2463⟩⟩,⟨⟨Z228,Z3540,(R (R Z7247 u64 64) u92 92),Z228⟩,⟨Z1070,Z4602,Z1070,Z1070⟩,⟨(R u68 Z1848 68),Z5339,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2673,Z6316,Z2673,Z2673⟩⟩,⟨⟨(R Z462 u14 14),Z3778,Z7455,(R Z462 u14 14)⟩,⟨Z1195,(R Z4913 u15 15),Z1195,Z1195⟩,⟨(R u103 Z2029 103),Z5572,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2789 117),Z6562,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4088 u15 15),Z7625,(R u78 Z699 78)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5032 u15 15),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2268 u60 60),Z5796,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z2952 57),(R Z6828 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3372,Z7087,(R u68 (R u65 Z117 65) 68)⟩,⟨Z916,Z4392,Z916,Z916⟩,⟨(R u65 Z1692 65),Z5207,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2503 u110 110),Z6114,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3591,Z7298,(R (R Z306 u15 15) u39 39)⟩,⟨Z1110,Z4642,Z1110,Z1110⟩,⟨(R u117 Z1907 117),Z5388,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 Z2706 124),Z6362,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u91 Z535 91),Z3823,Z7476,(R u91 Z535 91)⟩,⟨Z1224,(R Z4933 u15 15),Z1224,Z1224⟩,⟨(R u103 Z2066 103),Z5673,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2847 117),Z6634,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z742,(R Z4115 u15 15),Z7673,Z742⟩,⟨Z1499,(R Z5053 u15 15),Z1499,Z1499⟩,⟨Z2321,Z5826,Z2321,Z2321⟩,⟨(R u124 Z3092 124),(R Z6900 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3420,Z7131,(R u68 Z161 68)⟩,⟨Z970,Z4484,Z970,Z970⟩,⟨Z1750,(R Z5273 u106 106),Z1750,Z1750⟩,⟨Z2581,Z6182,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z347 4),Z3644,Z7408,(R u4 Z347 4)⟩,⟨Z1129,Z4673,Z1129,Z1129⟩,⟨Z1957,Z5414,Z1957,Z1957⟩,⟨(R u117 Z2739 117),(R Z6445 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3875,(R Z7512 u92 92),(R u68 Z581 68)⟩,⟨(R u121 Z1280 121),(R Z4971 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2149 46),Z5701,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2900,(R Z6710 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z758,Z4169,(R (R Z7717 u64 64) u92 92),Z758⟩,⟨(R u96 Z1537 96),Z5087,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u46 Z2360 46),Z5852,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3158,Z6944,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3208 u110 110),(R Z6958 u64 64),(R u1 Z7 1)⟩,⟨(R (R Z783 u15 15) u32 32),Z4182,(R (R Z7726 u64 64) u92 92),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5108,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2401,Z5864,Z2401,Z2401⟩⟩,⟨⟨(R u68 Z166 68),Z3428,(R Z7144 u64 64),(R u68 Z166 68)⟩,⟨(R u4 Z982 4),Z4493,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),Z5281,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2600,Z6202,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z365 68),Z3689,Z7417,(R u68 Z365 68)⟩,⟨Z1150,Z4688,Z1150,Z1150⟩,⟨(R Z1971 u110 110),Z5525,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2744 117),Z6462,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z599,Z3881,(R (R Z7521 u64 64) u92 92),Z599⟩,⟨Z1302,(R Z4977 u15 15),Z1302,Z1302⟩,⟨Z2194,(R Z5754 u106 106),Z2194,Z2194⟩,⟨Z2905,Z6726,Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u96 Z3294 96),Z7020,(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z4248,Z7766,(R u65 Z840 65)⟩,⟨(R u96 Z1588 96),(R Z5156 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u103 Z2442 103),Z5990,(R u103 Z2442 103),(R u103 Z2442 103)⟩⟩,⟨⟨(R u1 Z193 1),Z3498,(R Z7201 u64 64),(R u1 Z193 1)⟩,⟨(R u53 Z1038 53),(R Z4570 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,Z5308,Z1818,Z1818⟩,⟨Z2649,Z6266,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z421 65),Z3733,(R Z7437 u92 92),(R u65 Z421 65)⟩,⟨Z1172,Z4718,Z1172,Z1172⟩,⟨(R u103 Z2016 103),Z5558,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2761 53),Z6537,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z651,(R Z4054 u15 15),(R Z7583 u92 92),Z651⟩,⟨(R u91 Z1378 91),(R (R Z5020 u15 15) u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2238 u123 123),(R Z5777 u106 106),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 Z2933 121),Z6788,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3325,Z7072,(R u68 (R u65 Z62 65) 68)⟩,⟨Z895,Z4295,(R Z7831 u64 64),Z895⟩,⟨(R u96 Z1652 96),Z5182,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2485,Z6061,Z2485,Z2485⟩⟩,⟨⟨Z257,Z3550,Z7269,Z257⟩,⟨Z1093,Z4618,Z1093,Z1093⟩,⟨(R u68 Z1859 68),Z5361,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,Z6330,Z2693,Z2693⟩⟩,⟨⟨(R Z490 u106 106),Z3789,Z7461,(R Z490 u106 106)⟩,⟨(R Z1208 u32 32),(R Z4919 u15 15),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2052 u39 39),Z5582,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2810 53),Z6592,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4094 u15 15),(R (R Z7642 u64 64) u92 92),(R (R u78 Z704 78) u110 110)⟩,⟨Z1459,(R Z5038 u15 15),Z1459,Z1459⟩,⟨(R u124 Z2285 124),Z5805,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6851,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3382,(R Z7106 u64 64),(R u4 Z146 4)⟩,⟨(R Z942 u27 27),Z4407,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1720,Z5231,Z1720,Z1720⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6130,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u103 Z322 103),Z3601,(R (R Z7352 u64 64) u92 92),(R u103 Z322 103)⟩,⟨Z1117,Z4650,Z1117,Z1117⟩,⟨(R u117 Z1917 117),Z5396,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2721 53),Z6390,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3830,(R Z7482 u64 64),(R u4 Z551 4)⟩,⟨(R u57 Z1242 57),(R (R Z4942 u15 15) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z5680,Z2083,Z2083⟩,⟨(R Z2880 u64 64),Z6656,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z747,Z4126,(R Z7686 u64 64),Z747⟩,⟨Z1518,Z5071,Z1518,Z1518⟩,⟨(R Z2344 u110 110),Z5833,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R Z6931 u64 64),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3230,Z6977,(R u1 Z11 1)⟩,⟨(R u96 (R u78 Z787 78) 96),Z4190,(R Z7740 u64 64),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1553,(R Z5128 u106 106),Z1553,Z1553⟩,⟨Z2413,Z5914,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z170 68),Z3445,(R Z7162 u64 64),(R u68 Z170 68)⟩,⟨(R u4 Z989 4),Z4506,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,Z5290,Z1789,Z1789⟩,⟨Z2607,Z6222,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z372 68),Z3696,(R Z7423 u92 92),(R u68 Z372 68)⟩,⟨Z1154,Z4701,Z1154,Z1154⟩,⟨(R Z1975 u110 110),(R Z5543 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2749 117),Z6482,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3885,Z7526,(R (R Z622 u14 14) u15 15)⟩,⟨Z1314,(R Z4994 u15 15),Z1314,Z1314⟩,⟨Z2207,(R Z5759 u106 106),Z2207,Z2207⟩,⟨Z2909,(R Z6747 u64 64),Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3301 124),(R Z7030 u64 64),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4274 u106 106),(R Z7775 u64 64),(R u65 Z851 65)⟩,⟨(R u91 Z1596 91),Z5163,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2450,Z6006,Z2450,Z2450⟩⟩,⟨⟨(R u65 Z208 65),Z3527,(R Z7214 u64 64),(R u65 Z208 65)⟩,⟨(R u117 Z1058 117),(R Z4584 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),(R Z5330 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2662,Z6294,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z428 65),Z3750,Z7444,(R u65 Z428 65)⟩,⟨Z1178,Z4732,Z1178,Z1178⟩,⟨(R u103 Z2022 103),Z5564,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2782 117),Z6545,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4068 u15 15),(R Z7596 u64 64),(R u78 Z683 78)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z5024 u15 15),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z2242,(R Z5784 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2941 121),Z6796,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z7077,Z88⟩,⟨Z903,Z4310,(R Z7841 u64 64),Z903⟩,⟨(R u96 Z1656 96),Z5189,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2489,Z6078,Z2489,Z2489⟩⟩,⟨⟨(R u78 Z268 78),Z3581,Z7280,(R u78 Z268 78)⟩,⟨Z1100,Z4628,Z1100,Z1100⟩,⟨(R u68 Z1864 68),(R Z5376 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2698,(R Z6345 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3799,Z7466,(R (R Z518 u15 15) u27 27)⟩,⟨Z1212,(R Z4925 u15 15),Z1212,Z1212⟩,⟨(R u103 Z2057 103),(R Z5664 u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2833 117),Z6606,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z735,(R Z4100 u15 15),Z7660,Z735⟩,⟨Z1473,(R Z5043 u15 15),Z1473,Z1473⟩,⟨(R u46 Z2297 46),Z5816,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z2979 121),Z6869,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3388,(R Z7119 u92 92),(R u4 Z153 4)⟩,⟨Z950,Z4419,Z950,Z950⟩,⟨Z1734,Z5250,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6150,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z334,Z3632,Z7389,Z334⟩,⟨Z1122,Z4660,Z1122,Z1122⟩,⟨(R u46 Z1933 46),Z5402,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2728 53),Z6409,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3839,(R Z7500 u64 64),(R u4 Z560 4)⟩,⟨(R u121 Z1268 121),(R Z4947 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z5687,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2884 u64 64),(R Z6670 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z751,Z4143,(R Z7694 u92 92),Z751⟩,⟨(R u96 Z1528 96),Z5079,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u46 Z2349 46),Z5841,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6936,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3234 u64 64),Z6993,(R u1 Z15 1)⟩,⟨(R u78 Z797 78),(R Z4214 u106 106),(R Z7747 u64 64),(R u78 Z797 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5136,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2431,Z5962,Z2431,Z2431⟩⟩,⟨⟨(R u68 Z174 68),Z3471,(R Z7172 u64 64),(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),(R Z4554 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z1796 103),Z5296,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2611,Z6234,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z379 68),Z3721,Z7428,(R u68 Z379 68)⟩,⟨Z1160,Z4705,Z1160,Z1160⟩,⟨(R u103 Z2007 103),(R Z5547 u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2753,(R Z6492 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z628 78),Z3911,(R Z7538 u64 64),(R u78 Z628 78)⟩,⟨Z1331,(R Z5001 u15 15),Z1331,Z1331⟩,⟨Z2219,(R Z5764 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2918 57),(R Z6763 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z3306 96),Z7040,(R u65 Z32 65)⟩,⟨Z869,Z4282,Z7788,Z869⟩,⟨(R u96 Z1635 96),Z5170,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u46 Z2458 46),(R Z6026 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u65 Z218 65),Z3536,Z7235,(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),Z4590,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1836 4),Z5334,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,Z6309,Z2667,Z2667⟩⟩,⟨⟨Z440,Z3763,(R Z7452 u64 64),Z440⟩,⟨Z1182,(R Z4909 u15 15),Z1182,Z1182⟩,⟨(R u103 Z2026 103),Z5568,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2786 117),Z6557,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4083 u15 15) u106 106),(R Z7617 u64 64),(R u78 Z690 78)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5029 u15 15),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2264,Z5790,Z2264,Z2264⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z6805 u64 64),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3355,Z7083,(R u4 (R u1 Z92 1) 4)⟩,⟨Z913,(R Z4382 u106 106),Z913,Z913⟩,⟨(R u1 Z1663 1),Z5201,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2500,(R Z6100 u64 64),Z2500,Z2500⟩⟩,⟨⟨Z281,Z3586,Z7290,Z281⟩,⟨Z1104,Z4634,Z1104,Z1104⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5382,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u124 Z2703 124),Z6354,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u91 Z529 91),Z3805,Z7472,(R u91 Z529 91)⟩,⟨(R u96 Z1219 96),(R Z4930 u15 15),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2061 103),(R Z5668 u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6626 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z739,(R Z4108 u15 15),(R Z7666 u64 64),Z739⟩,⟨Z1496,(R Z5049 u15 15),Z1496,Z1496⟩,⟨Z2308,Z5821,Z2308,Z2308⟩,⟨(R u57 Z3013 57),(R Z6883 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3415,(R (R Z7127 u64 64) u92 92),(R u4 Z158 4)⟩,⟨(R u91 Z958 91),Z4478,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1738,Z5257,Z1738,Z1738⟩,⟨Z2560,Z6170,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z341 4),Z3639,(R Z7400 u92 92),(R u4 Z341 4)⟩,⟨Z1126,Z4668,Z1126,Z1126⟩,⟨(R u46 Z1942 46),Z5410,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2736 53),Z6430,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3868,Z7509,(R u4 Z566 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4967 u15 15),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2128 121),Z5696,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2895,Z6682,Z2895,Z2895⟩⟩,⟨⟨Z755,Z4166,(R Z7707 u92 92),Z755⟩,⟨(R u78 Z1534 78),Z5083,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u46 Z2354 46),Z5846,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6940,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3259 u123 123),(R Z7008 u64 64),(R u65 Z20 65)⟩,⟨(R u96 Z803 96),Z4233,Z7754,(R u96 Z803 96)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5151 u106 106),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u103 Z2436 103),Z5978,(R u103 Z2436 103),(R u103 Z2436 103)⟩⟩,⟨⟨(R u1 Z182 1),Z3489,Z7193,(R u1 Z182 1)⟩,⟨(R Z1018 u92 92),(R Z4563 u106 106),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u103 Z1803 103),Z5301,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2635,Z6253,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z398 1),Z3727,(R Z7433 u64 64),(R u1 Z398 1)⟩,⟨Z1165,Z4714,Z1165,Z1165⟩,⟨(R u103 Z2011 103),Z5552,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2757 53),(R Z6510 u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3967,(R Z7565 u64 64),(R u78 Z633 78)⟩,⟨(R Z1337 u92 92),(R (R Z5015 u15 15) u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2228,(R Z5769 u106 106),Z2228,Z2228⟩,⟨(R u57 Z2927 57),(R Z6782 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u96 Z3310 96),(R Z7067 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z887,Z4290,(R Z7807 u64 64),Z887⟩,⟨(R u96 Z1642 96),Z5174,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u46 Z2465 46),Z6038,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R Z249 u14 14),Z3545,Z7254,(R Z249 u14 14)⟩,⟨Z1076,Z4607,Z1076,Z1076⟩,⟨(R u68 Z1851 68),(R Z5353 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2678,Z6318,Z2678,Z2678⟩⟩,⟨⟨(R Z466 u14 14),Z3780,Z7456,(R Z466 u14 14)⟩,⟨Z1198,(R Z4914 u15 15),Z1198,Z1198⟩,⟨Z2030,Z5573,Z2030,Z2030⟩,⟨Z2805,(R Z6565 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4089 u15 15),(R Z7632 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z5034 u15 15),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2273,Z5797,Z2273,Z2273⟩,⟨(R u57 Z2953 57),(R (R Z6838 u64 64) u92 92),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3373,Z7089,(R u68 (R u65 Z118 65) 68)⟩,⟨Z917,Z4396,Z917,Z917⟩,⟨(R u65 Z1694 65),(R Z5225 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u110 110),Z6118,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u103 Z311 103),Z3593,(R Z7306 u64 64),(R u103 Z311 103)⟩,⟨Z1113,Z4643,Z1113,Z1113⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5389,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u124 Z2707 124),Z6370,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u91 Z538 91),Z3826,Z7477,(R u91 Z538 91)⟩,⟨(R u96 Z1226 96),(R Z4935 u15 15),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2070,Z5675,Z2070,Z2070⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6642,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z743,(R Z4116 u15 15),Z7675,Z743⟩,⟨Z1500,(R Z5056 u15 15),Z1500,Z1500⟩,⟨Z2332,Z5827,Z2332,Z2332⟩,⟨(R u124 Z3095 124),Z6902,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3422,Z7132,(R u68 Z162 68)⟩,⟨(R u4 Z973 4),Z4486,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),(R Z5275 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,Z6186,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z351 4),Z3645,Z7409,(R u4 Z351 4)⟩,⟨Z1132,Z4674,Z1132,Z1132⟩,⟨Z1962,Z5417,Z1962,Z1962⟩,⟨(R u117 Z2740 117),(R Z6448 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3876,(R Z7513 u92 92),(R u68 Z583 68)⟩,⟨Z1288,(R Z4972 u15 15),Z1288,Z1288⟩,⟨Z2151,Z5703,Z2151,Z2151⟩,⟨Z2901,Z6716,Z2901,Z2901⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4170,(R Z7720 u92 92),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5103,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u46 Z2362 46),Z5855,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3180 u64 64),(R Z6945 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3209 u110 110),Z6964,(R u1 Z8 1)⟩,⟨(R (R Z784 u14 14) u32 32),Z4184,(R Z7730 u92 92),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1543 78),Z5111,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2402,Z5865,Z2402,Z2402⟩⟩,⟨⟨(R u68 Z167 68),Z3430,Z7145,(R u68 Z167 68)⟩,⟨(R u4 Z984 4),Z4498,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,Z5283,Z1765,Z1765⟩,⟨Z2601,Z6206,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z366 68),Z3690,Z7420,(R u68 Z366 68)⟩,⟨Z1151,Z4690,Z1151,Z1151⟩,⟨(R Z1972 u110 110),Z5527,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2745 117),Z6466,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z619,Z3882,Z7522,Z619⟩,⟨Z1305,(R Z4978 u15 15),Z1305,Z1305⟩,⟨Z2196,(R Z5755 u106 106),Z2196,Z2196⟩,⟨Z2906,(R Z6730 u64 64),Z2906,Z2906⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u124 Z3295 124),(R Z7021 u64 64),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4250,(R Z7767 u64 64),(R u65 Z843 65)⟩,⟨(R u96 Z1589 96),Z5157,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u103 Z2444 103),Z5994,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u65 Z202 65),Z3500,Z7202,(R u65 Z202 65)⟩,⟨(R u53 Z1039 53),(R Z4574 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1822 4),Z5309,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,Z6270,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z3735,(R Z7441 u92 92),(R u65 Z422 65)⟩,⟨Z1175,Z4719,Z1175,Z1175⟩,⟨(R u103 Z2018 103),Z5559,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2762 53),Z6538,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4056 u15 15),(R Z7586 u92 92),(R u78 Z679 78)⟩,⟨(R u91 Z1379 91),(R Z5021 u15 15),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2239 u123 123),(R Z5778 u106 106),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2934 121),Z6790,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3327,Z7073,(R u68 (R u65 Z63 65) 68)⟩,⟨Z897,Z4298,Z7834,Z897⟩,⟨(R u96 (R Z1653 u92 92) 96),Z5185,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2486,Z6062,Z2486,Z2486⟩⟩,⟨⟨(R u78 Z262 78),Z3563,Z7270,(R u78 Z262 78)⟩,⟨Z1097,Z4622,Z1097,Z1097⟩,⟨(R u68 Z1860 68),Z5362,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2694 124),Z6338,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z493,Z3793,Z7462,Z493⟩,⟨Z1209,(R Z4920 u15 15),Z1209,Z1209⟩,⟨(R Z2053 u39 39),Z5583,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2817 53),Z6594,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z732,(R Z4095 u15 15),Z7649,Z732⟩,⟨Z1469,(R Z5040 u15 15),Z1469,Z1469⟩,⟨(R u124 Z2287 124),Z5806,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6855 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3384,(R Z7107 u92 92),(R u4 Z147 4)⟩,⟨Z944,Z4414,Z944,Z944⟩,⟨Z1724,Z5233,Z1724,Z1724⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6138,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u103 Z323 103),Z3606,Z7359,(R u103 Z323 103)⟩,⟨Z1118,Z4652,Z1118,Z1118⟩,⟨Z1924,Z5397,Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z6394,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3833,Z7486,(R u4 Z554 4)⟩,⟨(R u57 Z1244 57),(R Z4944 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2086 57),Z5683,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2881 u64 64),Z6662,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z748,Z4128,(R Z7687 u64 64),Z748⟩,⟨(R (R Z1524 u14 14) u32 32),Z5072,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R Z2345 u110 110),Z5834,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u124 (R (R Z3103 u92 92) u123 123) 124),Z6932,(R u124 (R (R Z3103 u92 92) u123 123) 124),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3231,(R Z6981 u64 64),(R u1 Z12 1)⟩,⟨(R u78 Z788 78),Z4198,Z7743,(R u78 Z788 78)⟩,⟨Z1568,Z5131,Z1568,Z1568⟩,⟨(R (R Z2423 u15 15) u39 39),Z5947,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩⟩,⟨⟨(R u68 Z171 68),Z3446,Z7164,(R u68 Z171 68)⟩,⟨(R u4 Z990 4),Z4508,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1790 u39 39),Z5292,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2608,Z6224,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z373 68),Z3710,Z7424,(R u68 Z373 68)⟩,⟨Z1155,Z4702,Z1155,Z1155⟩,⟨(R Z1976 u110 110),(R Z5544 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2750 117),Z6486,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3886,Z7528,(R (R Z623 u14 14) u15 15)⟩,⟨Z1319,(R Z4995 u15 15),Z1319,Z1319⟩,⟨Z2210,(R Z5761 u106 106),Z2210,Z2210⟩,⟨Z2910,Z6749,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3302 124),(R Z7035 u64 64),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z4275 u106 106),(R Z7781 u64 64),(R u65 Z854 65)⟩,⟨(R u91 Z1597 91),Z5164,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2454,Z6010,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z212 65),Z3530,(R Z7216 u92 92),(R u65 Z212 65)⟩,⟨(R u117 Z1059 117),(R Z4586 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1831 4),Z5331,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2663 u123 123),Z6298,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z430 65),Z3753,Z7447,(R u65 Z430 65)⟩,⟨Z1179,(R Z4904 u15 15),Z1179,Z1179⟩,⟨(R u103 Z2023 103),Z5565,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2783 117),Z6546,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4074 u15 15),(R Z7604 u64 64),(R u78 Z684 78)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z5025 u15 15),(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2243,(R Z5785 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2942 121),Z6798,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3351,Z7079,(R u4 (R u1 Z89 1) 4)⟩,⟨Z905,Z4311,(R Z7847 u64 64),Z905⟩,⟨(R u96 (R Z1657 u92 92) 96),Z5192,(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨Z2497,Z6082,Z2497,Z2497⟩⟩,⟨⟨(R u78 Z269 78),Z3582,(R Z7282 u64 64),(R u78 Z269 78)⟩,⟨Z1101,Z4629,Z1101,Z1101⟩,⟨Z1865,(R Z5378 u106 106),Z1865,Z1865⟩,⟨Z2699,(R Z6346 u64 64),Z2699,Z2699⟩⟩,⟨⟨Z523,Z3800,(R Z7467 u64 64),Z523⟩,⟨(R u96 Z1213 96),(R (R Z4927 u15 15) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2058 103),(R Z5665 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2834 117),Z6610,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z736,(R Z4102 u15 15),Z7662,Z736⟩,⟨Z1487,(R Z5045 u15 15),Z1487,Z1487⟩,⟨(R u46 Z2299 46),Z5817,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z2981 121),(R Z6873 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3390,(R Z7120 u92 92),(R u4 Z154 4)⟩,⟨(R u91 Z952 91),(R Z4474 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1735,Z5251,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6158,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3633,(R Z7396 u64 64),(R u4 Z335 4)⟩,⟨Z1123,Z4665,Z1123,Z1123⟩,⟨(R u46 Z1935 46),Z5406,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2729 53),Z6418,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3854,(R Z7501 u92 92),(R u4 Z561 4)⟩,⟨(R u121 Z1270 121),(R Z4948 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z5688,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2885 u64 64),(R Z6672 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z752,(R Z4150 u106 106),(R (R Z7696 u64 64) u92 92),Z752⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5080,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u46 Z2350 46),Z5842,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6937,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3235 u64 64),Z6996,(R u1 Z16 1)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4220,Z7749,(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1581 96),Z5137,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u103 Z2432 103),Z5966,(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨Z175,Z3472,(R Z7187 u64 64),Z175⟩,⟨(R u68 Z1008 68),(R Z4558 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1797 103),Z5297,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2613,Z6238,Z2613,Z2613⟩⟩,⟨⟨Z387,Z3722,Z7429,Z387⟩,⟨Z1161,Z4706,Z1161,Z1161⟩,⟨(R u103 Z2008 103),(R Z5549 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2754 53),(R Z6493 u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3919,Z7541,(R u78 Z629 78)⟩,⟨Z1334,(R (R Z5012 u15 15) u106 106),Z1334,Z1334⟩,⟨Z2220,(R Z5766 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2920 57),(R Z6778 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u124 Z3307 124),(R Z7042 u92 92),(R u65 Z33 65)⟩,⟨Z875,Z4286,(R Z7796 u64 64),Z875⟩,⟨(R u96 Z1636 96),Z5171,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2459,(R Z6028 u64 64),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z219 65),Z3538,(R Z7237 u64 64),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),Z4594,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),Z5336,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2669,Z6310,Z2669,Z2669⟩⟩,⟨⟨Z456,Z3775,Z7453,Z456⟩,⟨Z1185,(R (R Z4911 u15 15) u106 106),Z1185,Z1185⟩,⟨(R u103 Z2027 103),Z5570,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2787 117),Z6558,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4084 u15 15) u106 106),(R Z7622 u64 64),(R u78 Z692 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5030 u15 15),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2266 u60 60),Z5792,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2946,(R Z6817 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3357,Z7085,(R u68 (R u65 Z115 65) 68)⟩,⟨Z914,(R Z4384 u106 106),Z914,Z914⟩,⟨(R u1 Z1672 1),Z5204,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u110 110),Z6102,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3587,(R Z7291 u64 64),(R (R Z303 u15 15) u39 39)⟩,⟨Z1105,Z4636,Z1105,Z1105⟩,⟨(R u117 Z1903 117),Z5383,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2704,(R Z6358 u92 92),Z2704,Z2704⟩⟩,⟨⟨(R u91 Z531 91),Z3806,(R Z7473 u64 64),(R u91 Z531 91)⟩,⟨(R u96 Z1222 96),(R Z4931 u15 15),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2064 103),(R Z5670 u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2845 117),(R Z6628 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z740,(R Z4113 u15 15),Z7671,Z740⟩,⟨Z1497,(R Z5050 u15 15),Z1497,Z1497⟩,⟨Z2310,Z5822,Z2310,Z2310⟩,⟨(R u124 Z3089 124),Z6886,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3417,Z7128,(R u68 Z159 68)⟩,⟨(R u91 Z961 91),Z4480,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1741,(R Z5269 u106 106),Z1741,Z1741⟩,⟨Z2576,Z6174,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z345 4),Z3641,Z7401,(R u4 Z345 4)⟩,⟨Z1127,Z4670,Z1127,Z1127⟩,⟨Z1951,Z5411,Z1951,Z1951⟩,⟨(R u117 Z2737 117),Z6438,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3873,Z7510,(R u68 Z574 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4969 u15 15) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2131 u106 106),Z5698,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2897,Z6702,Z2897,Z2897⟩⟩,⟨⟨Z756,Z4167,(R (R Z7711 u64 64) u92 92),Z756⟩,⟨Z1535,Z5084,Z1535,Z1535⟩,⟨(R u46 Z2356 46),Z5848,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6941,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3260 u123 123),Z7009,(R u65 Z21 65)⟩,⟨(R u96 Z804 96),Z4238,(R Z7758 u64 64),(R u96 Z804 96)⟩,⟨(R u96 (R u91 Z1585 91) 96),(R Z5152 u106 106),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2437,Z5982,Z2437,Z2437⟩⟩,⟨⟨(R u1 Z186 1),Z3491,Z7196,(R u1 Z186 1)⟩,⟨Z1023,(R Z4564 u106 106),Z1023,Z1023⟩,⟨Z1805,Z5303,Z1805,Z1805⟩,⟨Z2636,Z6254,Z2636,Z2636⟩⟩,⟨⟨(R u1 Z401 1),Z3729,(R Z7434 u92 92),(R u1 Z401 1)⟩,⟨Z1166,Z4715,Z1166,Z1166⟩,⟨(R u103 Z2012 103),Z5553,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2758 53),(R Z6522 u92 92),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3971,(R Z7567 u92 92),(R u78 Z634 78)⟩,⟨(R Z1338 u92 92),(R (R Z5016 u15 15) u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2230,(R Z5770 u106 106),Z2230,Z2230⟩,⟨(R u57 Z2929 57),Z6783,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3317,Z7068,(R u4 (R u1 Z37 1) 4)⟩,⟨Z888,Z4291,Z7809,Z888⟩,⟨(R u96 Z1646 96),Z5176,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u46 Z2467 46),Z6042,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R Z250 u14 14),Z3546,(R Z7256 u64 64),(R Z250 u14 14)⟩,⟨Z1087,Z4613,Z1087,Z1087⟩,⟨(R u68 Z1853 68),Z5356,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2679,Z6322,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z467 78),Z3783,Z7458,(R u78 Z467 78)⟩,⟨(R Z1203 u32 32),(R Z4915 u15 15),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2044,Z5575,Z2044,Z2044⟩,⟨Z2806,(R Z6566 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4090 u15 15),(R Z7633 u92 92),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5035 u15 15),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u124 Z2274 124),Z5800,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z2954 57),Z6843,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3375,Z7090,(R u4 Z143 4)⟩,⟨(R Z938 u27 27),Z4398,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1700 65),Z5226,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2505,Z6122,Z2505,Z2505⟩⟩,⟨⟨(R u103 Z316 103),Z3594,(R Z7319 u64 64),(R u103 Z316 103)⟩,⟨Z1114,Z4644,Z1114,Z1114⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5390,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u124 Z2709 124),Z6374,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z541,Z3827,(R Z7478 u64 64),Z541⟩,⟨(R u96 Z1228 96),(R Z4936 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2073,Z5676,Z2073,Z2073⟩,⟨Z2859,Z6646,Z2859,Z2859⟩⟩,⟨⟨Z744,(R Z4118 u15 15),(R Z7677 u64 64),Z744⟩,⟨Z1505,Z5066,Z1505,Z1505⟩,⟨Z2334,Z5828,Z2334,Z2334⟩,⟨(R u124 (R Z3099 u123 123) 124),Z6910,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3424,Z7134,(R u68 Z163 68)⟩,⟨(R u4 Z976 4),Z4488,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R Z5276 u106 106),Z1761,Z1761⟩,⟨Z2585,(R Z6190 u92 92),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z352 4),Z3647,(R Z7410 u64 64),(R u4 Z352 4)⟩,⟨Z1135,Z4678,Z1135,Z1135⟩,⟨Z1963,(R Z5522 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2741 117),(R Z6450 u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3877,(R Z7516 u92 92),(R u68 Z587 68)⟩,⟨Z1289,(R Z4973 u15 15),Z1289,Z1289⟩,⟨(R u46 Z2154 46),Z5704,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2902,Z6717,Z2902,Z2902⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4171,(R (R Z7722 u64 64) u92 92),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1539 96),(R Z5105 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u46 Z2365 46),Z5858,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3205 u110 110),Z6949,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39918 ok39918)
