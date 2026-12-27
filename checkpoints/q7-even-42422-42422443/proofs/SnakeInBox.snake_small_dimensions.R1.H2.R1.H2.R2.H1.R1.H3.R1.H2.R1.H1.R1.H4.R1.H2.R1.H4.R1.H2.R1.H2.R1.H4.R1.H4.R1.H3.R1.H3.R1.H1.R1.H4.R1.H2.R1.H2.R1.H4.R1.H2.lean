import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s34509 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309875) (lf 990900779739562006) (lf 90117)) (node (lf 34636696838159) (lf 981897977524863054) (lf 34636696838159) (lf 34636696838159)) (node (lf 11584834534455803985946) (lf 1026915280557473836) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6107521051) (lf 127558583795738) (lf 6107521051) (lf 6107521051))) (node (node (lf 1646761) (lf 3506533) (lf 1044949473497317408) (lf 1646761)) (node (lf 88859811084653856798556166) (lf 963857187447488540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 918833288486420532) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 124809335406672) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9731956877) (lf 117656804573212) (lf 9731956877) (lf 9731956877)) (node (lf 103915728511141) (lf 7516880924) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 1035940071327039564) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 7231970430594467725324) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805780631) (lf 837765197128482862) (lf 10805780631) (lf 10805780631)) (node (lf 1466531) (lf 927828390294700062) (lf 1466531) (lf 1466531)) (node (lf 62127843418129) (lf 126452293828710) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523735103) (lf 7010456383720266088468) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1204359) (lf 3244351) (lf 6936768489915630878746) (lf 1204359)) (node (lf 855771900802187414) (lf 8926511188) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4094124077) (lf 8412553062806469427246) (lf 4094124077) (lf 4094124077)) (node (lf 6107553823) (lf 127558583844896) (lf 6107553823) (lf 6107553823))) (node (node (lf 13624369291) (lf 3359091) (lf 7231979464182001549372) (lf 13624369291)) (node (lf 3288670245) (lf 94566456066076) (lf 3288670245) (lf 3288670245)) (node (lf 97926681115941660810297348) (lf 981883683269722164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108407095464) (lf 5903624713299868942348) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10403094675) (lf 810734797835190277) (lf 10403094675) (lf 10403094675)) (node (lf 34637904994343) (lf 8456634396) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388921869) (lf 1035941170838667342) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 6124985643284297842702) (lf 974931) (lf 974931))) (node (node (lf 50029859659795) (lf 95665967710215) (lf 50029859659795) (lf 50029859659795)) (node (lf 99517816152213) (lf 963857189192777758) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586579) (lf 1022405085873045518) (lf 6107586579) (lf 6107586579)) (node (lf 3326217) (lf 6789140490831622602772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3457357) (lf 6493992592248802672672) (lf 1613957)) (node (lf 2617548835) (lf 1026940570734198874) (lf 2617548835) (lf 2617548835)) (node (lf 1432179320012783646) (lf 927837189206294574) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1777825) (lf 882802290632196144) (lf 1777825) (lf 1777825))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 1044953874765119568) (lf 7527046280383705464964)) (node (lf 3154485291) (lf 963869282075574300) (lf 3154485291) (lf 3154485291)) (node (lf 127007486189767) (lf 8412643141396086767674) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941675) (lf 1044917586317459468) (lf 1941675) (lf 1941675))) (node (node (lf 99516071190675) (lf 963857190736281630) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 783713202218582046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629901) (lf 981902372551442516) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056403) (lf 1044917586451677198) (lf 2056403) (lf 2056403))) (node (node (lf 981886983751221386) (lf 102263507550266) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819308695) (lf 783720901618548780) (lf 12819308695) (lf 12819308695)) (node (lf 48934106587207) (lf 1022418280415428628) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227927) (lf 7231970434992514236436) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598041) (lf 3277145) (lf 1044936279357587488) (lf 598041)) (node (lf 88255274414891845003001860) (lf 126451354222597) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564849) (lf 8486529190285791756334) (lf 1564849) (lf 1564849)) (node (lf 134706081112293) (lf 120958896332860) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 6420178585566483398790) (lf 95666437472284) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6862972516324592599178) (lf 963882476215304220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 8486484160886587736122) (lf 5973286981) (lf 5973286981)) (node (lf 893029) (lf 7674566187574735667212) (lf 893029) (lf 893029))) (node (node (lf 118208171532435) (lf 86870345105438) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702673) (lf 7527109338470707314718) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 981902374967394390) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023655) (lf 6936723447322287325198) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454295) (lf 963882479369502796) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825639465) (lf 7896134299634698403884) (lf 3825639465) (lf 3825639465)) (node (lf 972895731106496662) (lf 1022431474689376278) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3309861) (lf 7010456384819777716246) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286727) (lf 3178809) (lf 6789122479731647971354) (lf 286727)) (node (lf 88521357615255) (lf 113258624057422) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399648923) (lf 6862999539014284247086) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 1022413883174158368) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1812045835) (lf 3424615) (lf 7674638258362913259556) (lf 1812045835)) (node (lf 11342766243) (lf 86868935032860) (lf 11342766243) (lf 11342766243)) (node (lf 14161600707) (lf 927840486801653812) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 15571116252) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715085) (lf 126452763508764) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577741) (lf 1035945568885194780) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 8412679180088710447180) (lf 13893214411) (lf 13893214411)) (node (lf 7449731119) (lf 1044938477038698508) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393365) (lf 95666437783598) (lf 12416393365) (lf 12416393365)) (node (lf 1482805) (lf 8486430102297896402974) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 1022413881831981068) (lf 14027448521) (lf 14027448521)) (node (lf 3260675) (lf 1044919785877618708) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3178821) (lf 7674692296060883664922) (lf 1335443)) (node (lf 1318945) (lf 981902375571374166) (lf 1318945) (lf 1318945)) (node (lf 4094074909) (lf 7600977388355065577518) (lf 4094074909) (lf 4094074909)) (node (lf 8523538463) (lf 1022420480512458788) (lf 8523538463) (lf 8523538463))) (node (node (lf 42333143932939) (lf 3506547) (lf 990899682778054716) (lf 42333143932939)) (node (lf 11342766245) (lf 927837185984806940) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 98964503134260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892971) (lf 6936642381429482881036) (lf 892971) (lf 892971))) (node (node (lf 12013723795) (lf 837756401169678366) (lf 12013723795) (lf 12013723795)) (node (lf 91277957943849737030778894) (lf 7600833264370896437278) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827885064449117683724) (lf 8412679181188222074958) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 679987) (lf 7010429358823966933006) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897477251082) (lf 98964972666932) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101716973625493) (lf 981871587702292510) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 1022418280012775438) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 6789149498030877360148) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3211601) (lf 6789149504627947126816) (lf 581639)) (node (lf 3422871587) (lf 119855693824090) (lf 3422871587) (lf 3422871587)) (node (lf 12819325087) (lf 1035923578652622894) (lf 12819325087) (lf 12819325087)) (node (lf 827491) (lf 127558583975984) (lf 827491) (lf 827491))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959808043) (lf 98963563118620) (lf 3959808043) (lf 3959808043)) (node (lf 127008023044291) (lf 963872580610719802) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 6936669403027247153164) (lf 1958059) (lf 1958059))) (node (node (lf 98966046916740) (lf 981871589245796382) (lf 98966046916740) (lf 98966046916740)) (node (lf 8781505959233624260750) (lf 8486285987109820284958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 1026940568519524436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 990876589946519566) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 981886982274367546) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819259543) (lf 8043591158634331406380) (lf 12819259543) (lf 12819259543)) (node (lf 5973401623) (lf 1022431474555158548) (lf 5973401623) (lf 5973401623)) (node (lf 3162395) (lf 1044938477575569428) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253511) (lf 3473755) (lf 7969840204539308245024) (lf 1253511)) (node (lf 125906229436579) (lf 126452897923174) (lf 125906229436579) (lf 125906229436579)) (node (lf 1548473) (lf 1035923580263383086) (lf 1548473) (lf 1548473)) (node (lf 134705812644005) (lf 127558584074300) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7600842271574514024582) (lf 98959536390151) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 24741897609229) (lf 112158642372636) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 1026922977138868282) (lf 14564270279) (lf 14564270279)) (node (lf 892973) (lf 990882087370522636) (lf 892973) (lf 892973))) (node (node (lf 1253401) (lf 810742499852582956) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 8043618172535514284062) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 1035945569556414550) (lf 131405532684431) (lf 131405532684431)) (node (lf 25233899576) (lf 990900779202691086) (lf 25233899576) (lf 25233899576))) (node (node (lf 18144022421519) (lf 1035940071326973957) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515689) (lf 963864884029325356) (lf 1515689) (lf 1515689)) (node (lf 1777753) (lf 127558583762966) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 6493974572352735019030) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 7674566195271317061658) (lf 286739)) (node (lf 105014166282391) (lf 113258154016775) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150619963546) (lf 8486313017503677579310) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 1130506871300915232) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 9597722763) (lf 3457387) (lf 990895283120865316) (lf 9597722763)) (node (lf 127005338427555) (lf 918828887084204060) (lf 127005338427555) (lf 127005338427555)) (node (lf 46734412128323) (lf 98964502904884) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870067985174806694) (lf 6493893502061884063756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 8455946247) (lf 14027071633) (lf 14027071633)) (node (lf 6936768500368374268044) (lf 1035947767908483100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198019) (lf 8412697194487219961932) (lf 13893198019) (lf 13893198019)) (node (lf 131407076245678) (lf 990896381021896716) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14564139161) (lf 963865983540641799) (lf 14564139161) (lf 14564139161)) (node (lf 33538930286629) (lf 981871586225848350) (lf 33538930286629) (lf 33538930286629)) (node (lf 941365585509941392) (lf 1022431474018287628) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3449251) (lf 6936696429023057936404) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3293509) (lf 7231979445490303877146) (lf 1089541)) (node (lf 1297054836638056464) (lf 117655261069317) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 103916399665325) (lf 8486421103894734667822) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832836817) (lf 846767996055027750) (lf 14832836817) (lf 14832836817))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 1044943978355015748) (lf 81000833945388945089052676)) (node (lf 11879653541) (lf 1026916379263352860) (lf 11879653541) (lf 11879653541)) (node (lf 56630151028807) (lf 8043699252721969889338) (lf 56630151028807) (lf 56630151028807)) (node (lf 811083) (lf 7969660049559096819724) (lf 811083) (lf 811083))) (node (node (lf 7748434236364146507923) (lf 927828393583034398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 8412490003615593103390) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849485) (lf 8486484171881704013902) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007267) (lf 5903633721598635327502) (lf 2007267) (lf 2007267))) (node (node (lf 120407194820747) (lf 1035926879268028468) (lf 120407194820747) (lf 120407194820747)) (node (lf 9002857885867424759972) (lf 1026907584915603486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369429) (lf 124809334865934) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326223) (lf 6936768486617095995412) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3342673) (lf 7010555469509138186272) (lf 1630343)) (node (lf 8338730055520019054755) (lf 119855223881735) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325103) (lf 8412679163596036030510) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 127558584041528) (lf 1876195) (lf 1876195))) (node (node (lf 96216999387275) (lf 3473791) (lf 96216999387275) (lf 96216999387275)) (node (lf 11611234467) (lf 102260219002908) (lf 11611234467) (lf 11611234467)) (node (lf 8486466154191170060422) (lf 102262098264122) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056363) (lf 990876589812301836) (lf 2056363) (lf 2056363))) (node (node (lf 84023517438318590189256710) (lf 1035914782559158277) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688721) (lf 7527082316872943042590) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523139655) (lf 1035953265466703956) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023543) (lf 6789122473134578204686) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477269) (lf 102263641997370) (lf 33537319477269) (lf 33537319477269)) (node (lf 16577257623) (lf 7896044227642150830124) (lf 16577257623) (lf 16577257623)) (node (lf 103367511405016791359471638) (lf 138003474448404) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178785) (lf 990896381558767636) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253509) (lf 3277151) (lf 7674701306558673305632) (lf 1253509)) (node (lf 6641602578041397330052) (lf 9060728944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12416589985) (lf 7896044232040197341236) (lf 12416589985) (lf 12416589985)) (node (lf 9003074085041039229092) (lf 127558584090686) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3288473615) (lf 102258473926663) (lf 3288473615) (lf 3288473615)) (node (lf 90673421238059478307651620) (lf 1026933971449659420) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 102263038017594) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 7010555458514021908492) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893719) (lf 94566926155820) (lf 5972893719) (lf 5972893719)) (node (lf 3959840803) (lf 837756400565698590) (lf 3959840803) (lf 3959840803)) (node (lf 1071971074416656526) (lf 1026940569324912730) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056411) (lf 7010438369321756573716) (lf 2056411) (lf 2056411))) (node (node (lf 2214846479) (lf 112159112544332) (lf 2214846479) (lf 2214846479)) (node (lf 34638710399027) (lf 8043744281021662281772) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 1022418280818081818) (lf 5973385289) (lf 5973385289)) (node (lf 3440941) (lf 7305631311597431685142) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 6789140494130157486106) (lf 1204357)) (node (lf 105014032031887) (lf 126450682986501) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504365) (lf 7600896323561772761134) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107619407) (lf 1022431475360464928) (lf 6107619407) (lf 6107619407))) (node (node (lf 10403045515) (lf 3441009) (lf 1044936280431329328) (lf 10403045515)) (node (lf 1384489) (lf 981879282806915100) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 963869284760207412) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108541542568) (lf 7674485122781442850828) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1543675923) (lf 783713199668314117) (lf 1543675923) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 125351842578460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504331) (lf 1035940072937799756) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510795824) (lf 990910674673270796) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50029859676187) (lf 1035923578652311557) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363464596172608782372) (lf 86869874999326) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5704933443) (lf 1022398488803180558) (lf 5704933443) (lf 5704933443)) (node (lf 3211529) (lf 7969714097152671875092) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3260743) (lf 990900780007997466) (lf 565253)) (node (lf 10805829777) (lf 117656200593413) (lf 10805829777) (lf 10805829777)) (node (lf 34638576082975) (lf 7896134300734210031662) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832771233) (lf 127558583894054) (lf 14832771233) (lf 14832771233))) (node (node (lf 112711552835723) (lf 3219847) (lf 7969930297422576746566) (lf 112711552835723)) (node (lf 15637815465) (lf 837768490630152220) (lf 15637815465) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 918836587021303866) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 5903633720499123699724) (lf 1958125) (lf 1958125))) (node (node (lf 46732801187861) (lf 86867055984647) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015105872015) (lf 6641611579735509680158) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301325) (lf 1026933972255146062) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 7010438366023221690382) (lf 2023651) (lf 2023651))) (node (node (lf 837756402512576650) (lf 98964502642695) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9002857885867424645268) (lf 6641611587432091074604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531272257522515988) (lf 1022405086275698708) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293461) (lf 7674674278363839266836) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204817) (lf 3359063) (lf 7010591498306157215776) (lf 204817)) (node (lf 55528894308389) (lf 1035953267681312868) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819341497) (lf 8412697177994545545262) (lf 12819341497) (lf 12819341497)) (node (lf 1876069) (lf 891816086956720188) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 86870344319004) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550791339) (lf 102262098051100) (lf 12550791339) (lf 12550791339)) (node (lf 4899528773) (lf 8486466146488078221370) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 6789122472035066576908) (lf 7584194661) (lf 7584194661))) (node (node (lf 118207768879251) (lf 86870344990750) (lf 118207768879251) (lf 118207768879251)) (node (lf 11216124826914795094032) (lf 8043591150937750011934) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5302214727) (lf 126452293746772) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 7674566188674247294990) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478020867438799962124) (lf 102263642112058) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1107986675349635222) (lf 918828887621337132) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 119311441649815) (lf 1022408384944848918) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326241) (lf 1044953870738587668) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384593) (lf 3375461) (lf 990899680899006496) (lf 1384593)) (node (lf 8412526040113757855876) (lf 837756396002066460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 855787295642878112) (lf 837768495193604148) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1892455) (lf 1022435875957178438) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 8926167068) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 117653516222492) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 927853680941187148) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523751535) (lf 7674674273965792755724) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825475609) (lf 94566926385196) (lf 3825475609) (lf 3825475609)) (node (lf 12550840499) (lf 8412634118803669221406) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434573) (lf 119855224062042) (lf 62127843434573) (lf 62127843434573)) (node (lf 3113020) (lf 5903651739295679725588) (lf 3113020) (lf 3113020))) (node (node (lf 2080595991) (lf 963883578881130574) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115739) (lf 963864886713696300) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384921) (lf 1130507970409906202) (lf 14564384921) (lf 14564384921)) (node (lf 3244337) (lf 7010609507207108591638) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 990910675344359446) (lf 155653)) (node (lf 2080563215) (lf 1026933973664432206) (lf 2080563215) (lf 2080563215)) (node (lf 11584825526706189451290) (lf 1035922479812231212) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1558295504352788506) (lf 138004279803930) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 7379454317793767374980) (lf 3539301) (lf 990910676015448096) (lf 7379454317793767374980)) (node (lf 10847144904496058220550) (lf 981871586225405980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13624713411) (lf 7896134304032744914996) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 127558584238160) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715087) (lf 119855827861532) (lf 10805715087) (lf 10805715087)) (node (lf 97318390243469) (lf 8456405020) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214667) (lf 112157702914124) (lf 5302214667) (lf 5302214667)) (node (lf 7449927727) (lf 7674692288364302270476) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393367) (lf 918829990421299246) (lf 12416393367) (lf 12416393367)) (node (lf 1466515) (lf 7896134291938117009438) (lf 1466515) (lf 1466515)) (node (lf 12396576851988690042896) (lf 138001326563388) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1720444884563640382) (lf 7674539170375017906196) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1204363) (lf 3277119) (lf 990888685379911706) (lf 1204363)) (node (lf 855771900802187406) (lf 8456404999) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4094124061) (lf 8486340039101441851438) (lf 4094124061) (lf 4094124061)) (node (lf 8523571231) (lf 1022413883442593828) (lf 8523571231) (lf 8523571231))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 7674701321951836094524) (lf 7453250302387237781643)) (node (lf 3825541157) (lf 810743593928343580) (lf 3825541157) (lf 3825541157)) (node (lf 125907840311491) (lf 1026919679543509044) (lf 125907840311491) (lf 125907840311491)) (node (lf 909421) (lf 6124985642184786214924) (lf 909421) (lf 909421))) (node (node (lf 12013707411) (lf 810734803271188510) (lf 12013707411) (lf 12013707411)) (node (lf 26941189316623) (lf 6420241643651337650206) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 113257214541902) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 6493920524759159963662) (lf 974899) (lf 974899))) (node (node (lf 50029859659787) (lf 837768495663366196) (lf 50029859659787) (lf 50029859659787)) (node (lf 103916265447589) (lf 963857190132301854) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 1130491476929937422) (lf 14698602707) (lf 14698602707)) (node (lf 3195149) (lf 7010501419716539875348) (lf 3195149) (lf 3195149)))) (node (node (node (lf 122887) (lf 3490125) (lf 6789140497428692369440) (lf 122887)) (node (lf 2885984291) (lf 1026940570868416602) (lf 2885984291) (lf 2885984291)) (node (lf 1432213954964701230) (lf 963865983540953134) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1712289) (lf 1022431476434206768) (lf 1712289) (lf 1712289))) (node (node (lf 918828891447050372) (lf 3473789) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3020251171) (lf 981883680853491740) (lf 3020251171) (lf 3020251171)) (node (lf 127008023060679) (lf 8486430117691059191866) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958115) (lf 5903651734897633214476) (lf 1958115) (lf 1958115))) (node (node (lf 810731505810817156) (lf 981871586225405957) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8781442908838841073806) (lf 7895990176750040891422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 1035945568885194836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 5903651735997144842254) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 102260219002887) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416508055) (lf 6862999537914772619308) (lf 12416508055) (lf 12416508055)) (node (lf 48934106587159) (lf 846758100450377748) (lf 48934106587159) (lf 48934106587159)) (node (lf 3277079) (lf 7674692292762348781588) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3359067) (lf 7010609512704666730528) (lf 598057)) (node (lf 88255274414894044227608580) (lf 126452293746693) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1564833) (lf 1026916380069101614) (lf 1564833) (lf 1564833)) (node (lf 130307766132933) (lf 124809335242812) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7600770206283894702214) (lf 95666571690012) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1417261) (lf 1026932871938015260) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 981886980865081402) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 7969714092754625363980) (lf 7315693645) (lf 7315693645))) (node (node (lf 14429642899) (lf 86869874556935) (lf 14429642899) (lf 14429642899)) (node (lf 11879686313) (lf 7600896314765679738910) (lf 11879686313) (lf 11879686313)) (node (lf 114912858267791) (lf 8486529212276024311894) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023639) (lf 7305658328797149446158) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454287) (lf 981896877879017548) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639449) (lf 8043708252224643252268) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270019068054) (lf 1022435872735952918) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162407) (lf 990876590483390486) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3211577) (lf 6936696432321592819738) (lf 548871)) (node (lf 88521357615247) (lf 113258758275150) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399583387) (lf 7600869301964008489006) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126020867820241098) (lf 1022418281220735008) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 1812062219) (lf 3457383) (lf 1044931881579446308) (lf 1812062219)) (node (lf 11745435815) (lf 86869874556956) (lf 11745435815) (lf 11745435815)) (node (lf 14161633475) (lf 927840487741177908) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 5460875833932270125068) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456909) (lf 8926396444) (lf 11879456909) (lf 11879456909)) (node (lf 103915460010125) (lf 117655261069340) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980291) (lf 8486466156383682871372) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 7231979437793722482700) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877013) (lf 95663149137927) (lf 14563877013) (lf 14563877013)) (node (lf 33538930286643) (lf 927828392173748254) (lf 33538930286643) (lf 33538930286643)) (node (lf 14027448465) (lf 846753702403866636) (lf 14027448465) (lf 14027448465)) (node (lf 3293443) (lf 6125039689778361270292) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3195205) (lf 7969840201240773361690) (lf 1597587)) (node (lf 10625473221738958618640) (lf 1026938371710943318) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4094009373) (lf 918829987132964910) (lf 4094009373) (lf 4094009373)) (node (lf 8523472927) (lf 1022431475628900388) (lf 8523472927) (lf 8523472927))) (node (node (lf 24740957921293) (lf 3252619) (lf 990910677894496316) (lf 24740957921293)) (node (lf 11879653543) (lf 95663149137948) (lf 11879653543) (lf 11879653543)) (node (lf 1026930679425286276) (lf 7600977394952135344186) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909411) (lf 7010429357724455305228) (lf 909411) (lf 909411))) (node (node (lf 14161207443) (lf 918821190502694917) (lf 14161207443) (lf 14161207443)) (node (lf 97318524510375) (lf 774706002963824670) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124497688531386380) (lf 8486466157483194499150) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1666396739890462770) (lf 7969660050658608447502) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 102815008776339) (lf 963869285229969460) (lf 102815008776339) (lf 102815008776339)) (node (lf 134702591025301) (lf 981871588641816606) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 846754801915494414) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 6936723450620822208532) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3244369) (lf 6936723457217891975200) (lf 1171591)) (node (lf 11208532131) (lf 119855828041818) (lf 11208532131) (lf 11208532131)) (node (lf 1564847) (lf 95665028497454) (lf 1564847) (lf 1564847)) (node (lf 843875) (lf 846777891659677752) (lf 843875) (lf 843875))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959775267) (lf 98964502642716) (lf 3959775267) (lf 3959775267)) (node (lf 127008023109831) (lf 981886979388637242) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859787) (lf 7010456379322219577356) (lf 1859787) (lf 1859787))) (node (node (lf 98966248267908) (lf 1026907583170199557) (lf 98966248267908) (lf 98966248267908)) (node (lf 1450033) (lf 783713204097630238) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 1035947767908483156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 6051252710184853962766) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025429) (lf 1026922978548154426) (lf 33537051025429) (lf 33537051025429)) (node (lf 12013854871) (lf 810742498443296812) (lf 12013854871) (lf 12013854871)) (node (lf 48934106488855) (lf 972858890016981012) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375389) (lf 7231979442191768993812) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384583) (lf 3490139) (lf 990895282852429856) (lf 1384583)) (node (lf 99517413531813) (lf 8456634373) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685025441) (lf 95665968250926) (lf 12685025441) (lf 12685025441)) (node (lf 128108474179749) (lf 1022431477373730878) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187857) (lf 98965106622492) (lf 1187857) (lf 1187857)) (node (lf 33538393350181) (lf 113255335444508) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012103) (lf 1026922978078392378) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 6936723446222775697420) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 8412553054010376405022) (lf 3959857203) (lf 3959857203)) (node (lf 1071971074416656582) (lf 1035945570495938646) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 206716105588792) (lf 990906276760911886) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 34636831121431) (lf 1035940073407561804) (lf 34636831121431) (lf 34636831121431)) (node (lf 1515673) (lf 981879282807242796) (lf 1515673) (lf 1515673)) (node (lf 5973401685) (lf 1022405086678351898) (lf 5973401685) (lf 5973401685)) (node (lf 3309863) (lf 6789122477532624715798) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 7969714100451206758426) (lf 548883)) (node (lf 105014166282383) (lf 113258758389838) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224218816401005428890) (lf 810743597954924590) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020317460381850) (lf 1130507970812559392) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 10403029131) (lf 3285391) (lf 1044931881713664038) (lf 10403029131)) (node (lf 15503515811) (lf 927836086473162780) (lf 15503515811) (lf 15503515811)) (node (lf 55530505150531) (lf 8043744285419708792884) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608659657) (lf 6789041407241773760524) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14027202705) (lf 9060728860) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488486564) (lf 119854284357660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698537163) (lf 981896876469731404) (lf 14698537163) (lf 14698537163)) (node (lf 62129722499121) (lf 1044939576550342668) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7969822190145161576596) (lf 963865986829303854) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286613) (lf 1026907583170641950) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 124809334849548) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 7010483405318030360596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 3342661) (lf 7674701303260138422298) (lf 106501)) (node (lf 1297054836638023696) (lf 117656670568534) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12685058221) (lf 918829989012013102) (lf 12685058221) (lf 12685058221)) (node (lf 1810649) (lf 1022420480646676518) (lf 1810649) (lf 1810649))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 1044949475913236548) (lf 81000834017446539126980612)) (node (lf 12416524453) (lf 1035923578652311580) (lf 12416524453) (lf 12416524453)) (node (lf 56630687899719) (lf 8412634134196832010298) (lf 56630687899719) (lf 56630687899719)) (node (lf 811051) (lf 990873291277369356) (lf 811051) (lf 811051))) (node (node (lf 1220629) (lf 927828389891653639) (lf 1220629) (lf 1220629)) (node (lf 131403519221927) (lf 8486276979910565527582) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301381) (lf 981897975981359182) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 6493929531958414721038) (lf 2007251) (lf 2007251))) (node (node (lf 120409073901723) (lf 98964972896308) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002857885867424759956) (lf 1035914783230836766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 138003474399246) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178773) (lf 7010555462912068419604) (lf 3178773) (lf 3178773)))) (node (node (node (lf 139271) (lf 3375445) (lf 7674638256163890004000) (lf 139271)) (node (lf 1351717) (lf 119855828156506) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 8486466139891008454702) (lf 12819325087) (lf 12819325087)) (node (lf 1892579) (lf 855787289937690684) (lf 1892579) (lf 1892579))) (node (node (lf 96217938927759) (lf 95666437472263) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550774955) (lf 963872580610506780) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489772093574) (lf 102263037788218) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1663147) (lf 1044919785340747788) (lf 1663147) (lf 1663147))) (node (node (lf 10256777027746147745798) (lf 1035914784640122910) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 62125695672361) (lf 7600869293167915466782) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436465223) (lf 125351842578516) (lf 5436465223) (lf 5436465223)) (node (lf 1040503) (lf 6936696425724523053070) (lf 1040503) (lf 1040503))) (node (node (lf 33537319477261) (lf 102263037575173) (lf 33537319477261) (lf 33537319477261)) (node (lf 855785096216887446) (lf 8043618180232095678508) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311441748167) (lf 127558583746580) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211553) (lf 1044939577087213588) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384581) (lf 3318163) (lf 7969849211738563002400) (lf 1384581)) (node (lf 8412490009117514285188) (lf 774706000279355420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1515697) (lf 8043618184630142189620) (lf 1515697) (lf 1515697)) (node (lf 8707908163813707907236) (lf 1022425980218163268) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5435957263) (lf 112159112134684) (lf 5435957263) (lf 5435957263)) (node (lf 90673421184014633310388236) (lf 1035941170838618140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564335817) (lf 927853679062138956) (lf 14564335817) (lf 14564335817)) (node (lf 130307430383788) (lf 7674638245168773726220) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2214797333) (lf 963864887183458348) (lf 2214797333) (lf 2214797333)) (node (lf 3959840787) (lf 7600977379558972555294) (lf 3959840787) (lf 3959840787)) (node (lf 1071971074416623758) (lf 1026940570264436826) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056379) (lf 7969669061156398088212) (lf 2056379) (lf 2056379))) (node (node (lf 4228128799) (lf 112159246762060) (lf 4228128799) (lf 4228128799)) (node (lf 34638710399003) (lf 8412679162496524402732) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973385241) (lf 846761398985261082) (lf 5973385241) (lf 5973385241)) (node (lf 3457325) (lf 7969714098252183502870) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 990882088310046746) (lf 1335429)) (node (lf 105014031999119) (lf 126452763508820) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064504349) (lf 837765193840148526) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523571287) (lf 1022435873407041568) (lf 8523571287) (lf 8523571287))) (node (node (lf 11476787339) (lf 3457393) (lf 7231970450385677025328) (lf 11476787339)) (node (lf 2751782949) (lf 1026915279751708700) (lf 2751782949) (lf 2751782949)) (node (lf 55531042086981) (lf 8412697181293080428596) (lf 55531042086981) (lf 55531042086981)) (node (lf 1049465172316979368) (lf 7969633027961332547596) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812111379) (lf 783713205506916382) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 125352782102556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8043708269824413548682) (lf 112158642667596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312605488510795824) (lf 127558113918988) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50029725442067) (lf 95666438012974) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363464596172608782356) (lf 8043744273325080887326) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5704933395) (lf 1022399588314824718) (lf 5704933395) (lf 5704933395)) (node (lf 3227913) (lf 990879888884105236) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3293511) (lf 990906277566218266) (lf 1155205)) (node (lf 1319071) (lf 117656670683222) (lf 1319071) (lf 1319071)) (node (lf 69823216705583) (lf 8043708253324154880046) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810593) (lf 1022418282294476848) (lf 1810593) (lf 1810593))) (node (node (lf 112711552868493) (lf 3375485) (lf 990906280519008326) (lf 112711552868493)) (node (lf 15637881001) (lf 918833285130780700) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 927843783457488954) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 6936651388628737638412) (lf 1941731) (lf 1941731))) (node (node (lf 83417800140907063963435012) (lf 963857187447488517) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403384938639) (lf 6862972508620426952734) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 1035941171509903438) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 7305586271203111387150) (lf 2023635) (lf 2023635))) (node (node (lf 981871590588432522) (lf 918836587491065914) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12416606375) (lf 7600842279266732589100) (lf 12416606375) (lf 12416606375)) (node (lf 1531270608053633044) (lf 1022407285298987028) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326229) (lf 7969822183543728963604) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335889) (lf 3424599) (lf 7674674284960909033504) (lf 335889)) (node (lf 55528894341157) (lf 125353251962980) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564861) (lf 8486484154289517969454) (lf 1564861) (lf 1564861)) (node (lf 1603340847750594628) (lf 936852083230507068) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 113810124955787) (lf 86870478536732) (lf 113810124955787) (lf 113810124955787)) (node (lf 11745452171) (lf 102263037575196) (lf 11745452171) (lf 11745452171)) (node (lf 5436416071) (lf 963872582355566650) (lf 5436416071) (lf 5436416071)) (node (lf 925805) (lf 6936696424625011425292) (lf 925805) (lf 925805))) (node (node (lf 10671562903) (lf 86868935032839) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914660876304) (lf 8486313008707584557086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5302181903) (lf 8456634452) (lf 5302181903) (lf 5302181903)) (node (lf 8523800663) (lf 7969714093854136991758) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478020865789331144716) (lf 927853682350473292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1107989974287171734) (lf 7896125292435443646508) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 118211661586583) (lf 846759199962005526) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178789) (lf 127558113984532) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646737) (lf 3391845) (lf 7674737335355692335136) (lf 1646737)) (node (lf 1368103) (lf 918821190502694940) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 918833285667848244) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 124809335324742) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 3288604689) (lf 117653515763717) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 119852807913500) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 927853681880711244) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 7969822179145682452492) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972959257) (lf 94566926499884) (lf 5972959257) (lf 5972959257)) (node (lf 12148170915) (lf 8486421095098641645598) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434569) (lf 1035953266137808996) (lf 62127843434569) (lf 62127843434569)) (node (lf 25502253116) (lf 6493947549655459119124) (lf 25502253116) (lf 25502253116))) (node (node (lf 34636696870927) (lf 963883575726948359) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576050203) (lf 8486484153190006341676) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311374549144) (lf 1022431474957811738) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260721) (lf 990895282181341206) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 6051252716781923729434) (lf 548869)) (node (lf 4228112407) (lf 1035941170838618117) (lf 4228112407) (lf 4228112407)) (node (lf 11584834533905444192282) (lf 1035922480751755308) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 121510733439179) (lf 1022407286104293408) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 1138699) (lf 3359079) (lf 1044953871543894048) (lf 1138699)) (node (lf 10847144907794660253702) (lf 1026907583170199580) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14161584323) (lf 8043708256622689763380) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 124809335472216) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879456911) (lf 125351036682245) (lf 11879456911) (lf 11879456911)) (node (lf 130304007577765) (lf 981902372551442460) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107521091) (lf 112158642438220) (lf 6107521091) (lf 6107521091)) (node (lf 8523735119) (lf 7969840193544191967244) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877015) (lf 927837189676056622) (lf 14563877015) (lf 14563877015)) (node (lf 12550824099) (lf 8043708244528061857822) (lf 12550824099) (lf 12550824099)) (node (lf 14027448525) (lf 1022398488668962828) (lf 14027448525) (lf 14027448525)) (node (lf 3162371) (lf 7969687075554907602964) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3350935) (lf 990893083426488346) (lf 1335435)) (node (lf 855771900802154638) (lf 9060728916) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 33538661785629) (lf 837765195719196718) (lf 33538661785629) (lf 33538661785629)) (node (lf 8523538511) (lf 1022418281489170468) (lf 8523538511) (lf 8523538511))) (node (node (lf 1155085) (lf 3424627) (lf 990896384243122236) (lf 1155085)) (node (lf 3825606697) (lf 837765192095219740) (lf 3825606697) (lf 3825606697)) (node (lf 125907840344261) (lf 1035926877858742324) (lf 125907840344261) (lf 125907840344261)) (node (lf 893027) (lf 6493920523659648335884) (lf 893027) (lf 893027))) (node (node (lf 14161191059) (lf 810734797835190279) (lf 14161191059) (lf 14161191059)) (node (lf 34637904994319) (lf 6641602572536254922782) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 113258154065998) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 6789068429939049660430) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 918833288956182580) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447573) (lf 8412697169198452523038) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134467) (lf 1022407284896333838) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 7231862348601457147924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3457359) (lf 7010501426313609642016) (lf 188423)) (node (lf 3422855203) (lf 1035947767908483077) (lf 3422855203) (lf 3422855203)) (node (lf 1564859) (lf 981880382318870574) (lf 1564859) (lf 1564859)) (node (lf 120960776274080) (lf 124809335144496) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 918828891648401540) (lf 3506557) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959791659) (lf 1026919677798285340) (lf 3959791659) (lf 3959791659)) (node (lf 118211393151171) (lf 927843785336537146) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056431) (lf 6493947545257412608012) (lf 2056431) (lf 2056431))) (node (node (lf 83572884127876) (lf 981871589111578654) (lf 83572884127876) (lf 83572884127876)) (node (lf 8781505959783715651726) (lf 8043564129339985739806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 117655261069396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 6936669404126758780942) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 963872583764852794) (lf 18143888236557) (lf 18143888236557)) (node (lf 16577405095) (lf 7600869300864496861228) (lf 16577405095) (lf 16577405095)) (node (lf 5973401671) (lf 1022420479438716948) (lf 5973401671) (lf 5973401671)) (node (lf 3293463) (lf 7969840197942238478356) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605869320014184452) (lf 3391835) (lf 7231970441589584003104) (lf 79791760605869320014184452)) (node (lf 99517413499043) (lf 126452763705446) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685090993) (lf 1026916381008625710) (lf 12685090993) (lf 12685090993)) (node (lf 130307766132901) (lf 138003474776124) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7600842263877932630150) (lf 98959536390149) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941055131685) (lf 1035940071326973980) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512069) (lf 981886981804605498) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 990879888347234316) (lf 7315693613) (lf 7315693613))) (node (node (lf 14429708439) (lf 86870479323166) (lf 14429708439) (lf 14429708439)) (node (lf 11879686289) (lf 837756397747126302) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967695) (lf 1026938370301657174) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986683961) (lf 7674638246268285353998) (lf 7986683961) (lf 7986683961))) (node (node (lf 34636831121435) (lf 1026932874152804428) (lf 34636831121435) (lf 34636831121435)) (node (lf 1405154423310975000) (lf 927836088755142700) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1108004270018969750) (lf 124809334931478) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211559) (lf 1044919786011836438) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3227961) (lf 7010483408616565243930) (lf 155659)) (node (lf 105014166282395) (lf 113258154016773) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029098) (lf 7896017207143898185774) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020867820241050) (lf 846764697520144416) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 2885902347) (lf 3359083) (lf 990893084097576996) (lf 2885902347)) (node (lf 15503532199) (lf 810742494416699420) (lf 15503532199) (lf 15503532199)) (node (lf 8338874188302428700867) (lf 981883680853753908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 5903597691702104670220) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940557) (lf 8455946245) (lf 14026940557) (lf 14026940557)) (node (lf 130304812884133) (lf 117656200593436) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698520779) (lf 963882477960216652) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 7674701295563557027852) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458905) (lf 963865983540641797) (lf 12416458905) (lf 12416458905)) (node (lf 31339638579237) (lf 927828393113272350) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432137) (lf 1022420478901846028) (lf 14027432137) (lf 14027432137)) (node (lf 3326211) (lf 6493974571253223391252) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597603) (lf 3227973) (lf 990895282449776666) (lf 1597603)) (node (lf 10625473221738958618640) (lf 1035945570965700694) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12685107381) (lf 7896125293534955274286) (lf 12685107381) (lf 12685107381)) (node (lf 1576329144852725838) (lf 124809335046180) (lf 1576329144852725838) (lf 1576329144852725838))) (node (node (lf 42334217805837) (lf 3375481) (lf 127558114312252) (lf 42334217805837)) (node (lf 12416524455) (lf 963865983540641820) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878448541828) (lf 918836584202731578) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909387) (lf 7231790286609372577804) (lf 909387) (lf 909387))) (node (node (lf 12013756563) (lf 918821194328277022) (lf 12013756563) (lf 12013756563)) (node (lf 105015240155307) (lf 7895981169550786134046) (lf 105015240155307) (lf 105015240155307)) (node (lf 12249124496039062568972) (lf 963883577471844430) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023669) (lf 990873291411587086) (lf 2023669) (lf 2023669))) (node (node (lf 120407194820755) (lf 981883683739484212) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 8486529181489698734110) (lf 103915996881045) (lf 103915996881045)) (node (lf 981902380672499858) (lf 1022431474152505358) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3260687) (lf 7010510426915794632724) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3260753) (lf 6789194540624220913696) (lf 1237127)) (node (lf 12013838499) (lf 119855223881733) (lf 12013838499) (lf 12013838499)) (node (lf 1564831) (lf 95665968021550) (lf 1564831) (lf 1564831)) (node (lf 811075) (lf 1022420481854636088) (lf 811075) (lf 811075))) (node (node (lf 81605370651179753903570950) (lf 3408255) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959775243) (lf 918836583665713180) (lf 3959775243) (lf 3959775243)) (node (lf 7896134315035445444742) (lf 1026922976333430842) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859755) (lf 7674539165976971395084) (lf 1859755) (lf 1859755))) (node (node (lf 1237015) (lf 1026907585385365534) (lf 1237015) (lf 1237015)) (node (lf 62125695688749) (lf 783713205037154334) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898083468) (lf 119854284357716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547829) (lf 6125039686479826386958) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537051025421) (lf 1026922978682372154) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819161239) (lf 810742499382820908) (lf 12819161239) (lf 12819161239)) (node (lf 5839151175) (lf 1022435872601735188) (lf 5839151175) (lf 5839151175)) (node (lf 3490077) (lf 7674701299961603538964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646727) (lf 3539291) (lf 1044938478380875808) (lf 1646727)) (node (lf 125905692598437) (lf 8926511216) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548465) (lf 7600896326860307644468) (lf 1548465) (lf 1548465)) (node (lf 134706081079461) (lf 124809335259198) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1140973581) (lf 102258473926661) (lf 1140973581) (lf 1140973581)) (node (lf 26941055082509) (lf 963883575726948380) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 1035930176393625658) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 7010510422517748121612) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797335) (lf 918828890909671468) (lf 2214797335) (lf 2214797335)) (node (lf 3557187619) (lf 8486340030305348829214) (lf 3557187619) (lf 3557187619)) (node (lf 936862535504150670) (lf 117656200806486) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 206716105588792) (lf 5903633724897170210836) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 2214846487) (lf 112159112429644) (lf 2214846487) (lf 2214846487)) (node (lf 12416622761) (lf 94565516869676) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 1130491477735243802) (lf 5973401673) (lf 5973401673)) (node (lf 3326247) (lf 6936696430122569564182) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 990879889286758426) (lf 77978150488493595035746308)) (node (lf 87421577519247) (lf 117656670355540) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 810743598894448686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 1022424878290599968) (lf 14832853197) (lf 14832853197))) (node (node (lf 11476770955) (lf 3375473) (lf 1044936279760240678) (lf 11476770955)) (node (lf 15503581351) (lf 94563637493788) (lf 15503581351) (lf 15503581351)) (node (lf 55531042021443) (lf 8486466143189543338036) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608659625) (lf 6936615359831718608908) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7674638256168252850316) (lf 774706006252159006) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8707655931444491223180) (lf 119855223881756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 981896877409255500) (lf 13893197963) (lf 13893197963)) (node (lf 1657386792662171728) (lf 990899679556829196) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1269787) (lf 981880385204600878) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 1035914782559600670) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 138003474382860) (lf 5839167571) (lf 5839167571)) (node (lf 3383707) (lf 7231844334202947633172) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3162439) (lf 990896381961420826) (lf 172037)) (node (lf 1297054836503805968) (lf 117655261069319) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 103916332548268) (lf 918829989951537198) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832836769) (lf 1022431475763118118) (lf 14832836769) (lf 14832836769))) (node (node (lf 81000834017453136398098436) (lf 3473785) (lf 1044953873959813188) (lf 81000834017453136398098436)) (node (lf 15637749925) (lf 95665028186140) (lf 15637749925) (lf 15637749925)) (node (lf 56630687948871) (lf 8486421110491804434490) (lf 56630687948871) (lf 56630687948871)) (node (lf 614443) (lf 1044916486805815308) (lf 614443) (lf 614443))) (node (node (lf 46731190509587) (lf 927828393717252126) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015240155279) (lf 774706004842872862) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323589) (lf 981897976920883278) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 6789077437138304417806) (lf 2007219) (lf 2007219))) (node (node (lf 120409073868947) (lf 98964502642693) (lf 120409073868947) (lf 120409073868947)) (node (lf 9002839869819446395028) (lf 1035914784170360862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 127558583697422) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 7674638249566820237332) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204807) (lf 3424597) (lf 990888685782564896) (lf 204807)) (node (lf 29140078338083) (lf 1035953265466703877) (lf 29140078338083) (lf 29140078338083)) (node (lf 105015911243935) (lf 963865985285799982) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 1130507972691607612) (lf 1859779) (lf 1859779))) (node (node (lf 113810124972175) (lf 126452897726469) (lf 113810124972175) (lf 113810124972175)) (node (lf 11611234443) (lf 981886979388424220) (lf 11611234443) (lf 11611234443)) (node (lf 8486466157489704943750) (lf 8043744288718243676218) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023323630321834) (lf 6125039685380314759180) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256777031044749778950) (lf 1035914782559158279) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 62125695672337) (lf 810734799982854174) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523106831) (lf 125352782102612) (lf 44535523106831) (lf 44535523106831)) (node (lf 974951) (lf 7010483402019495477262) (lf 974951) (lf 974951))) (node (node (lf 33537050976269) (lf 102263507894330) (lf 33537050976269) (lf 33537050976269)) (node (lf 1107989974287270054) (lf 837764096207568940) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311441748119) (lf 1022401787874983958) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244321) (lf 990899680093700116) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646725) (lf 3342687) (lf 990896382364074016) (lf 1646725)) (node (lf 8412526037914533249156) (lf 783713199668314140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1515681) (lf 8486340042399976734772) (lf 1515681) (lf 1515681)) (node (lf 9003056068993060733092) (lf 127558584139844) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 2214731789) (lf 113258623778844) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238059478307651596) (lf 113257214492700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638077641) (lf 7896134317226884448332) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 990888684440387596) (lf 1957999) (lf 1957999))) (node (node (lf 3825410069) (lf 981879285692973100) (lf 3825410069) (lf 3825410069)) (node (lf 11289668610479358230546) (lf 918821191039942686) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1071970524325265550) (lf 1035947768579670106) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 3113068) (lf 990874391325884436) (lf 3113068) (lf 3113068))) (node (node (lf 17044242358287) (lf 113258623828046) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064487963) (lf 8486466138791496826924) (lf 33539064487963) (lf 33539064487963)) (node (lf 12691760790363645214744) (lf 1022420479841370138) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522861) (lf 990879889018322966) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 6789149501329412243482) (lf 1597573)) (node (lf 7010483411371519295630) (lf 8926396500) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094124085) (lf 7896044228741662457902) (lf 4094124085) (lf 4094124085)) (node (lf 6107619359) (lf 124809335013408) (lf 6107619359) (lf 6107619359))) (node (node (lf 13624270987) (lf 3482023) (lf 990895283926171696) (lf 13624270987)) (node (lf 3288670247) (lf 1035922479140667420) (lf 3288670247) (lf 3288670247)) (node (lf 97926090784102505085681668) (lf 8486484157588052852788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1049465172316979368) (lf 990869992742436876) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812127763) (lf 783713199668314119) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 126451354222620) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 963883575726997582) (lf 1679437) (lf 1679437)) (node (lf 1657386792527724592) (lf 5682263785514463297550) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 50029725442059) (lf 95665967710213) (lf 50029725442059) (lf 50029725442059)) (node (lf 11363464594523139899412) (lf 8412679154799943008286) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6107619411) (lf 1022401787338113038) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 1044923084412551188) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3342663) (lf 990910675612794906) (lf 1220741)) (node (lf 1319065) (lf 117656200593415) (lf 1319065) (lf 1319065)) (node (lf 69823216705567) (lf 8412643134799017001006) (lf 69823216705567) (lf 69823216705567)) (node (lf 1777873) (lf 846773493613166640) (lf 1777873) (lf 1777873))) (node (node (lf 774698310208405636) (lf 3391869) (lf 990910678565584966) (lf 774698310208405636)) (node (lf 8560118009301034123428) (lf 927840484519739420) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821735768159698950) (lf 7896134307331279798330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056429) (lf 7010438364923710062604) (lf 2056429) (lf 2056429))) (node (node (lf 83418980732527781374738436) (lf 963857190602063902) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458745999) (lf 7527055295275178770462) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629957) (lf 1035941172449427534) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023603) (lf 7969669057857863204878) (lf 2023603) (lf 2023603))) (node (node (lf 981886983952621714) (lf 927843786745823290) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416606359) (lf 8486285994806401679404) (lf 12416606359) (lf 12416606359)) (node (lf 1761367) (lf 792714904921833492) (lf 1761367) (lf 1761367)) (node (lf 3162391) (lf 990893083023835156) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598033) (lf 3178841) (lf 7969822190140798730272) (lf 598033)) (node (lf 88253503491431971867082756) (lf 125353252077668) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564857) (lf 981880383795314734) (lf 1564857) (lf 1564857)) (node (lf 1603340847750594596) (lf 1022431477239513148) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 113811198697611) (lf 94560953008133) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550758563) (lf 927853678659469340) (lf 12550758563) (lf 12550758563)) (node (lf 5973286983) (lf 963872583295090746) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 7010483400919983849484) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429659287) (lf 86870479208478) (lf 14429659287) (lf 14429659287)) (node (lf 11879702701) (lf 810734801861902366) (lf 11879702701) (lf 11879702701)) (node (lf 100949364581849158054887438) (lf 8486484176279750525014) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7986798679) (lf 990879888481452046) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478020867438799912972) (lf 112159112200268) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1107989973884518550) (lf 918828889500385324) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804116066455) (lf 1022420479572934678) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195173) (lf 5903651740395191353366) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384601) (lf 3424613) (lf 990900780410650656) (lf 1384601)) (node (lf 56628003282983) (lf 927828389891653660) (lf 56628003282983) (lf 56628003282983)) (node (lf 4765294659) (lf 7896125296833490157620) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 127558584156230) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5436088337) (lf 117656670355484) (lf 5436088337) (lf 5436088337)) (node (lf 103915460059301) (lf 125351037141020) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 963882476215369804) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 990893082486964236) (lf 7584210991) (lf 7584210991))) (node (node (lf 5973155865) (lf 94566456066055) (lf 5973155865) (lf 5973155865)) (node (lf 12148170899) (lf 918821192918990878) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434513) (lf 1035953267077333092) (lf 62127843434513) (lf 62127843434513)) (node (lf 25502253116) (lf 6789095454835348815892) (lf 25502253116) (lf 25502253116))) (node (node (lf 2080595983) (lf 963883579015348302) (lf 2080595983) (lf 2080595983)) (node (lf 11584834534455804051498) (lf 981879284283686956) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1794139) (lf 124809334964250) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 990896381692985366) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 6493974574551758274586) (lf 155655)) (node (lf 4228112399) (lf 1035941172919189582) (lf 4228112399) (lf 4228112399)) (node (lf 105016045559963) (lf 94566456623148) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439131) (lf 1022408385615937568) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 1006739467) (lf 3408231) (lf 127558114082848) (lf 1006739467)) (node (lf 10847144907794593103878) (lf 1035914782559158300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624729795) (lf 8486430114392524308532) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 127558584303704) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14026940559) (lf 126450682527749) (lf 14026940559) (lf 14026940559)) (node (lf 103915728511117) (lf 1026938369496236060) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107521035) (lf 8043744298613848326220) (lf 6107521035) (lf 6107521035)) (node (lf 8523735087) (lf 990895281510252556) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780629) (lf 95663149137925) (lf 10805780629) (lf 10805780629)) (node (lf 12550824083) (lf 8412643126002923978782) (lf 12550824083) (lf 12550824083)) (node (lf 114912858316945) (lf 1022405085738827788) (lf 114912858316945) (lf 114912858316945)) (node (lf 3195139) (lf 990876590349172756) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7010609509406131847194) (lf 1597579)) (node (lf 855771350710796430) (lf 981902375437156438) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 837765196658720814) (lf 4094074925) (lf 4094074925)) (node (lf 5839118367) (lf 846766896543399972) (lf 5839118367) (lf 5839118367))) (node (node (lf 15944059559947) (lf 3473779) (lf 7969876248729490063420) (lf 15944059559947)) (node (lf 10920724719606218145828) (lf 918829986595848220) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 918844288368394372) (lf 1035926878798266420) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893003) (lf 6789068428839538032652) (lf 893003) (lf 893003))) (node (node (lf 10403111059) (lf 837756401035460638) (lf 10403111059) (lf 10403111059)) (node (lf 34637770711055) (lf 7527046288075924013086) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124497688531386436) (lf 8043744299713359953998) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811059) (lf 6936642382528994508814) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897477251090) (lf 927840488210939956) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 134702859493557) (lf 8486484145493424947230) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 1022413881966198798) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 990882087907393556) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3178833) (lf 990882088712699936) (lf 319495)) (node (lf 2886000675) (lf 1035947769988956250) (lf 2886000675) (lf 2886000675)) (node (lf 12819325103) (lf 1026916379263664174) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 138003474677808) (lf 1859683) (lf 1859683))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 3020251147) (lf 1035926877187244060) (lf 3020251147) (lf 3020251147)) (node (lf 127007486173379) (lf 927843786276061242) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958091) (lf 6789095450437302304780) (lf 1958091) (lf 1958091))) (node (node (lf 810731505810817156) (lf 981871586225405959) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8781505959783715618958) (lf 8412499010814847860766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 117656200593492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 7010456380421731205134) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 963872580610506759) (lf 33537319477275) (lf 33537319477275)) (node (lf 16577405079) (lf 7896017206044386557996) (lf 16577405079) (lf 16577405079)) (node (lf 7986683991) (lf 1130506870495608852) (lf 7986683991) (lf 7986683991)) (node (lf 3326231) (lf 990895282047123476) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187975) (lf 3440987) (lf 7674692299359418548256) (lf 1187975)) (node (lf 125905692565667) (lf 126452293746695) (lf 125905692565667) (lf 125905692565667)) (node (lf 12685090977) (lf 1035923579323858990) (lf 12685090977) (lf 12685090977)) (node (lf 134705812644037) (lf 127555966099516) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7600842271574581174406) (lf 98964972404764) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941055131661) (lf 112157702848540) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 8486529196882861523002) (lf 14027399367) (lf 14027399367)) (node (lf 893005) (lf 1044923083875680268) (lf 893005) (lf 893005))) (node (node (lf 7895918115861830975622) (lf 783720902088310828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 797232803100295312) (lf 7896044219945569435678) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 113813078204559) (lf 1026938371241181270) (lf 113813078204559) (lf 113813078204559)) (node (lf 25233899608) (lf 7010609502809062080526) (lf 25233899608) (lf 25233899608))) (node (node (lf 2214846491) (lf 1026932874287022156) (lf 2214846491) (lf 2214846491)) (node (lf 1515701) (lf 927836089694666796) (lf 1515701) (lf 1515701)) (node (lf 1108003719927611542) (lf 138003474464790) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227943) (lf 6125039690877872898070) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 7231844337501482516506) (lf 286731)) (node (lf 88521357582479) (lf 113258624172110) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 8043591159733843034158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020867820175514) (lf 1022420480244023328) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 5033385995) (lf 3391851) (lf 1044936279626022948) (lf 5033385995)) (node (lf 11745419427) (lf 837764092583575580) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 98963563380788) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 6124958620587021942796) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879587985) (lf 8926511132) (lf 11879587985) (lf 11879587985)) (node (lf 130304812884109) (lf 1026940568519524380) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 963882478899740748) (lf 13758980235) (lf 13758980235)) (node (lf 16040714415) (lf 7969849200743446724620) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563942553) (lf 963865986695086126) (lf 14563942553) (lf 14563942553)) (node (lf 31339638579221) (lf 963857187447930910) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432081) (lf 1022425976460066828) (lf 14027432081) (lf 14027432081)) (node (lf 3416479) (lf 6789122476433113088020) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 1044938477978222618) (lf 7158066364012550996100)) (node (lf 1297054836638056472) (lf 1035945571099918422) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 12685107373) (lf 8412634127599762243630) (lf 12685107373) (lf 12685107373)) (node (lf 1576309353374924830) (lf 127558583877668) (lf 1576309353374924830) (lf 1576309353374924830))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 7674737355146901635140) (lf 80999653353768227677749252)) (node (lf 15637749927) (lf 981880382318559260) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 7896125300132025040954) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 7674512144379207122956) (lf 909355) (lf 909355))) (node (node (lf 14161240211) (lf 927828389891653637) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155303) (lf 8043555122140730982430) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082829) (lf 963883578411368526) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056437) (lf 5682272792713718054926) (lf 2056437) (lf 2056437))) (node (node (lf 102815008776331) (lf 1035926877187244037) (lf 102815008776331) (lf 102815008776331)) (node (lf 6936804533563976614036) (lf 1026907583976079390) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 1022435872199081998) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293455) (lf 6789194534027151147028) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3293521) (lf 6936768493214165762080) (lf 1368199)) (node (lf 11476983971) (lf 119855693938778) (lf 11476983971) (lf 11476983971)) (node (lf 12819226783) (lf 8043744282121173909550) (lf 12819226783) (lf 12819226783)) (node (lf 811043) (lf 1022435875017654328) (lf 811043) (lf 811043))) (node (node (lf 81605370723245044590043142) (lf 3441023) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11745468587) (lf 927843783054671900) (lf 11745468587) (lf 11745468587)) (node (lf 8486430125394151096454) (lf 1035930175722389562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056395) (lf 7969687071156861091852) (lf 2056395) (lf 2056395))) (node (node (lf 10256524826167014998022) (lf 1026907585519583262) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695688745) (lf 6862999530218191224862) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695823) (lf 119855223881812) (lf 1695823) (lf 1695823)) (node (lf 16443539636) (lf 6493974567954688507918) (lf 16443539636) (lf 16443539636))) (node (node (lf 18143888187405) (lf 102263507779642) (lf 18143888187405) (lf 18143888187405)) (node (lf 16577454231) (lf 7600896322462261133356) (lf 16577454231) (lf 16577454231)) (node (lf 5839052823) (lf 124809334915092) (lf 5839052823) (lf 5839052823)) (node (lf 3522845) (lf 7969849205141493235732) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187973) (lf 3162463) (lf 7231979448788838760480) (lf 1187973)) (node (lf 125906229502117) (lf 8456634375) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548449) (lf 837768492375031860) (lf 1548449) (lf 1548449)) (node (lf 9003074085041039229124) (lf 138003474792510) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 2214731791) (lf 102263507337244) (lf 2214731791) (lf 2214731791)) (node (lf 33538393350157) (lf 981897974504865820) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270277) (lf 1035930177333149754) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 6936768482219049484300) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410071) (lf 927836090164428844) (lf 3825410071) (lf 3825410071)) (node (lf 3557187603) (lf 837756399626174494) (lf 3557187603) (lf 3557187603)) (node (lf 8781587041621250719886) (lf 8486529214475047567450) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 25233653816) (lf 6936651393026784149524) (lf 25233653816) (lf 25233653816))) (node (node (lf 34636831121423) (lf 112158642372613) (lf 34636831121423) (lf 34636831121423)) (node (lf 1531963) (lf 94566456393772) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 1022413882771505178) (lf 5973401625) (lf 5973401625)) (node (lf 3408169) (lf 7010483406417541988374) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1044923084815204378) (lf 1138821)) (node (lf 105014032031895) (lf 119855693643860) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548349) (lf 7527109347266800336942) (lf 1548349) (lf 1548349)) (node (lf 14832845004) (lf 1022425977802244128) (lf 14832845004) (lf 14832845004))) (node (node (lf 13624254603) (lf 3408241) (lf 7674674293757002055728) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 963864884028997660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55530505183301) (lf 963869283820683316) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108541542600) (lf 7010402336126691033100) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 774706006386376734) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486540) (lf 1035953265466703900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 1035940071998275660) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792662171696) (lf 990906276626694156) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 32437673631771) (lf 1026916381478387758) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661720085) (lf 86868935475230) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 127558583681036) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 7674566191972782178324) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3227975) (lf 990899680496353306) (lf 303109)) (node (lf 10805829785) (lf 117656804786262) (lf 10805829785) (lf 10805829785)) (node (lf 1564735) (lf 927837186387722286) (lf 1564735) (lf 1564735)) (node (lf 1810641) (lf 124809335062566) (lf 1810641) (lf 1810641))) (node (node (lf 95117487743115) (lf 3187075) (lf 127558114377796) (lf 95117487743115)) (node (lf 12416589993) (lf 95665967710236) (lf 12416589993) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 918836586081779770) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164704931299370) (lf 5682272791614206427148) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 29139004497941) (lf 86870344761374) (lf 29139004497941) (lf 29139004497941)) (node (lf 96218744414351) (lf 774706005782396958) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 8486529207877977800782) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 6936651389728249266190) (lf 2056439) (lf 2056439))) (node (node (lf 120409073868939) (lf 98964973010996) (lf 120409073868939) (lf 120409073868939)) (node (lf 9002857884217955877012) (lf 86869875228702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531272257522516036) (lf 1022401787740766228) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3277077) (lf 1044931880505704468) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204805) (lf 3490133) (lf 1044931881311010848) (lf 204805)) (node (lf 29140078370853) (lf 1035953267547095140) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 963865986225324078) (lf 12819226783) (lf 12819226783)) (node (lf 1859747) (lf 882808887701962812) (lf 1859747) (lf 1859747))) (node (node (lf 113811198713999) (lf 86863432089605) (lf 113811198713999) (lf 113811198713999)) (node (lf 11745452195) (lf 1026922976333217820) (lf 11745452195) (lf 11745452195)) (node (lf 1646665) (lf 8412679170193105797178) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 6493974566855176880140) (lf 1941613) (lf 1941613))) (node (node (lf 10256777031044682629126) (lf 86868935032837) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11215841098488869093392) (lf 7896017198347805163550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5436465167) (lf 126451354222676) (lf 5436465167) (lf 5436465167)) (node (lf 974935) (lf 7305631307199385174030) (lf 974935) (lf 974935))) (node (node (lf 10478020867438799962132) (lf 102263037575175) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1107989974287270038) (lf 837764097147093036) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804250415303) (lf 1022405086409916438) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277089) (lf 7674737328758622568468) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253521) (lf 3514795) (lf 1044939577892519968) (lf 1253521)) (node (lf 8412526040113556504708) (lf 810734797835190300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1450145) (lf 837768494254080052) (lf 1450145) (lf 1450145)) (node (lf 9003074083391570215076) (lf 1022431477910601798) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473613) (lf 113258757996572) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238057828838834188) (lf 113258154016796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143177) (lf 8043708269816829296716) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 1044931879968833548) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893717) (lf 1035922479140667397) (lf 5972893717) (lf 5972893717)) (node (lf 1482931) (lf 7896125284738862252062) (lf 1482931) (lf 1482931)) (node (lf 1712209) (lf 1035947769519194202) (lf 1712209) (lf 1712209)) (node (lf 25502253116) (lf 1044917586854330388) (lf 25502253116) (lf 25502253116))) (node (node (lf 34636696870935) (lf 963883575726948357) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576115755) (lf 963864885774172204) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384969) (lf 1130506870898262042) (lf 14564384969) (lf 14564384969)) (node (lf 3457327) (lf 1044923084546768918) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3211583) (lf 990883187821690906) (lf 1138823)) (node (lf 720663361889681550) (lf 8456404997) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 33539064438813) (lf 8043618181331607306286) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523571279) (lf 138003474546720) (lf 8523571279) (lf 8523571279))) (node (node (lf 11476885643) (lf 3539313) (lf 990895284463042616) (lf 11476885643)) (node (lf 3825541159) (lf 94565516541980) (lf 3825541159) (lf 3825541159)) (node (lf 97926681079912863791333380) (lf 981883682330198068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541313192) (lf 5682263784414951669772) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10134659219) (lf 783713205641134110) (lf 10134659219) (lf 10134659219)) (node (lf 26941189349415) (lf 126452293746716) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921925) (lf 981897974504915022) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 5903624714399380570126) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 95666438127662) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996995733) (lf 8486466131094915432478) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107586627) (lf 1130488178395004942) (lf 6107586627) (lf 6107586627)) (node (lf 3293449) (lf 6493992585651732906004) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3440973) (lf 127558114033690) (lf 1351813)) (node (lf 1319057) (lf 117656804900950) (lf 1319057) (lf 1319057)) (node (lf 69823216607263) (lf 927837188266770478) (lf 69823216607263) (lf 69823216607263)) (node (lf 14564335777) (lf 1022420481317765168) (lf 14564335777) (lf 14564335777))) (node (node (lf 918813498284261508) (lf 3416479) (lf 127558114394182) (lf 918813498284261508)) (node (lf 1400875) (lf 98961684070428) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 8043708259921224646714) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941707) (lf 990874390789013516) (lf 1941707) (lf 1941707))) (node (node (lf 83418980840614172431630340) (lf 963857187447488519) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010555477762724118670) (lf 7600842271570151194654) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 113258154295374) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 990874390923231246) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952621706) (lf 102260219002885) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819308711) (lf 783720900679024684) (lf 12819308711) (lf 12819308711)) (node (lf 5973401683) (lf 1022413882368851988) (lf 5973401683) (lf 5973401683)) (node (lf 3211543) (lf 7010609506107596963860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335897) (lf 3211609) (lf 990893083829141536) (lf 335897)) (node (lf 88255274378863047984037892) (lf 125353386295396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819243169) (lf 981880384734838830) (lf 12819243169) (lf 12819243169)) (node (lf 13134568224772871192612) (lf 972880880249536572) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 113811198828687) (lf 94566925828124) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550758539) (lf 112155823800348) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 8412697184591615311930) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 7231844329804901122060) (lf 7584194605) (lf 7584194605))) (node (node (lf 10671546515) (lf 86869874556933) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 810734802801426462) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 981902374027870294) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781975) (lf 1044923084009897998) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302559) (lf 112155823800327) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 918828890439909420) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068102) (lf 1022425977131155478) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260709) (lf 6936669408524805292054) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646745) (lf 3457381) (lf 990906277968871456) (lf 1646745)) (node (lf 10846892702916925472774) (lf 86867055984668) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5033730115) (lf 918833287546896436) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563297027211302) (lf 1022435876628267088) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5436219409) (lf 117653515763719) (lf 5436219409) (lf 5436219409)) (node (lf 103915460059277) (lf 126450682986524) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 1026932871938080844) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 7010609501709550452748) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268893333) (lf 810743599364210734) (lf 10268893333) (lf 10268893333)) (node (lf 1532083) (lf 918821193858514974) (lf 1532083) (lf 1532083)) (node (lf 62127843418185) (lf 125352782200932) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800639) (lf 6936669407425293664276) (lf 8523800639) (lf 8523800639))) (node (node (lf 4228112411) (lf 981897977390645326) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455804051482) (lf 981879285223211052) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6107586635) (lf 138003474497562) (lf 6107586635) (lf 6107586635)) (node (lf 3162419) (lf 1044942875756363798) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p34509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb743a592138b4a169c017451b8916146c01185aca4231bfc33e520f820e1584196455f8abe121c267432d813a038a195c32d06560f52906c04b009e0d0a905c6e504b60bc2904c37f08a64622903c0510bc1481632b86cd04ea0c52901cf111fa2073c83a40a38a2a036c051520189d213bc24651ff8386073c76851fd859247ee21d87071fa5450637087768fe722743f950dba00e3e340e48ed6a0df0b2486d501da03a3ea40e190489fa71ddc464d1411191211644e88449e273f4c78981cf20ed3c2e01e803b00823b6e7e5906f039e3c2a764c8131db6072480548138386073c76447958f2a204a43fc399100b21fc44e8804a3f33d441ca8f1e902f205c39551f784b638a28fac29b1c7147ce22283d4a3e30dfc1ea51ef913a21fa8f6c6ff0cf51e6e455879b00c947ae428822d104a1f628e6d1cd00c9473e03291cf04b947a63708649076a0ecc12984170cba479e3bb91e590fa22cc46051d58306020a197c32f052d217642e87bd916e1ef20c6c18d23a9228e45f88a30e55476e11687c1a3b61f023dac8b90f69478e5e6841d17ad47863ea8234a27304640a847a3a2721e8a8efc04d009e0f72452c8b3114a1caa8eec7d10f4f22dc3d351db91561f528ecc8b90f45475e0c791d5821e020a8e9c421083a25a28e8c1110105214e42985b8a39f003c3cc479d80ca1e7443051cd8f3622ac42551cb94ba297c04141bf820e020a0dec1bf004606f28e4c2c5084210028e3c5a3091213328e2c3dd07aa049c0c18166a3870a8412e481b9036209c436485b9166216a8e0c1130105441e0cf9106a37f209c40d51bd86ba0d12445c89d11152326464881323771e0c39183fca37343fc45d51b78e2e0d2c1a051518c9645428dac10501c546ce16c916ca36312d433d51af9fa2074483a514f86fe453a8d6c5090a85431e2788082a18b1dcc8628413218e0e141c391788f9322dc3e451ab8fae46a63ce8064a18b1dcc36982dd05be43128d3c7d5101b22ac406481190e620428d2c6890d3922460ad80828d6f224435b51758ee61d241c2838722ea184a45ec5a9005d1e3e3c788bca34715e438d51a186fe45623cac79511761dda8cfc50f0da9467606f857090c7232c43150c38ee606dc28c90c323371dcc16f81b7082546662658698a1b31dcc86c5197824e06ea8cac2df035e464e229916aa29b1dcc1bf914ca3230f7c1a58478a31f112486ac77321a946360b28220a3171d8c2f351578ee6455a8c4c76302ca0f722f2c1650bc3179439d85e0a30f1454288802ea30b1dd48c1d15523031d6437f87828cff192c33f517f8ca61c2c265875f0d2145f6284911ea2f70abc1548670911b194c32b829690d71e5444686b68f271e4c4354865917e21928bcc51922e945de05081b522eb145c01750ed8ee60dfc876450f8a1e142c01751738142122c097802ea2e32224467516f8caa195c017516d888a45ae3b9837f082945a64618841913a21028b3c6df0af213f4056852aa2cb1c5c8b1c8bd117e225a8b0d0c91129447e378911ea2bf1be43c1515d81be0b6422a8344a2b71944377911ea2b31d8c0b283d6a2af06cc8685155a28223228a9c7490bcd22264598888911f223c35b5151896a19fa8a7c6c90d8a43b28a6c4530819452e36d8774a293168c3b181650bcd451e2bb8714a28b18d4112514390c6450646588ba8fef22743fb513f81d2039c011807702cd1e76449879ca27b0e0c3a5812b07ad0ee624084ce8667013c3418333052d0ebe01f82a9049609d2183c3af0e6a0ee205ec03b060e02f289dc173023604ec11787b5227322e43e941a98b4618320d3c1a9001a069a89bc0f50455049609281230e9544d61bc840ca2671d8c0b3513186ee0f5a34cc7610d3144be39e87490bbd44b682b82a520c144ae125827304e244a63a683b2a24f092c139512580a2121c28484cca2470aac154831285c3093c170512189ca139c2a1511f8ee60b4c36a511d8e16446e28486d4a233013c1568082828704840a15117854a0f9288ac1210312050a889c05109d6020a888c03b221f04841d48142a21b1f7405f910b8de20c4a3eec03b0179003e45c87dc8003003c000825d0dca098241ac8b7106944262c68082a20f100c39486028f23096c2128790a20b13d4041477da20a1df445d8795102622841fe86b30e55441635286a90e560ff440bc8a51166205a873c1b3089243ea41fc11f02911fc63b890e68f23126c05686490cbe21f43c887f1107e437435a852ca2071c3c2ba5101835a06c401750d38b461dc486986130a2e133a87fc8cb10250a261c083e905120f5211bc23702b6089287ec165044d430e3a48612a147430c30950a1a1423bfc29290a2a1f71dcc169842f0821437637590dca1f310cc23c50f78b2e04e42dc50f582ca178a879c379076d19be328866ea1e31d8c3a546118ee2143430850ef86fe1d2a876c445081943ae251802ea1d31dc42d190e78a26182a872c77121a5438e37484270eed43863b9837f0819437e4668815917e205286ec0ad05ed436e1b583fca1b30dfc16c840ca1af13c434f48478f4e22dc42350d586fe103a869c51321a3168c30950cf8d6e2334447c8bf111d43363738776a197069420050c991962322863c6110e92104a862c611218716a42d5802e8d33194c38682950d211a5e34b80810d31) (ReplayFast.packedGroup 6 0x4e41cd52ed86fe111420752eb8856488a974c4ff0a594b9e09c85baa5cb075c09c8c88a5c70a541ee52e1824e059a96fc2c921954b7605681daa5b702b496cc13903b54b5e03b8144a5ab1c2c3af84cb0d154b4e09c8b20a5a3096c32e512987ce0ddc89452cf883a41ba93dc42f24f54b363aa88a4a5971aa420152c988464502963c6a90eed4b161678316a5870b3c1a252c18e9a1d2a95fc2cf0da94af60d28402a57711d41eb4bdd8dce2f72600c6e10dd2300295cc26f076d4ade1bc92152269489e3a69226909f1ff442752b5a42a104a959c42316414ac63af874aa55f1614956c50924d31c2c93452ab8e9a19ba954c091005d4a9e3838c66a53b111c94e45b78bd616da952c6e908560bc2951c26f0ce12f763748bdca54311b41a2529f85be104294ec2d924cd4a6e2148778a5331e8445d51aba35608aa94bc6d3062d4a56214842318ed4a4e214842b17954a4603d84a8a51f131c017528d832e0ffa945c37907654a2618686d4a4bb10a492e528784de4a163778676a5071a9c3ba528186d6100a93fc70f0da949f62ca85b6a4f70b4c206527986f21d2a1c7c85510de22942dc838f0ed549de46692758f1e1dd2939c6e10ee949c604d80e8a4df0b4c933526d812a1f7289cc50d227149ae46287cd03b149a6265856aa4cf10b489a5265890a129a931c44724594986413884aa4bf47bc32d525d8272075a92dc5e90ecd49668aa8776a4af09341385255827210a42dd92538eee494642b88c4a49f1074925524d89021332925c77723720ffa924c1972385491e348868b055e1a82068c2db01a20d12922c07f0b46439425f85f70bbe1784921c127226549062148776a47f228491ec76724772164456523985b20d2291bc3df076148d604c80e0a4671e3c457523185761a7a917c7fd0f3148b616c840ca45702640745229824a051a1acc7990ffa0d62883c6e3220d489e13783b0a44b450c3bb52238dd21dda910c29f11351ea63c387a8a43f1ef43c6521d8132038a90cc127037148462c285090ad548161b0835f010547b632d85b710ae22028e2c6e70ee9470e16484230eee46c68dc8400a27f041c073513b895e19ea89cc6150c1544ae1b283630105443e3cc87fd06b544362d1860aa20f126c32d44058592101287ac2b90d3d434e08280e68adb1b1c2b650a389021342465c5eb0ecd22fe02592189173194490248b789fe441a459d1df238922c60e1913a91571dc485148a9807e44aa453c03b221922863ae91b0913b0144869489b8c964842449c76321e9204e0e88812910b011489c432f8c9647b215bc04f065d063615b818c90fb00dc8e1487b809a44fa43bc189221d08de22682368cb7192432d413b806a04ea33dc64b0cf5097e01b825e84c300dc130425d806e097224fc039093d127601c849c894300e425040b3806602ca057c033015d02c601980b0816b00cc05a4153808a054a0a8c04502a1055e022815682ab01140aa414f808a053a09fc035027d032e02180ca819b010c06640cf8086033a140c04705010a0e023828284ff011c13f4287808e0a1a131c03704c50a160238284827b00d409e44b9809212e225dc049097512de02484b6897b012425e4875917e21ea3d0c8cb0f4121664658884909b232c42c478991261e22417c893105d1fa644987e88fbf224c3ef47fb91261fea3d6c8930f5920e6449884c906f224c41c482d915620b23f3c8ab0fcd209e4558836900f209c40347f5904e1fd23e7c8270f9d215e43b8856908721dc42147cd90ee1f3235bc89d0d6d21ce44e889a90df22cc45848039166200a42ac8b310a92146459887c904b209443a4833904a20ca41ec82510a120ae412883c8f3f21cc3cf47fd90e61ff23f5c8730fd51f8643987e08f0f22e43c3481d917220aa1bac8b706e91e1645b8784900322dc43747ff916e20723f1c8b70fc51cae454872a8fdf229c39547a191421caa1bac7ff06e91e7e4008374854f1fbc15340658f4201923ccc79f00c91e5e3cc80648f1b1e5c03240158f1a00523c4c78900291e2e3c580148f0f1e1c00a521b8dee19f6325867c8cbb192432e465f8c92197a3c8c6eb0f21157e028855e865b012c19652018caa48028dac04b2369471e02891c6a2670134899433385560cca05ec10b017945ee328917a877301441dc515d8e1e4572868c77121a106a63b881a8a26b1dcc89a51278552449a88ac03d2229050e01e8142a22306248884297809e0a5a268c05109a1135602884d4899f014426744cd80a21332269c05109a509ce01f82728c1f1dc4307460d8ee2183220ac7730829184e3b886128c171dc430540c38076030a05fc03b017d094632b8250891b19542464149807a05220a2c03d0289039602580e481d3012c07446918ca61a4241fc03d107d059e026816681cf012c07340e180960382071c04b01c5030601d80c0818b00ec0624147807a051a0a5c03d029519c632886708ceb194433a468f8ca61a3a346c6530d191a2e329868a84e300fc1384279807e09e213ac03f04e909de01f82768953010425444a78082129a256c041095912ae02084aa881b1dcc206440f8ee6103a208c7730821104e3b984128ce7194433946778ca219da907c04b241d2236027888c8f0b1e1400a521981c2026c90bc09d0da91226268865509121d2a90ac6cd05be)) (q (ReplayFast.packedGroup 6 0x8c05f540f82da0542a06c049008a377aa05c7390e8a178aa04c0d50ae1501e3288657056a09d2a02c2b5062947b6371849b23d9385670a85b51c35500e3288655095523ae47388eb0105238647088e30105500629984ed09514fae01e93eaa7ff1ce43a386530cae0f5c1ec8457052d4ff67178dd3072a39429fdc18902954fe614582bc9c17382c55f53f7919a20541ff53d38f364f4a9fad22f06ad4fce1d78340a7e306c40d6916ea7df0acc13a4e0b9c1638141ca8db8a7db0aac14b53eb8242024c8b753e98df24f9e3a98782a5471d3495151a589d646923cec79d0be94f962718553096e49869308582a7c71e644089116a7c31ae4360834490c320dc43053df875e4f449eec6ef0cdd463e216918ea7b706142ec84e90bf5469615791a4a7b3120425553d78a2615c29eac5db0bba1d2a9e9c7d504654f461258270a79f0dfc3b083d6a79b0e1416e840ca79737cc6c581c9038a370c7068187028d4f2633b82b50cdd4f1e37684a30ced4f163788318a787040c91a53c1809a012c1135157a2ae2ad29dfc449277706cc8ba93ba917b1b4c16e88bd0c154ef628686150c1d4eee0d993b9082945d63a49174a7731b4c16e82df11554ede24d8842a76b1d7c95b48a18c9622828abd157156d4ece0c08166a763450c301513ba27615aa9d7c775275348cc3b353a58cf61d9c25785e90bbd4e8e25785770ad548fe37d864b247d216642c88baa723230c4398714a2eb184c28c9174a2af1be436d939122ae4e8c55785130ea64ea43a493a4a757168c2ef53a98a264ea420b8777117643243c18437275e4e9630993a5036e4eac55653af91c2238c2d185a90b562ab43148a750366105416e82df005d4ea6289919b27564ea455653ad84ca4e129d5c8e111c6168c87281b522de4c029d4d19b11c2238c9d285a90b5600bc16e90eca74b184c0d9862914e94e8e36d87751186222c30d8aad274a4e8c55953a58df2186c55693a50e76238c47085a722ae230c43986db09961c542bb926925ee461a9d2c61b155a4e449d493a515654ea630d8aad1186222c9d1c7590c464e8c53a53a789961d7c2ef51578db64e448ab8aa8a3c31e6c8f053a58ca64c028abc8e111c61dcc312861f0c562ab45578a750b46455c0d986d30d9614648ba84150e9610dc3af918515654e463a98aab0e661cb436d877511862304445886f27222abc30d86230c3e2ab453a8aa927462acc265925b0bbd4e8e44d827b24114e4637c86db0e661dd445d90c90f0610dc460886f118621cc44587350e5a44e49c88aa6a743455c0d986d308294e463b387690e2a17a42f583df0af22ab455485df07aa09ec9c852778db649da9cfc09308214e760d9840ea7370a4c017511d8ca64472877c77321dd4e66169842f21d94e5e3a6826f272b10cc1d85393852e0f529bed37d0cb94e4625784cb0cfe2aca9c7c3770ec60f5a9c6c7830d5e0ff22d8c80310de22941cd85b10ed54e2e3b4886f11312206983878290d347bc43448438cb6149c4218880a7131d843a553758df21d4c9ba8782a70f09bc1b2c31306320d9405f51ad8b0a46b291bc8d1119e47bc437865d0ed2094c91b5379a6f223429c2c37921e60ec40c48144a70709bc377831290eb21d444b5381a652233a9bfc65d0ed24df643a88aea4bf497c45a537ba1921e0a44fc7f5113d4de64398716a6ef10743bb52a38dde4a8a95bc773256d4dd68b0871482b300a40118159261d4dce1ca825ca6e31344266912525e94dbe0938167042e1d841c0829307a904a609581290e954db604881010fba02fc99b80e126d7142438792bea6d30a449b3c70d068115360dc929d01c115160c285d902cd04fe08c813e8a83153435f85448a63150429886d4a3d703f48f58582a6cb0e1416e84128f7304ec1f288110f714d8e0c38144a23712ac25386ed22354d863de87e3029e09fc0ef831d01c1198e01980f90f1914d6331853509511a1634285d709a14d7e08d81c302794d761d481468f8f1d3433b457390561f1a2b6c56d0ae5134e27584d2a65b1ae43638548a57f1bc495f51538db64cb229dc76302ca454c8c4452f8ec21c3414a868c87b714bc29d86d487a70f6c39e83d2a6b727d430f8a16a6b304b4049840903814d5e096874aa6ab046409e535386ee1d2a126c24d04e94d463348274a69f19ac350400d82760034057534d824205129a5c3c7077a1d2a9a4c66b09554d1e3b185e2a68b046c0e4813ca687024c05f5341813e06ea99fc261267b0a0c3f187daa6771f843dc5339870600ba99bc0910202038a8ddd0c921fe46ea99ac7470e720f62999c78321be0ff2998c5130c254cbe1588274a65b45943ba532b856609ca863c041218d004e8d480650f8620ac0a98013096d4ca64378768a64f1a8c3c153258f4222b2991d1e50cb54c8608e814ea63f03c40779052a63b022c066531b81fa03cc7a74fa5806a00e401b8fa4a6331d8434853178e0e0b247e9531589c63a0a989c24105054c462ce85951a9d4c3e90985e2a61b1d648c09171065d4c2e3a485e2a1471394851530985a21b52983c86f119d4c16120825ca6070c0c1394bf38dc21ba45f953018ee60dfc87852ff8316052a97ec2d308214bee05681dc84ab0db412a839ca5f30e1c20952f78e160a4c34852f58e161b52979c09303754bc6401839aa5df) (ReplayFast.packedGroup 6 0x356a9c5d38b0e2d4e7e01282d106c902560618095273d4c1e98393e8aa4f482ca92c7f5118d496692c8782aa474ddc8dc92cea51b0dac20d928ca56b1dcc95a400389ba000aa90c2a328a5446e272911a917b0b7c45e54478092511a3dcc1750f7148563b992148913014424455138e9a544aa7bc4e329ed476e08e91daa89f05b4a275389911a4e22426c5eb109952ae0b694aa82b301c40ac48b98d7622e2458c035116122a615488a882a705c40a951d1809a47429cac3e72729517e0ba945ea8e303cca38545d81ee5172a3ac0f328e94b0632892c0aa3f0abca52546981e651a2a1ac29b28694dce1519372aa3b1d543b454f9856a53e229ac4f50a694d4615a9350a69f0ad49a7530585364c12a8dc6d90cb54d760c4935c91431c04450468589ee1a1297bc76125ed4c0e1589302a63f03cc98f531b81fe4c6a910c75924412f7636d8bdc98031b6c600489b8eb2226a442c16b11090cbe3ac832e856f0aac15b4877807a21da552d157154921860808860a8c70244a315519830e4d329ecc4e527b1507e080941eaa2f13bca0152878e9a4a1a926c4e52499157e273855e877313941dc5127807e449aa8ac70f01be0d22867c64b219e4602a73c37d29cd544e13792870a7e4f12a88c27b07a9543e8df88c70ef1543687f83fcaa17206c20155098d461aa4999550786ee0f9c9cb5505856209c2a81c4f505721a821d5c189075552e627180ff0f19529e08680c487570eac09241538b9604740a9486181224cdc38780e08beb1c3c91a40138b8a004c43085f480271714a5340038092172c0099447000652e2955c271255609caa80c24104bd53fe16d833b242d4e6e027939aa9fb155c10180cea9f71afc2b854f98cd609d2a7bc5570b0553d608594c6a9e7041491a54f18d921b4c2ba54ef821a14e49a154ed8d721b2418954eb8ff61f5aa74c10701c9030608680c0a20b0ae488240a18142027c36a54ad821a52b2a73c37b005d539645594e3836a00ba8e8c18123a149e63b99278a9c3041445f452789fa149aa6fd1630e354e561bb9394a9bb139c2674347868e2e8c5c6861917550d1e1a38d2f0c4235821a3c6270c3a34d219fc3470d920cfaa6dc2cf06ba4f8418b54c3a986150aa6cc46307ad535e1338250a9ab230c8f7865ea9a7040c90e54d18e760f5aa67c37f24f553361f39130a9971cd41eb526386fe11bc93154c98212531e04987dca47f1d742f5923ea98b1b6c9bb54c38de21f742a0535589be11f42a9947ca24b05ac9aa50a38ada428ca4891250e1615c288dd24d0902446a060c53701815306266947909a14d5e0979356a97f021c07680b0a97b11f4a4654bb8aa65232a5cc7c302a552de120827ea96b00e426f91a8a96713a40415471811651c2a58c04923c152be2738563099952b629b80bea8530434a1454ab83860784116431b872a513a188c3110d820c6aa54c38907c915ce2b984baa94f154c25b538980520a5c1c19388a94b1a0c34f54a384164db23e0c7c1046512ae27884aaa94313ac268549f8b9217d2a4ec27127ba09d2a4dc4ef0bf5526629f80be83230644a4bc4f70bf5525608480bea92704243ee52c186ee4b02a48c48109ca129aa47c0890161523626d84b6a3b705b40f091db02a1522e40887c4a913082497054878252059aa42c3c9079e1d2aa41c7d3046952060488101017d51fe10a9466a8fb173c25b4965856a444a4b0c96512c2020aa25c1212895006600c80210105005e00b801f010504960928144801b4764006547b890612a2a3cc70b0d194d7e0b9935ea8ef025404b86d4a8eb155c0f880cca69313c49a45473864e032a9e8c2a927a151c62aa80cca8df07d498e413d806a04f2a36c20f26d92b1656b841d158951ae10c9234a8d3021c29280b2a8cf0614970546594fa2a0c30f8a8aa8c704043ee45618ac2159436a484d8eae16543b588ad109a1742a30c4850959517e08d83950275517617680b2a8b701f403f86890d3d4d3e278934ea8b319a41d75457808e51563cc945390220f92a28c7eb0505513e15183e4a89b009c072544b83160512a24c297004a0382a23c8372352001425b53d381f64f4a882c1132209511601c84e123513a7e04580ca87570eac9fd481390263a7c0e38ea8a8872a2c53c843b14e951062e58de89c9b448c15b83d69b8302648b74dbb9b76389472683971b8150fe0778daca87b36e40bb8e1aa87705ac08c814ea87329648c08a5ea86f1ce43a38213041e0f728fad1f51c5d0046008825ca86b0e5c9824dcd82f605cc6e6413da3521edc09e543382020244070541382f204740f09413045550ae3288657285609d2a18c03f00760c626f8ce4d038e37c2997c6510cae4cbaa17c145076550b61d983d71b8b05fc08f81449b7750b46e283911b7550b61c983951c5150ae03e826b029550a629c80bea39f09048e74db7a85207440e38db6a85337140e18df4a84f03d407e8d90801b1ed40064d8d8a7e12b26c2cd851b1a073c6e24d8583a23612a12c01f00ce02faa0cc7390e8a177c36186cb0ad636e470c8e171c363854a0c542387524fbaa10d4110289507e04880e49b0b074c6c2541d9c920a7471c541b9c32070c6fd54198aa6171468e5417830e052a42ec15110ba17d29f2c5c527c950560908148a8271f443de814ea7df194432b93eea823))) (q (q (ReplayFast.packedGroup 6 0xdacb4ec2c908055a6e15293e2ad330dac433886d0f26215440191bf0b720e6c20187650d661caab4bc2bf2a6d5a562118778ad270c443778274ad2354748c88716ad1f1084911550f883a543ab46c36b25324ddab45c2cf06ba4d9ab44c8c124e54af687f92bcad0f10e4a9156858206038ab41c2ab06cd30066008774a8c31cc4328912707614b7e21c92dea6730e0499c54318906518430951c98da6145c28c9431005d46e68dc91c8ab03595cac0568190aa23048e2567f80f6129a7e2c1c31f8959f601f803d076d551e0bf9546a327030ca1782df232543f622b90fcacf7037c19f567986e60dc43c287db04b959de0d99554aceb1c1c3c1567388ae5532b38d0c927d159be1548296acdb1be436d9258acd71be48a9537ba6f622eab34c22504420264072550faa1e41bab33c5e30bc216942675665a83e087ab31c1b7036a45baaf3c8152bcd59862848546acbf09ecb03565d83aa3b0ab2dc14d07be2132b2cc757264a232ab2bc041007e19daac0d5812b69595608188beaca7146406155bf84a60e72839c5952b7d3f3e2f58bf89e1f3c3c83981cf1f9d5946ab3828f22ed593e1478340ac9b092c18a564b8bd63372afdd5fb04fd59260b185a70261591e3b083d4ac8b232c64c52cd8c964b32403c807118d590e39c837f08a6464c0d791df035645baae2c763242951dea3b80c2a5d322ec43195930b2e230442a88c3108257149745635a1fe58d2b20c6cb0e9558fe0d993bcac7b115ca9b437d8c2a573a1bdc37b06f958ee0cf8602ac73317c14a8d768d171c2c3455637a9ce1d2aae1c5952b8558d6359872707f958ce2bb8644ac6306940cb8b148b8f171c45251b7852246dab17c6ed0a8d58b60b383d6ac5707247725629827226dab13c70f0ae156262c2958888230b6422a8410ac4b1154aad562382ea16e2b10c4fd0d6d587e38486b6ac3b154c33d561b8ece16bca8d5619a1fe218c2cb819f2bc9585e02780510d2158563698314ac2709fc3f487c2ac231bdc38b560f95ce54b4585560d832a46cab05c5c50cfd58261258296ac0f1bdc3aa867cac0b1bbc339455d89fa1572b01c58101ea1c6c295c6ad0a5558068ee822cabff00d401c85ba904b212c416849e8fb320943ec55fd8df61c5aae1c64b2b8557ee3f5878aaa8b0e04aa255f98a26183a293c5790a4d57de9ab81b8abeb144c8ce558b8dba562c88355f388ae4b8aaf8c0d3022957be3aa867a9123088c11080d3112157b632587010d6d0c1e4548306abd7168c3a555e986d2579e0ca8402abcb180c35a84008b6f16542db55e38df65732af0c6b50805577e38785130da9577624d951aabb7024c0e055d9852a0f52aebc1910c8957560cf9592aaa71d8414a83d8a0cb14bcaa986989f8341940e78fc0aba71c3c2b548cb8eae232a44fc89f0e35476e07e91daaba301fc03e86a0ab9f4ef4a9e9100ab9b15e438a487590ea1c52ae5c19f17555726a0a8dc50441571e257855cab8b07242dd55c38eba2292ae0c27b07be0f52adfc5eb0b7156f62cb85010c0556ee7af82031fed56e635f86d3063156562849594ab6f17ccabe55b58f8e56b433855b3804e00ac0dc55b1890a56b2ad7d287254656b627884a6ab5716142848548a5731d3495c55a98f9a076aad3c0ad0dd60bd2ad2cfc71e0e073c83555a38dd61adaad0cff304063d6aacfcf5304063fb2acec1d520d5566e7ae82031fe93fae0f681f11e6d3cd679a8feb04063d4279ac1ed03e23cd2accc1892699565e16983790862104a8d1c6fb23453cce0f88f32ab2b16142b85175a77245d4209466f8e9a19baac9c5972b1d417e812905f038a3bf29bfc6d926fd56460e881d31d69563e27f8602ab1b51dc05f558b90ea1c5aac4c5092339561e08580c4ab0b1ae43638542ab071144a9b4483890612b2434c6d90b2e126c27f865b10d2180a875c6fd0e2d19be376866f21d619c2ac0c269005d55fe22890d8aafb019441e8582aaf71d5c2f5876aaaf3062c0a3557780a213240175575855a0a5aab9c341067e1c3c90e5571830a059a9b3c29526cd4b8e3b092e2a2134424305556f80f6133aab6c31729020cfaab5c5970c0516b6026804b0449122e24585aca5a74b4c65455698bd63262ab3c341236a0d22ab2c3852a5610529e4d3c90d3e19baab1d17b052d558614b83d2a4771d5437b867d24761da2aafc07d055a05141da555da77245d420a555b81be088a875c26921d5556633b93c904e1555e1bf91b30b4606dc2d488b3051e00ba8cec70f2339555616c8455082950be04980c2a6570de4a17812121e64cac1d9542f86f24e14139807d056650baaa9c2bb09d61a82aa8c2952a620f741ea802b2a9f060c0b3554d852a1d841ea83df0ed146de38691b6aa970b6489a5549a45603a404d8412aa8f047c0b3554585ae0a3c12851798dc219721bec74906fa45e430955438c1a183c2d595418a3200baa9fc29304a154f62d485170c1544263a286d48b1f163c884553ba6f24fa41a7835111a254ec3fb804700860ca2a9dd3e911a247bca8d88cf10de4de43a993810ece05f4a22880f222d4d96a959364a7034e049f4553985761a829bcc6f90db24de49f455378e1a0a548db550d91761abca8655358b46224aa99c2d321c154c634c852f2a5f13ac266552d8b4644e2a95c025005206eaa94c6fd0e0e) (ReplayFast.packedGroup 6 0x2e94a8a827b19da35c2395c6ff0ea61d3439a86230c361cac16c922d082a105c0ca877910ca22ec44388632b2655ac27d8c6113ce2de468489e503191cae30d86230e9a1cac4e589cd16d6063466b472b8ea6186c31185970dfe192c3a687350e56230c46088bb11164b3443183f92b2655ac27d8c6116f25d2c6844c618e1e161489d472b8b2e1dd43bc86a707e20fcc39587932ad531663a68c612e2a10dc62c5715a30a1b6c6314c598e9a3184b8a8c590c3631443118b470e6a5d2e1f39158ae2b1ccc3a6872d227230bc8e288c311165d2c2f485eb18a25c542ef574baa22318aba4d69516355d1e3aa923d11355d1669b8bad2e8706346b155118eaa4d1e36d93ae99db1b6cb0388590ee933861f396d699b31bec37e8c40998703fcb4d4cb5aa22581a174c2e90d6d308e66c8b6d984632d4a968ce10a76330c5b64c238a762db46118ce11987188c6774c2399de33648e288bb21925d0c66190e90c6643942d1853b16da18dc67693e9087e308c3879346a433026490c57438a762db43158cee99b33364677853b0c522db2ba0c4e909a14d1e9eb80990372049c9a3573f813206e21acc359054a1da2b9ec5132e455cee09c9072ada7056c1f583d6999f037c8ce91030b12134229dcccf0a76336493a8cec98eb5b8446045e58c6654d229dcc7519d906360b287630e1e037c22b90fd044a5b4c29d828f05165cec98785e50bc6027c25f8749068a06341eb573b831e020c27484f30ad914ee22b853b2312545426282db26715b4e06f870f0222043cb694c758db6113463a55bf827256fa63ac23b19de1d4c3b18165299a46341128c75032a02646678775118222ec431973b19c2165cab586b1071e17a444985a703815cee3ba88c110de496ca9a5739804a00a40e052758db649d446551cf8536473a065c08701955cde3a593570c0e0702a55c30127a13a7e0f480ef2956477474f525fa4be5472b9ac18702855cce5fc952d17fd004e26e8012a4ff0b6493f57318dee19ea295c52b0e29025e04b80c2ae5f45e4b96d1e524e55cae27f86b6a8c31d1ca30559d839e5672ab2c2dd2ac9577e3b895dea9ef03cca7b54fd81e653f20acc06902b14e0e2199382a5631dc4958568b88965a2ab54c7592d51590e3669642aa7f0e04a9f52d18dca4b42a2bc03728ad5ca603c86a090ff1b94968825b10fd56d620d841f179921b63a6953d0c1a56d4134910090cf219c43688a5237e1acc201515588664552b01c0fb2c055c9e2cb85951ac15c962d1851321d24e9c3189268ae47037c88153258c924c943b351a38dba468ab89c75f2e255c8637c8714a64f22bc456878f21924c9a42ec17110b95c7e12594f8ac431b9cb10570b8d8e152aa89c70705921ada9e3c2c50dbe1ada8aad51304de455416a93c708e65c2ab8ec19717515c6e0ca9330ae331b8c32e444f81be113c1ae97178e1e4b0aaadc23b2ab55c56257832eae27132c2f343058ebe1c3434642f985f20c1436a57118e2e1c54a5c8766ae1f087c110844f283d5c3637c870517155c2ea739226ae132d8c96a8b6ca3231b6c3ba88c110de1da48c89152ac671d9c38a85e92c655c06376850f2e0200baaadc44f2ab55c1eaee88cb1a1d442e169910aae0b2004a5c57038c4a2b3ab48c6f72d215c062518542adff1094b7ec2c1069a569a8d8c4232d2a065c8d843f58f1e21941fa8778adf71d34ac056d590de1924b6a56f9aa1249629bdc5970d490bce160834d05e54ac632992b0a2ab09bc943853f0621228e8aa92728d5704e420d839a8d4b228c35286ab26f61dd2b0dc6db0eea5bbc46188c123de21bcb0d56f7aaee1a42b7ac0ad1d515bce9419180ade301dc1b356ef8c924a6493956ed898a123210ec04d00960872978d2f111814e0e1ae9382adc713ecb7152b18b464ac2a46c029037108c641a948c845f08bc02c8230a36f0b5c8db5275a4ea22bab75c42724b14e0e1679382add350540a48387081d568e16284fd2b45228e45188a5119a230499356598b2a596286fd0df27d11a2e3b0868aa92b024ca4a56b5888a5ad2b73c43b27d1201612d92d1100a0e72b72c43f0f055b8e0ca861290a71d5c42956e190de232a999c43b0e0e0b2499956df8b464c02050c0a103714fde0cb843d27ee1e0a429c5950bd61e8442956dd869a1c5ab6dc65d071a1da2b6cd51d071a197241cc839101d5b5e2269158adab586c45256d3a33a1b4c1a256d182c600bab67c37707ce0f52b66c2db06915b2eae0951cad9307c47b356c78fa208cab62c7851052127a865c1a5219620648df8793118e5b12b0fc5012c3d5b163bb86a72ad55a663969388902f165c09c836b033e106cb4c86030d6a1ac440b84028faf037c11247898f121f5ab61c6c9062d5b0609c96b8ad7f1bfc325888b07ee1adc2ac832ead7b0a3c1ea56bb8e924ce428b8612ad73230442a85b8a64f4c9c3ba56b782724a0ab5ad26f06fe0c1c21683e7253a499c3968761279a103c99586c10766558c6e283d2ad67128c24656b18be60f8c3b556af86ba0c52aa0d53d2a82182ab56d25b274d5aae1ae8317266e4b0ab54c6ff0cfd4a0e0f981d6a3f7108416286e923f52196432878f250655aab53c43b2ce95a96abf93cd052d0c1e9cc837f085a0f9ca6683d51b8a0c1ab16c07d07d258b2b51d1b10ef15a863f194b8ad3f)) (q (ReplayFast.packedGroup 6 0x5a6a964c437259232cc461887311821e0411886e1063a2de496397450c4a355c69091472be94b2694e974f087a1e0421b823116f22e5453f8c0125915d3e3c0843704621ccc89c8cad2e9e2d94314862b199232ecb928c232ea33004939574f84621b8493988c310e65d3c65d95cd19a15d3eafa85770e2a3342ba6c437258d5d2e6a5862317295d26ba48b910c362e3aba4c6230c523502ba2c73519c20f9c6a188c918855d0e17b80f705e15c566228b791a955b8e1519178ad5b228c1185453829e514c3e2561f8e6a1cccb0f56738e6a59cab0fd15907be1dacb0ec5e911251e7e3cf878aab83315494e8cdaa87313142b553e3a58e233a9ceccb72a5a336a9bdc7330e5a177a963c86f11121cd439696cb1135469e8d383e4a51f17c42f98cc2a48f108c21e8a7ea46703fc9f151e78df21c1c62551b9887210028b4c10b2685450e21d873323865b8ca8950cf89965c4c93492f702c6461a78ac0ad1e29159e3698567069135ee1a583449ae70b24b0f4d6f85a610c48a64d638e661cb42f34d538fbe203a6a8c423032e4964391924a98b310b462c4d378e6a3382666c6d9093633348e24d118e161d34399872d274e132c2fb92469a13192421093c711864502666d1690a4d32ce939823098a3479c8834c478e9a115c83288c8985f587438a4ab18e160a4c2b8856b01b64a3a397c8150f1e4b1c20043f5a5d6065c8dc423184621d341fa8cb319990fd655882310e9a1cbc6238d5508760fd498b4ab184621d345584c21a4665532600c8c110de230c44587550e6a1cb433e95c10ed11cbe396874d04622de422596cf1aa209ec3978ab18db6354a397d29d199a0fd43bb88c31116581c6a943f588462bf2118c3f511764324118872f0e9a300455882310e9a300461796b5184130be21b83f5118221bc118872f0e9a1cd421e8b4707ce45644658c5098030fd445d90c9118221bc39787530e9a1cd43838783086e10fc21d96b516d60f9c8ac88cb19ad2c3e39996ac95634fa463143f587ea1d3460046a38e6644e21fac2310e5e1d4c3a68c2f0d460fd4b4a89cc87eb2b5c5588b0f0e0e10ec1fa937a8d471d349379597086e06543ba86a30db61e0c46688651ae130beb5a8c2e99671cb41834c2f8e5e4714118874d0e6644e46598ae30e5630ba673c44d29990e9e228957f074e2322118cb7904613186afa86370fe12de61f3844b11912cc627582b50d412a6e46087748e5f1cbc21b874d089a11142258bb119d631941648a9a94b3564c8a191c494af0b649b348c98e6a1cb4aec472f8e9a1cb4397830719d51cbe3a68b1b11922ec4118872d07de1cbcb6791b1052a0b24632472f8e5e33aa4e5d2e327b61a62464c74d0e6a2c6cb5a8ceb2d2a230443783e722b2232c6b3472f88725b3c14a8c648e571c1c164843b08462324b4a42318e561d34b5a823116f11a9602480472d5108c611896b50e561d343968a5714b21cbc3a6872d0d4a10ec4e54b1984f633b252cc72b0e061d54b5a874d0e5a22d445788ad11161e3c8648a590f0610ec4e6c9cd0ee929666bf965f2d9d295e39587030eaa5ad43a6843714ae22bc456878f21921e0cba48cea94af10dc11896b50e561d3458c86a58e061d543a683890e661e0c466878f238a1a9452c8ce88d4b1c0c3aa878311a221cc44586db2c0e54743b3930d0e2e1c54465827d0be217cc18f8351222e433c4078551288d08c6b5a872b0e9a08c466f8d6f1ae61d54381843b16621e0a118c74d0e565ad43528a570e061d5432585970db633b4a88877522a649d4023827d0be6230c460831f111621ccb0f86b710aa21bc33d87150a0a57fc118971094af35fc52b8ce898b311249ce4307888a0c1a5d2c6db19da4614190915296f335f467387530e0e10ec3c188cd0f1e5a5458b4b31919a2c3c3c7969494af10ec52b46a58b2e35f467387530e0e10ec35283f587ea1e0a58ccceb089a0b245d88a9ba3622c6a52cd69522722b8a52bc75526f646041fac3f51199279e216840e8e571d343958c6508961cac3a6872d1afa1cbeb67827b19da35fa04bc0970c251cae62c844b18b21d34395872f253a339c8c289cd8db633a2397c74d139a279c466878f2d1e5a548e287310e5e295c5718b0f153654b49b58b07163248fc5784a578e9a2c5a4f3d3e9230235ea4e6c7530e9a187c9bd86230c3627341fa88cd230250e452b9744939b188c3a689cd175a2dac8c2926f0dd22cc24e6c61b0c3e1d3439a89cd2302461446686e710ca0654aaa8cb32b1233024e6c74d14b2295cba18d368e5731643a6872b14b2295c4e68d6f0c3e188c30d9744939b273494e8c22939b1d3458b87530e5a10f4b4a8bad1182533442d814d02ca358c2ca85eb0c4a174469b84af2e791cae62c872b253a1d3439689cd2d9e09ec6768baf087a33a24e6c74d0e6a1cb4b6783e722b209ec67686251ac91cae3a6872d0e565b3c13d8ced1a711cae62c874d0e5a1cac21e929d13975b3c13d8ced19d11cae62c872b0e9a1ccc4e591392b122e924e5c74d18b21cac94e89cb0e661cb44e682db059e279c3098b790372049ca664b798e9a1cb4b9184af1802230c44596a904f65b3a4f3cd11174a4714b9188c3095e2796445832e939b1d3439589cb0e1e1cc439786d50e9a1cb44e696cf04f633b45d749cd889e1bca4e5c6d30a26) (q (ReplayFast.packedGroup 6 0x8c429d8d0524e61cd467088c3118247bc43797071a35308637e86a3869a454a29dc2310e6a1d4c780853b086e49cc6108f01046249cc460929d0d4614ec21e8437258e308a29dd3e304621b8429d87332272450c9399185117643249f48d16a2874f8c29d87330d4644e4315914315ba450c9f18f010a761ccc35191390c561d4c1189273117643243c186af23620e9c6555143a7c63c0429d87330d4644e4314875304625c945709273117643243c186af23620e9c6574fc18a5e308a780c2310dc214ec39986a3227218ac314875324e6230445d90c925924f8c6168c292e4a30c4ba6918493173f047804987887a1e0a41cc753260d1a8e35191430a76261c3a982310e6634dc93e88390e0a189489c86e124e6230c45d91ef21921e0c21d92471386586c61696bf16f2342a41cc53b0e66261c99291390bd6450c1188389131620e467c5325a28634dc93e844d264949f639a853b18b2261c1188733227249f42f58625131632aa93ec53b0e6644e411889870e6a316465789c319b5450e39a8ce124fa153c396844d2d9e09ec8a193249987330c38b5325930e08c41c492731072230458592c70e5635a46238c54a287153c399853b130e08c432483890bd65d1c89c86e124e620e44c588c315ce345c8a18c47186549f62a7898704620e2441c87350a7631644c382310e6634dc66d85eb131644e465b4839a4e6230443788c310e647bc41c49bfa28e4672451c4372c3d1a8e11888a3137e261c396830716f249f421d86a316c2270c5b7527d8a76261c118873324fa44e459e527d93862d2a451d27d137e14ec4c382310d46228cb92932716e5228e11887530e0a228a351c6a30a7549f629d8733264a49f49f1c98704624c9e8e288c323de441a992c9870ea617ac9938766a4fb44e45bb49bf8a76261c1188733227249f43709185137d49f621b853b0e6644e44c3823124e6230496389bf96f6270c5d948ad887a108492c453ba4fa22b430d86230a7608c493988bb21924f8c9928437137e46043838b431a222d229f1c3890462261c30f9273118647bc43988c110de20e43118b8aa64b08c44c388ad24e6230496383890c3e230c8f7887310de20e430d86230a762ecc6888ba0a4fb261c45686230c3e14ec118838916f249f493988c3118247bc439886f10722eca93ec72d08965b3c13d82311136221c689c78f24e522b629d82311a2622b45a2844b16f249f45d348adad6a22b46898231183e112c5bc8c2324fb1bfcba848ad8c5618a411886e11a2610f493e844b189e30ec68888aca4fb10f431586291a264f8c93e8c4f1876344462d527d887a4f8c11886e116f235d437c8d51162146464378b0e9a2714ec11896b51a262da43958a829a271d4cb8a48ada30a316a29dc73519c208c44c38389115a344c29d861f24e6230c46091ef10e621bc41c8d2c8a7714ec4568d132322313c22b872d16f25b3c6ae8b191abd344e29d861b0c4a344c61d872b15dd344e30d8625130e17ac396845716f25b3c698827b2e8d262e24d91c524a249f2456c8ad0a9e14ec4c38231071256244c58d132282230c46091ef10e621bc41c92478462441c6864d138842344c4e1844f17ed344e2278bda931756242a7853b130e1d4c11883890bd6186c4c58d130842491c983d3070ecd491e2278bfc9a2708c437087532282496446086ff0df221bcb398d7493171d4c4c583f12282230c46091ef10e621bc41c91071a25262e2ca96ee915b14ec4c3875304620e244c585eb0c3616549238c5d0df21d9c99288af115a1e3c864914107e21e0a923c7070e560b2421d953b1625262e2a7853b130e08c41c4898b087649cc46188c123de21cc437883918a9262e4c58c4f23231cac582498b937e49cc35687071176218cab5819f155914ee4c5898704620e24b5a91910c3e186c93988c3118247bc439886f10725a24923853aad1308c493986e12b831bfc8c2951b886e3002923c7532b822c3c662519184625a24b5a898b2322307a8f3d6e307c920e637087530df2270ca8d87170e2a1d9c8bc876909320a8407f85f30b0620e41f2519188ae1d4c43792c72ce614ea4e1d5dd23ca47124c5c44d131526fe3a988a293175ad44c38231131608ec38387530e6a338466d915323220d342198bd093171d4c2f593a924e5228e4518782930f5ad4b5692470ea608c41c487332272261c60d89c3137e32b4383927311862304b8d8cd0930f5ab439991390462491c3a983892dca262c4c38c2b1556108c8a088c31182312c8f3971ba3de21cc437974eadcb1d4c38388a308761e0ab56c231248e0e2439a96ad2dca1c1cb8d96b519960b2421d953b1a995c6eb5687350c36338439a92472d5a5b94383823107125ad466482c9087654ec6a256e5988a338430d8c42ad5b491cb568c450c462d02b56c7530e0e5ab43c1843b2d6a5b92b8ac8a325915b965b2862319954b2638396e4a48f4b2494e844b16f25c54923974b0c464f8c21e8ccaa48f08c45ca8b650dfe4f8c600924722815c5639a844b0e5a0f9c1ea827b063a5c6cb8a8ced1a995c6e225873519c21cb41f383d504f60c7430d974519da3512964d2c904621b843a98733253a112c5bc93e318462bfc211914124b222ec357870521fe3484b8d8400a7c74f8c8c0574f8dc2454ca8d87670ed21c54270817d0b02) (ReplayFast.packedGroup 6 0x4eb401752f9a73250ba965ccf1176e29c453693baa1570144a5949e786f2279a854d0a91f8e16d4855432984ca0ca295cd2cb24814a0637496eaa4d704e405695a911893f5609c8fd4a48f1cec3a491e7889a5b4a10bc3d5042e0f628e7c1cf1dfd473645d88632b1d46e62849626913f1b7437e834d113e569a8b8d18122e2226a8a8c4e709a11c063ae87009f53001c3b886cb0a3258da780c7712c82184a68cc29326310e9e2d485ab0d7e0e9a28ac51501b615d2689c41b033e4a023cac777118622ecb1a8d728efb1e5420147278e4a1c7c393877c9a230b248dc469d8ca6194434e4cef8696468a670c6db0eed311e1b5938c96f3108437488c50eed1a46348868d090e54ba1c2c38505ba1052598c37f000e0f9c21683b0961f49ac8714a698f9a2312380c70122a1212e28b848c8fef04e41ce479f8292505497c474d8dce4902218c4312b2e0de495c9599244d1c86049802e8e3b1dc4af545af88960d04902815d07d60f4a2c3d5092df254343bb454384420264112453b8ec21c2cb0b829508ae037cafa95f3067e056c882452b800e00fc01e83b48a3f161ca044503800e0de4b3e93b4892f001c1d883ab076d0ca61348328874f146428696fa8653449c3488b310d190b961bb8ce0850b0aa4aaf425d88465862122c19510c656f2121c047239d08c624c865a834349cc12988c323de45e2003c0070a762c0c0d084230856334c9cc8bee8343001c29d8d5b160608c43708a23143e19241c49141118622ec8f7888b10e643fc8bc81a11a9e5ad41228cd3189a067c16482432a521adc20187170a0a141c1a79678834314ec00381a11a0a08c43709141118647bc32d848f10e6222c6ad8245189a090ca948bef0e2a1bc42bb8542848b001c29d872d08962de4b67965f1ab1090ea9496dc83470f7ca8e41a18a76001c6ad82310dc249cc461884110e606842c0871d01ee14aa0d0c2310a76001c3708d5b24e6230c8f7865b092e288c460886f10e6578c69281a30dee35646888d470eae1da4b718a1f03421e64408823124e6230c8f788c110de1d5c3b496e3034252a20d1c53b000e08c437088732bc634948f7865b092e5c644458a23143e19241c487170e2a03fc150851f0d6e090c3ed800f106a1e5c0d08d47297a3444af78d5883431d5c2f78766819303fcabe4007846249cc460886f119634640d0879f000e1c840d08d19118221bc46588bb10c6032439991390dfa1bec3568c470a76068c301824504ba2e349578bb484bb1ab430181950dfa14ec0d28f01255e31a48d98cee848b14ec5d18d6b18ae06941d38cdc834714ec1228d608193230c43982310dc2068c38b871501fe47bc8bc82a1000e1c840d08d190cb612642478037118221bc46588bb10aa1fdc623853b0c920e2424a8503296a1e343cc880f0fc61f84121886b0a0209748f38c470a761d3439a876f0b6a032212ec2310dc21c542bb853b2a5a150c6b5825d0de25cca12ec53b1842491a064c54f0192344a121c2a105ca090c12e40c98e2e0a841c48bab050a317c064834d04ba4c14b5a824319ca10e41944285863a4194aa98295050a37147d44503947a258ca96862114a1068e00387210342230443788cb10aa230c43991ef046212540d186e10e2e1c5407f91790542196c24c8037264e55f224ac5f32c461dba122c53b2a5a35dc6888d34834714ec5338a3d1a222842003c1a11a3208c437088c323de196c24a849922f200dc460886f119621cc45d9327188e14ec32483890ece1da42f985af2dc65bbc12281a314d2454c38a80ff000e140c2c18b0f109628f43cd45038ece17cc46591cd0a0654b451e40078dc21c54b718007296a203c8f34b0f8b062c3c42592af14ce1e6a8e6c7670be6140c528862112c5140e38a80ff006e5c443cc87850fc2140c12e82e510d52c3e2c18a112399068e460886f034234644658c470a762edc6b68d812a5a2c3c0d14a69918647bc11886e10cb60684460886f0ece16bc2f48d1922f2094c46588bb10c61e7c37e853b14d235ac923cb7918ad29a637e86fb0dea311c29d952d14d23c045c64a698a761ccc3968d110a1216145348a6518d215ac2b885e32a8a131406e96d09e031bec3568c470a76336469a8d13074e180c0d28cc68f3f311c29d8bb71ada3604a968d110347491c6bc41a19a3208c437088c323de196c24a9179006e230443788cb1176218c623853b07121d543b385af2dde091478086ad0dee29bc5db8d6d2a5a35e430181a3034a06843cf4f018462230443788c323de1b843aa865b0ece17cc2f48499119621cc445853b0e661cb433d84af264a1c5478053258eaa230c445867b095e19f4460886f0ece17a411891ef2a3a5b8c8bc853b07121ccc396945701fe454c780c5df1ad9346611886e1118647bc32d849922f22304437887311164c9c29d83891a363c0468c87550dee486ca8e87670e2e1c5414d85f301fe515a983c07901c14b1e0cb8402a1f31d549d24d37ae5a196a689cd3d1aee18845da45438a1a18542a14cb3a7b215aa623c2311a2614ec69b8d6d1966230c43990f918ae115c6238d6b24fb1bdc60050f98dc21bf4610871717f20d2c22683e7047643e2689c2311196344c457524988724922923c6211a7d450e10594d29e0314ec7808b7f2d6a32e45bc8c35059210e48d88ae89e03))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc887865b09c21db2069cfd501a6116c04084e909e642dc5db8fa914e229b439c874707ae38846e08e70a16f29c453686531b021ce436186cb0e8e1134b6b93ff07aa35b40af888d22de03642b78d3f096a39f27eacfa914d629c45378a6d0e721d1c7288e211d0e116c236817907ae39c472482a51b822edcb6b8d6d0bda4f4a6e0c1ef03ca36d4700867d824e3702069ca7114da1ce436186cd0e8e195c32a867d1faa223422583d7030a020c90280d1068a00bc06980d702c62edc69f86271ad93f5639c874708b60f5233ec45b0bd2194c6c087390e8e0f5413d828b18d61c0c3aa923d0cf93ea623786cd21da33c432886530d2e4acc73444678ca235fc32986cd0d760f9c34b93ef195238bc710825b08ce11c478ac313180d358e1c983952121355eb14890e9a774b4c6ad4d17800e59f495b4bf381ea05cc0e7822a855b46541bf845323422fcc15681ab18fe590c90482930ec60dfc22991df24264c040b295771ac506fe27981be99f34ca446042ada412114c8d082ad08d25a92668c0a503b5329635c94fa98ff114c601957f08d2468263bc23b2cd13166213842b11d5300e22991a124120594601801b055a0a5c03784751ac6132cb344c0388a6468423a84692412114c8d082ad00360a5c037807502ca45343608c032cae54e2601d2d52cd12fce0b2840f08ce08825f6d2f10eed2f2e99c90f0847308e4af84a0b8dce4e448e249ed8e5a1ccc5f249658b46462a403d53d2202550a3d4c42919c10e76214929b100e0e7228fc03f12c90c1e1bc8c5884f318ec750425184a21ea45f9952d0a3e18ac183843703fe07cc21f8279007e27b44858b31273226cc4bc92930cdb02b45874279aa5a1d8c2d18be52aba06d40db916f2dbe09e4aa0802f299e001ca968bdd0eea23143e6866d098a2bd46448429141519b6319937a84f3001c9e684170ef223143e68a0b04f207645e58d03015a4e645f6427985ba001c552939905125514aef866d04f12f2e0eb81d9027231fc05693991795282e69192e515e90c1e3b1830714152f9602680510bcd282ea96862b18065c9457a8c891a4604e467c8a0914164e642228be52aba02b4a0a942f1d55300e315952d0b7a300cb078c7f1a2e460c94d4c038dce47148c288c51aae2c746528d3b0f9a10a409c90e5032a076c05693991805147e28f895912ba2fcc2d1825106fe1d8c63b96df2cc63c0263bc2510a3e1ea45f98c7717661bfc3ac8a892a5a2df4373800716ba10a43a6951b24b131de1bf8a892a5a2df4b9292b11716001c3828b5d172e10a43a68139118a1f34373895912ba1d4c92c84372aba06540ed80ad27322cd25f9c51f04a22fcc3d496b50c522a245ae8429172e314609c8a5b0ef12fce128851f18a206d45d08b0b1a8a3c545f98149192e04e42148fc7080e3f4410281f31eea4ecc7cd4bf38a3e09443d48ce90a263c54305873b0e921ccc62881b519a231dc0db953d085a00bc5859385264a094c1348bf717e6359497588c323de197278ac51f04a231440ca86151a1a1b9c6a28b0b27325ad49498bf7192e49ac3bb4c518f52334463b8c5099d333a43148625171533a65d0862b1a5933464ac8629146531de4ae8629146d31469dc916c8f531ea46b696b51952356c59081392732301c9758a5b9182274642a90728f5329b4538952d1642346c3d48007195210a43a68d5b118a04e43e6844527325574603819525b91ea65368a710b46111498096632ab91e4630a85850a81147e12881df0a3e114c965451f84a206cc3d493c12776147c519837f2741147e0d993c1277616f428f93312c7e1ccc3a48a1d13da242c20a86c105a6595c4bc8a5b13ce1e444d947a988a60942066c7a90199147e51986251411094667882510c2a2b6465b8cd10a3e2dbc314862b19b63314b9290e518460654ad989d108564a545ea95af264e33a24e8ccd1196e1b9c3bb88c50f9a274463b813903ae07cc8c249d1996e1b9c6688777118a1f3446191ef220e461467481f32b5e07640568bd48a3f09446688615196e147c66d886d98ea471228fc25119e2168cb0e8615196e1d4c9d491c489071b9c628425193a2273c678953d04a23314315862516de336c9ce910d0b4654b40d48ad90d7e1b4c0ca9101090633444368c77252a505409c874d1f8e231421a87cd04ce076c052846d0629120e0d4952d221a54f467485a313a2273c66884830936147c7d4875f0d2e42da28fccd115b231dca0a8fd484a354f44e889cf19e21fc487495f919a2164c66d862916de440456c851f18ee4a54a0a81391f8e10d41288ce90dc24954247849b196e19c637891ac84a30b443f887490e66144c3b882670dde09443388677221245ec27894a48a3f57e456c89d1139e54f488081b1032a1fc43a2873b0e921ccc3b8851f04d2125c20b8f150dae1bb43778777196e2f5446280ad0f9a076c099846907693c5613490e90fe216ac3a2873b0e921ccca9e89d1223656049d287c68a3f3344afc8ad913a2273ca9e9101036243a43f887450e761d24289877119d2147c88d8bd5275a46b465b942f1e29446e3b8911a8a3f1d1439d87490a3e1bcc88dc2650866125a28fc6c10d72161428f856b2236530a78ac49b1e294eb625693d90b0a56aca31856ca74b16149c6d5ab094a518c8515325a2de1dc4003874b0b52) (ReplayFast.packedGroup 6 0x36346cb413d823604f2180ce51054a0a8c7248e2f0602371415b4e4f84b2393c73a8e791b1e37043d1825901ea00cc73a865127b252c473e47a384b239d40e781c51ba6469c70040b58f4602d28f1c2bb218d39e673c8e88a2f701348bd51df846a476ea758356a31703ec07a8d889bc705ec0b68de2a2a3172c3ce4e4f82f605e47274e85853222348fa4e8181fa50fa6e7c6c30d9615aca0f43759c023a0c6f4837523b532ce39c87470ca6195c14b833907ad0dd674394411cf9096673a837504b23a0436186cb0ca23a143218cb30d961aec99b8dce9d0b084c10791509d0318ec1ba42599cf209646da4e79a3c639d2731c473056d385e88487390e8e0f7212cc2591cea500c27686530a9e0ee432a865109561ec674185551cf9096612c8e750ca2195425587b11cf9096673a825923c647a474147af8fd61eba12cc25906eb0dd473a42598d9612bc36180c70aee15bc12c8e750c76545c25787390e8a3a142ef85c515d9373e2a48e1697db16542dd42599cea09641ba48478ca219546c643758ca219542558e2084b30dd412c47b18ca24f621bac0c71cea1b0c365865306ea1ec42b883b88f632fb473a837523be194432a8dcf2a2e36346fe87b10a3a462a3d8c7450e72177c3d88e771cf247dc42394f68f633a040fe94710f6220f4a7b8e849b9f18ec6fe8dcf039611bc73151f781e64c74a3781df2a8e37928efc3750ca219548ef8d8d1d01477e329854f0772155470b853f1cf5385e328865509590dd6328865509da0dd25f6c0c71cea1b0c365865323be385c12c8093295a15c41dc91a10e72096439087450ca639d436186cb018e024ca5685710772179c904804117da194c73a83b92a2e377a736ce7b0b9e37925f6c6c30d96031c2b889fd1b9e3a046f28203110a2e0c3e1820d17da1eb47368cbd29fa10ec06942599cea18ec12c94029bbf47dc2e285c91bbd47de73c85cf1bc506060c094889c2f031c73a87390d861b2c3a286510ca647dc2b88e190772155c70b95171c36177c2e28d291a6f1b8469b52098ca21954049853f25225262390c04d024e1c828fbcd8f1c3947a62769402a3c7194432a84aaa3bf39d48d3c121280601fc0a251a18aae156c73b518b8caa39d432884aca307012c954517b823e45ba8a8c7390e8e4aea8a6c02326c5448e03e934c9e2b012c78a511b8ca619548a8510fa34e08ca390c6570caa00ec390510985560cc4446431b82ea0c6a878c33528d5369e08d8da69ceb04dc73a50b7842a48d2180c7470e620c041d9932ea0df20241f24fd58616518a05ec0910179369e0b9813a9b3703bc07d8da683eb07d40f081e31b353ea638b916319c107d66eb81f51b413c5601e86570caa0264090802e9ce71b6c3708d7e9c4758c4ae58a8a9c2b375463c842315953756214841d15b51ee63dc8aa09b834c547434d8f8ca21954a004ceb8dc253549394ca39c2a36e25f6c1ab035e45ba535c7b9154221fe2118bd68f7310842158ada8edb0ae434e45379baa36740f48dea89530abc14b439385460a9471143758a6e12a215bc7390e8e194c32b83d7056e4cd2175cf010c2d04d61ca87b881a7034c32886530d2e3a1c3198e8881a7034c328865305d6123c09a83df07ce1a5c1ba93fb1ba611a423a8e6903a238821bac6db0ca2194c58f925f163504d643f82eb01a6194432986570caa12aca018e5100fe02040be814b04ea4ff46e98e2f0eda329c6518acb054604d43aa8ced07260f94b0d824108460dd4404487f85d61d1c32886570e6221fc6e29403076a0ecc0408459886609ca175c7470e620bac1f3845923d2371443fc3e70e721b343a386bb0ca6195c1eb93350896116ca309123052d1fee37b86fb1a79116617583e701a619443298d7d163611641c9c6510ca61a5c1c944598d9a194420b842321da33aa1c9c7390e8e338473488c308b6222c65a42eb8ca2194c1758ca3163610a41c9869708d239a21c9c65105d62c6c65180d30db61ce43a38393107e0f5c21b844b088a3194a918cea8727194465186531aaa04e434b8dd285d70bac39c87470ca2195c129940727de09dc1d791791cea39449cc83d507b221e422c8437089620fc87f8dd31922334c626839320dd0bae36686510d76194c34b8e2f0ff611a423990ed1cd2392418982eb23c51fee73a84590edb394471787390e8e32449fe8391107e39a4233c45b07ad116639c87470b6a374c41f814b27f60f5c99a807d0896223220fce771ce614946c7439986d610741cc43638dee454a180c6510cae0c04158827286b7449c99a42598d96194435d865509da152425640d38ca235fc36686bb0cae3ea406990ed19e204dc12c835b07d20f9c1b182751e290d6e734835b083a32a21adc3891c4239447248179054a03ec88b880f0ff60d6c20f8b2084b31164230825888b31b3406990ed19e219446bf87470cae1cc41af835d04e6301c1b183b1195210648fb42598d9a034c8768cf10ca235fc32987390e8e195c12c8c0706c64fb41ea436387be0f9c654841906d621fa12cc1370d9a034c8768cf10e720d8c44696cf1952107473441378ca2194c34b40d38ca6194434b84170ca235fc5358a6f0ca636043a380d307be0f9c233845908ca4fbc65487551c5e0964724825b01f6301c93d8cf116420dac370877717da230c460813723de)) (q (ReplayFast.packedGroup 6 0x461460081f326021a7431d8e208ae72884314862b142a43944fa41a388e2020c00b80190896068c2b986470c4628843118621141e06ec8d989d5034a1f7c4ea81a5233229943878a6d0dee18dc4328a59110e27c43aa850922751f7e01e8041206a40dc7c381f30b6a40543edc6412079191e23880830032005c0d1857312c2187c49887db0c8e249a3edc9372332254c3ac864b0b2e256436d8775118222941b4836b0a56248a3e4c6db230915ce2b986230c3a28ea0d1ca4f128a18a43158a27034627fa3d9c3770a570f9c29541a3949e466452386ff0eb2251432389c9087a179c8c089ad119e0ddc0d1852a8c8f06ec8d945e7887a0dac20e96f8834721bc0d145cd800e0ddcb3e4471809a012c02886990c8e11c450991030a26142435f876d14a627cc228845713b2258430e81a5147e1d8c2f389ed24ca4f245388a2510d2297a238c647009e012c02685cd08e225823d1c04f009a1d2439d83dc8edb013c02586d30d8e0d22323c04f00960134323876d0f0211c622b833f07a611c411247818f02250431289348f0318a431589fc8edb0144027804d0ec6179c3a485a307ba115c3b686230c5628023b6c9350c3e2522323c0510d32013c025804d0e1e440c289850929e2483435f8349069610dc22b86470ec6179c4f692650eda4f244ae9379129d1db64f686232792292c9bc8a428c8f191c31486231451191e4a0861b12911736028804d0c42189c5298965147d15ce4b089450c3624f2255c1052d050fe608383f888fb476c119446583560e1caaa43f989ce158c2c84375820e139c2b1944d099d0cd69b9933b28bd0c06191835685f74bfc003812484b31ba4456421ba1d20594a9a80df2289069e17d926c82772b6c568875302762b4c0d38acf04362b543118a7915b21b6c12c87751846464446042598e665874a88421b834e2b3c09d8ad32a5a5c945668b6d0dce57048e241a782762b4c3a987050c3e2b54a968acd238a230445d886f219218ac3c188a314f104ee399861b15aa44e44368acc81cb1b8c9db405d800201746eb87390e8e11d4a6c405d81ca017439c874729b1039623a805d800203ac072805d1c3203cc07f8da11c1243c470b405d80ba039400094ef1c39039602e80010276069c05e8da101e203920d3c13b0002017401194291c3904ee0008deb023a01743a287470ca2195c70c80f301fe36847048091017a518c981813105c604ec0008e052212381c120805900b603ac1c4930526c21f6a09dd3fb056d02f601d86570caa460a02ec0bd0002017409d863f0c62387209dc0f90002190470c405d8e721d142f180bd00ba03dc000864301cb38242558e2080bb04ec05e80f701da03e4000800d091e1b0c36586bb0a8e38646f08dad1c8639fc88494370ad6017407580e5243a37ea09dc0bd01f2194c32a911b29423a0a072c5c9001a194408e81f910ba2e7424d8b76817b02f46c880ff1b12000423b8d86817b00046c386391b25000607a82590002509c2558d96811f15cc442400184b203f407586510cae00ec98180011d0202f4715804b0122442472e8e35011e04ec6fd80e522f6086c6e48e6b072e0794458413b8cae19449818e2b27d63724a1a82e329e9039607e800104b23a0c7409109009600ec048916f01d61ce43a2874702620f7415c803b0e721d143298655066a373ca5091130316178a047c0fd0002195c12c8651260638ac74091091c6a0904025803b012245bc08b80bd00b2016c07587db0fbe1edc04793611bc1023e72e803b0e4245ec6db8dc9072e04ea046c00f10160f92029c24100b65142000c0ef000218dc6d84001800253bc0258721007602448b7811700a637940f6830080a71ce439082590e8e024488491b504320f72000c259012203ac00080e5063a0dd4025803b22de045c88484ab0cae1944981805900b637a471c8e011c5e45ec6e981c308ca04ec3d987e3296d00061ba804b007602448b7811704b2442425586570ca24c0c029805900ba016c075800d0072191c2a785631cfa37a471c8e011c5e11f48bd821b03ce09046e98e710386034c3bf878108ca04ec3d987b7106a1f243c287df096e023c04680010b9a186c35b81a707f21fba232cdd30cae19449818e2f072e4ff42328e688437086c19a80e0895713d43b6437584b20244025803b22de195c3289303022e50a41ba43a388fa12da1bac2592212016402d80eb1c5a38dc6fe824103c20c04072831d2c26053a180c14d00b20174006854f0ac639b473d815108fa1f0c41b84b684b303ec07e8d9b2316390c04894291c89003673a95171cea194432a84ab001902c63288657283a4c0c8fa400d86ea02c402f805b05320c0473c82590ca2195c6e987a327de09cc1c483a305c639a40e888471b2e0034a414d8d820a43c23d1c05b04b239d48fa8e851c5e0efc18e82a1078639c47248de903d64424a1d8db50f863a7c3d68e01019648246cb437581620c0473a8e791b1e096432886551b1a508c0c493d923ea4d341e18d970f460dd2058c0b11d0d12b60e2948e827b070c09e40b19cea19449ec82591cea39e46c78e8301fa05ec6e086510caa39f402488471b2e00cc3d1879700ca1e6c8ec883d0faa08b40ef9403095a01ec28e80b1297e160c0428db50a9e038a423ce75108e39e2180ce751cf2194432a83011c9e) (q (ReplayFast.packedGroup 6 0x1cd42958633221914ae29786bf0cee1a82173c4710106034c0728c7f08ae005c00c80df21fa086c0e041a3807e010437681a284f31d8c0b285e32cce1d24af940e588e2020c06980e504f20b9c00e854b13e2186c31289e313b65cf429584d08a9711c404180d301ca09e4173801d0ab254c426686e30d3615cc2a58a0f14ca293c25a8615217d152e01d80410c4a27fc5038a090a1a185437f854b0de225bcb97915305da3c6a2b9d1cb0c4a280a2acd58901a50b9e4f082e70a571a8429742e7945628ec00e84d1145a1bfc34d82e70a12333a173ca330076010437189f9144e143430a963f0a96271437889731a12156485f427981ca034c2388083007e010413c89e10dda19cc34f801d2b1254c213cc471010603940698457003a0b9c30d862504f21c3414a95312a2a037c36095952cae278c3998c6084f300fc020869f04f219cc37689da85cf00fc02089f10dda595c339869f0e6a115c34c88c925c612bcb2d40e581a6115c2388083003a03942b982e701be144cb9e8ccf095e0a54a8a833f0d820d2cb2b823b119208941ef814d109a28ecb358a3285cf0b9c51d89f914661c142bc8a0a85cf007426695310a3a00f42958a0f14ca12d42c88a6d05ce15e47eb85b50bf642e2295c625140e471446095c306d259dc4de836b0a56269a2b9c5730dc6293c513862513fd1b8e371861b0c32283a371c6e3147515ce22b80df0ae628ec13c8295067e159c51945738ae649d4536457381be115c30d8279052a0cfc5248567869659aa13cc01d007e010466786bf03471a7c33940e581a6115c2388083003a068c26882790ae6159c38780df2e4653c41a284fb0696039430d8a41148e1bfcac58a4881cb15b42bb80e51455159e2b984710106034c0d182790ace289c371c61f13f115ce238808301a6068c00e84d12e7a159c515849b13f2147402085910d3628cc2bc90b28acf11c404180d3034609e400e84d1008218942ca8a0309361a6c85885c523d909e600e84d11476299452e849b04f2293cb9e8a0f096a0b9e507851d008216445368579215d09e6371849b09fe186450780df0ada15dc42141a388ae0074297870d0d320a54a98856701be4674a81833e81a711c404180170032068c069896104f224dc17382e9125a21b449e42e7926e144c38787710ec6168c872819505d224b446c81b90dce55fc20b8777118623148f787cd0ae6248c09c848303b62534056915b122909e649889370c4a24f4a96892d0b461d8c3b886e704f246ccabf8195082e23643bb88c3118a47bc43987cd05ce248c2b9d2c1220e2532173c2d9007600fc09c848303b6253405689150dde0c54677895884f3189449e81b9124e54b449685a3007a00ec01f86130d7e1b4c36588d90cda108c49196af0272245421a96f481a7068c2388083002e00642b9827901c60b9ca9680d313b618ac4f842e785ce18ac3138a3a85cf283c31489f881a7168c069862b11ea0b9c0dc89bd0c2610f40cb86cb0c8e19b44d342e781a618ac37388f50b461d8c3b8803d236655fc20b8777118623148f787cd05ce04e44d392c1220e280a323c36b0dce493a069c0d30c8e19b63b1800706ee1c72323c90f007a26dc6ab874d085222ec46290ff0f9a0b9c8d989d50b67065c941928c85cf06540dc81d708a207c40f98f2884f3006400b84710106068c2b9870f0a26191c17387630b46439413c81950372243c069957f21de1b9c20b80070eee355c46284830f9a472c0ed915b015a25ea173c6470346144c00c801708e2020c2b9816705ce28ec2ca85b30dce19b430981b92afe1144204841725c61ddc53288c311821d748f7888b10aa29b437b869f0f221cb400388b31aae09ecb0585b88f2300fc02087908cdb00640b385130ee21ccc3a4873b0cda1c3c24486370ad51e4633a910714b916ce51d85130ee200fc020860f0c161ccc3a4873b0b66122434f867514ba126c85885cf1ffd16ce2d992e28cdb112c971464788e2020c0d182e913e218a413c89e085d300ec020879085cf18a447e82e705d225cc1678a330df21b6c3ba91851aa2230c51689c510e6560a174c8fd015a0ba22d9c45103710ba601d92eb08560fd446289c50f9a46cc22881951d7a07b40ec42e78c5207fc0f9843d138a4e6494e957f12e626ac20b866c84f311c404181a30ae6006400b952d233243940ca81b90c8e55fc20b84510dce1ddc45d90c90fbe2424217929d11be23ac8c090e907de230c13c86ff0eb2192c46085a303e60ba4173800d18024c02174c03b00820ba431d8ede85d316cc2da838e84f31bfc325803d00760ba40f987ef05ce09e23f7c03d008218ec7ca42e78dfe192c43985250a461adc173871b04a10ba601e803b007e01047e58eab1f46148c17447dfaafe105c87487632a5a466487281950c8e1b9c3bb88c50f9a114401e87df03ae076c11481f103e63c2c79485251f9a18c42b193aa8fbf54b48cc90e5032a191cabf81390fbe10b44d847df8272105c3738777118a1f341f790e5032a1f7c05681d903e61f2412847df885e4a744b44647aafe105c4f588f30ef2191c09c842d1349191e45d88c521921f34b79457388e2020c2b98a210c5627d22b9c4710106068c2b98017003228843148a15233243a450d81b92afe114420b8629142a54b44ee85a30dce1bfc3148a15219a) (ReplayFast.packedGroup 6 0x96c372836b058a1064968880510f2220c87f87f508060bdc0e48b028a47009c01581c0846310e421d8bb481a705c40a84075903246fc3c988c70c061a9c3bd407385b20d02038c45d24f501be00d804d23a90106912956a80371ecc00d403f8fe6230c3bd403d9d22073c791403b8da6151a00dc01b14da00f4507806f118621cc2e688bb21fe006c36d80d3133e1bf401d80410e2a00fc2bb85790a8227c201fc01b0db6034c4cf86fd22a61c5401f857913aa27c41b5841d0592100c30a890f033e293a037c01b14da17343d4890e807b173400d8a6d007a2754a62801b1442006c069899f007a275416482310b9a01d4039807100de22ec87f92cf0872258420e836b0806065411d84350a5508c600d890f01a6267c01e89d50592173420e836b046227c429188c11176215443190ff116e100c527819521ca288451d8d5720e5148e00d874d121d08c601d80410b0a1424118403d803629b401e803f8036034c4cf834b069a00fc4bd403d8036034c4cf85cd00e201bc01d804100e601d429189f10b0a142401e854712f61bb421382c121c6549c8e54523803629b42e6871b2732006c53686db01a6267c37e85cd00de00ec020807306ce25ec21382c121c638f484d8eef0a46230a38dc01b01a6267c217897b11ce243a01fc03b007e22c2351c6db2d0d173600d89b68a43073c0e18ec485d33ecc77881cf20a108c637885468347001c879403186d64cca00dc0d300e601d400d8031007a08c44b3884712fe438c46188c123de21bc22292d1132e068c290891b0c5622144c24231909a1be4351801b006200f411889750b9a25cc31282e912dd173600d8031007a08c4a9689748463006c018803d01a6186c4b98c030c462452018c84d0db600c411887b30b9a22b44b545cd8462006c42686db0b9a0e3438d850d0a12272430f89bc8e37213400d86f90e36105c67088c310e61b6c378803b0082451c2a3471b8de21b6c01d803f00820c44adc834b0a8e15dca6f914a8b9b08c43d9807100de01cc03a89a30e5623aa1c6c41d23f908c606982310f6625fa118c01b0062034c4b386f11302213436d86f9007600fc02094c5118621ccb9087170aee0d2cb0a85468063213436d86f901a600c41c688d31312260421082c52d1e3f4c46188c1086e10f48f787f310de1ecc48d897f0a4208c44cb452181a6262400d88370ea6587c465898e871b213436d86f9069a1ecc8b28790807b00ec01f82d3085e4f1200dc84d0036173446c843f11de034c038806f007a00fc03980750e36148449689a5273231fc4b6836713c2210c1a68c5921c61d6c2ca8fb11b7a3e7c4608469114a0e347d7471b908e006a290c84d003617348e288c310e61fcc36d86f901a601c4037804100e601d4479939906ce237c160834d18b21c6c17a85210a4a390435b48f3909a006c2e691c511861fcc038806f00e601d4479939912d20b041a68c592b4d23ce426801b0b9a236421f88ef238a230c3f981392dfe23cc9cc891491e7213400d85cd11de4714460885518fe4e64839897291df00fc4ee8b31273226a44b888f911cf438c470d5252dfd23664268869a4ee4fa22e6c84d01a6260c8e288bb21924fa400d884700360dfc0698983131247144bf8437118a1f34460885500e201bc01e803b00e601d49cc896711c2316405681391d660774839861703e6263c9d0891a8037034c038806f003601cc03a85cd130626244c091c5118222ec42a880310c61ecc4bf836b11b210dc21e891b11c204e435595d520e60f7c4ca898f02ca31dc1e99725052d173642686db0f66173421d91fd2a46108c47345cd8f6617344d188d9086e10fc4938869138a27048e288c110aa5cec4774869847627048e288c110de46340ca8a5913921d4c43448d9909a4714b3888ba8b9b213436d89bb08764c5ca9184170b9922c62178310915b474c8fe48a388423f4a442c0d30c4618a44ca9725131d21a6069806f003601cc0b285a32c3a1dac63b972507be5582426c7b31366213445d90ff2192034c4cd885d139e1d4c964825112b22924601861b1465217621d92ce909b034c4cd885d109a25e242ec0d3133600fc8fd90e3139e2cc44d9484da732273c395890a908f00f401f8007085a43ca291c5230d6d210e4798139134920de01f80410dda19da3f7c6f90e2d0d6616c845126cd08c6118886f058a1d4c1b5825b24165ac4b6a974306b117362e689a48fbf02b409c8eb28f23438c3bb842113451c6612d972e8dc70b648d9837f23320a543b0951511651a6e32488a48ae73e6477181c9202515660fc8f308a973e6cb1590148a5700f401d890f1aae11c67548f91038a3dfa173c1791f7509e606f94f12a29039680985b51ef1034e039807100de01d400ec47101060394510827901ca034c238808305ce007450b861b1429007606f8457003a57d4b9e857709a21d8414a9515067e0afc16782d906965b3c4e089a912e228741b584190df21b7c38c955b2bce225a173c0d304f2037c22b84710106005c00c90fd0436156213cc0e508e2020c173935b08e2020c00e80d30a96059429582788a970b9c0728471010627d43128a1485cf03942388a210105039606984710106005c00c80e505ce115c0b2827918fe08ec110854b0381156663f81c08a97059400e852b807e01048a484cf2be6)))) (q (q (ReplayFast.packedGroup 6 0x20a531c58b0b12020a530c6bf0d72012c028857494bf5194311862b15dd291630d861f15d928b65168edd20c607547c94a2d948a07445164a5d80f602041b3425b99222fbc12d8cd294ab5c946114a53a0b241141ca8f92949f302421f8b4e949710e460a4a49887610f45a04a47883600c2522d1cf1f7d290e21d950e9483449c1da4401859210ec20045c18eae222443792cd0cf617043b3440f870e06ac2074a3b90a221bc32e876904a60f7c1d84a33824e0f4a516cf9303a63aaa515cf8b03a63a8a513c6fd10d5227e160889e86931c3416c8451052a46cc371956701320d22512c2b505760ed2510cccf08ae1b4c4c0828f2a2928761b5869a941f0a545074a1b8dfe1be495342d185a2535a09ac11b0269286601980f72351054e022815309ba487a1fec41d07f9213616c91b308a21db44264a1786ee0ec250ac03502e603ec3c640cf8aae033a065c0ed2c02032a507c70b2632131c06f845706920b6c16b89d5005e057caf94a0985b62752394c72907fd281e9ec8836940b140402095bd0d52542a501c17d28a928060cf888293ff13fc9d891c493f304cc1ef83b293eb0aa4b0449eba3ce08dc06d89d493d3150c4ea401ba5aa45fc157829309961d84385961713d6177cb898163030a260400d8574935f115c0b28699052a1c3497184c913aa0364b66403f8dce10ac01f90dc93330d3487549778186031401192d692a30bdc928914a920f024c0dc48d589da1642296c6e10a5a4502294c033007213f436e85790a511c26b408039006a2fb232fc423108d0bde2cb95fe85e70bcc4bb86e9120e10ac01980370eee230c3f982f7058226641628c23118a1f3401a960d03b514b68f2852c85e7241c9cc8c2305e600dc01c803519d629549c189af06d60e72179ca630cbe27a4373895105e628144cc87090c3e29148738c23059223524d9c6f11365235621d8a011fa5197e179871114c61bc44a888d50072003432f8a4513671dc42868615261226ca4a8c95105e628143158a628cbf0bcc30f8a048a5b00dc01c865e85e7298417989f5140d0bce48382f313d214b452286db006600e401a877b1182231442a87cd03b606549988a190b2616ea4fac2f313d214b452280370072105c5008c2305a6241c21489af19d60de452a919b0dde4e1a179c2f31846280401c800d05e6308c4ff8a450ee21b6c4fa897726d627e44cc49f5806600dc2108a0285e7282417988c313ea3382179c7f323de142436d8039001a00dc32f8a550dda1a444cc82f314134e644bb42f3806600dc1794a0793ea25da296c6db006600e427f852d1082230c8e249ff93fe2806211890693ff298436d8033006e27fc4cc8a0112ee280e16282f70fe6230c9114a0194c6188c227895093ff1b6c4fcd1fd14c527d62158906837f07dc0b789692916445a00dc01b037d19f600d867c93e7006c85549f180362f2a4f6c01b2ab9201e00d88068b5f006c2d7453b803614ea4f5c01b219d278e00d8ab093c3006cb7b49dd80365c024edc01b22e9276600d915493ab006c99c49cf803644024e4c01b2a81271600d96ba9383006cae2437d80360df24dec01b277d26ee00d95768cdf006c33749b78036555a4d9c01b2b9d26c600d93ba9123006c448458f8036163a1bdc01b06f526b600d91d09357006c9cd49a98036539a4d3c01b29c922f600d88bc934b006c88249a380364fc24cfc01b2569266e00d930e932f006c9094995803648124c7c01b242922e600d88b89313006c8954985803645ca4c1c01b2189260600d918692ff006c8bb450f8036143a4bdc01b22dd22ae00d88aa92f3006c88c49758036444a017c01b005d020e00d808292e71dcc3b881bc92e305c48a8496f888a06e24b6cbcf08462a4a16ac31705aa0b4c0dc418d803606324b5c5a90b461352279c01b09e647024b4c16f029d259e2148b0e92cb1b74b0148fd800e23f210dc457043525661bc8d16848700dc12149538db2578a142c0070509206604f8818929f1d0417d46918ee649fa1b0c6c70d2108e61b082388e37041c38d43a389b20e8a4a6c1c31b4d12ae19884aa8dc711443714945853652da49ec5a52dd924de37c8cd8819703b4065438387065922498c007251524b60039278924f001c9ca43b1800e0ec21dbc007076d0ece00383b28e9f001c3a7492384164f0a48dc00726a10d7e225835f05160cfa48ac0012825243e003923692170b3cb554909859e55b247ec377285923e6003932a91eb0a84a2b48f38ec25542355c36b0d5523be35f91c891d71d4c9c0400382e2000a293c6dd0a4d239e00d84f70572475a3c8d47523ba1e4246fc3ad2955236645b88d38d12122245bc00728b122c618194f4895b149425648ad8856109c5654885a1de57da441c4232d450ff63c7881506d64ddc35483fc90c30f741ea812b2a9d213600d81b70d8e144cb284847832e3442180c29d245e0c02421c17b02f21daa273d139277a1434a96924d238e139c27491210a82191437894c8906f1614908856d10c24cb240cc01b05ba538a1dac0070769201600d933923111fd600d913d233d1a86159874b0cd21a823d9c03301f21e623c8c1f104591c6e2b180e28b9b01ec03c869e88ab037c3878455247114ae312862b173512b607a84ac85f7062c17d441981fe1e72178c6df05820d34178425b9aaa) (ReplayFast.packedGroup 6 0x5cc3db4fbd85365402285c50b2d65253e39d894e8cfb012c33e493d8a2224f23faca710fe90c0602383009f730b3cb574d51887a35424dbc8512da9114622889b69123115c4484a0b8dee282a4ecc00713b127863af89e09bf3079c0f98df89f6b387c0f38dfe9f3737447cd8e1e846308c46114f3f83da07c479f4f4983e23d227d9c2250b5a049c0174fafad721dea7d4c45b23193e9e22682249ddb1b2c36185709cf30c8c7764b6b8e861d1c17d487590ea19725a3ce7920820a8c82642e1866e0b82577cbb116d60e345a34a459f4e2914577862516093e9e5868b150c322bda7d1d15f22c21fba338d4810ce2518a35cc6b90d820d027d0c9d52c8d3e6e0e18dfe9cef045473b4f739f423dcc7cd81c71f0d3dce7d081d11ee53e867e3906b038640b27cfce65038e37fa7cac46114e226227c5d4f51de13e067e38fbd07223e9a7b5c40f13ce051a7b2cf6503ce07b47f14f65a02a07e47fa4f5f9d8607e475c4f5984a60bc2799c10724693c26a0893629d8f3b1c85d4ef99e1256ea76fc92f1df134462a98d10843308649154e2f9dbe38ba27fc4ff00813b7e0f68f329d9b566c0f68f4e9d8f156c7b54ea79d8e07140e18ea69d5f3abc7c18ecd20213abe76f8ecd038a3aba76fcedf1f2d39dea0280829cbb00348f08e5d09b239da76bc093081206e229bced720e1148629090da83eb07d429b4e8180964db40488e809e8307240e58f069e5b1bc418b4e358d725c2a703ce351c0d3c5ea1289892b0d3b9e7738f5920d53c360e381c31f91204e0e28f16856b0ad492b454b9026152a777d41b1b913b5e78681cf1f993a9676b8eef1d4a074c7d84ed7a09e3b5c0ea8f8c9e1307c40f68f409ddf073c0e88eee80771b0401d4ee79dce3c1c0e2902c9dcf071c7af4a4194825b3a769cf091dcd3ad675a8ed31f1114867b28521038a3a92769c1cf1da53b360e181cf1d993a7674e8f2c9b9f4f342078dce9eff06fc84e4f7d86ee0eca7bad3d124ae0f52740c7470e8a3a027b9c1cb20293be67fb81f9202d37f60228dfc9ceb01ec03b85fa9cdb3ee40e78ef89b6339d47369098902747fc7c381c51d651ec63d88db488e3204c2388db12cba3de27b2c5211ef53b1e76381cf1ef93c26ac88f09039e3f2275ac1c3038a3ad27b1c6ef27912c3e15c8b0e9ebf074c7684f599dca073480a4f4f9d7e073c7ba40b5816a44da7a6cff520ea07dc80a4f4b8f361fe41ab8321064a3d3218cc6bb0d9a0c62791c6bb0d9a0c5a790cfc3038640a278dd087215a07447ed4f0b8d7e4a5a779c6b92d853bc67798ef11f353bcead281d303a23aca778d59d1dc93b9e8368f9d03aa3b9a771cf9d1dce072480b4ee185fa4a2276fc1c91dc13a760e78e9c9d970ddc1da4ec98db24df43b347fb8df21fea762ca7127f2020a2b7c9810add3ab635f96149d533d642ad907a9d473ed484b839521113a8636d8e91a7223382529ca53040e47e47a54e718092011c0218f62911b00d401c80331d590936a4e824d1ce10eee1dd874b0d9a2232720ce411d2137f60248dfc9d3f0a941508fa09d3326042b54e759cda39d2720c0fb1c813a4672080ff01ee3b826eed051040a3fa2497c1e703da3f92495c1ed1bb908067af8ff7040241da446c345111914a64958529125d3a16152829d20913a06098897a9cfb07c47974e5d807203f472e4e3581f638d2703ce071c6939ee07d91de9cf30a8415290429c0f03fc7034e6d85420a94736908e9ceb39b47354e718cae1d2a736c29927be2022735c2a32115397626f91e09c9f003c1304e45809e0aac04142e79a120b9a587c04b161d390e02780829c83390407a80fd1de5390676b80f920a538e64c0910281db38e407680f901e63a32076cee101da3d6271cc0f501fa03bc74c4e37809604040414e35a63e4c6c7b240c189da0302717cf4f04063fa2716c6db1f51030608680c09c574c8c8a04e1d81ae045270bc70d2c2d20be0b9882e86870b6c90b83429c0f03c47ac44e580a21394041422b82e608aa702c0fb01fe42026fec0431e7525c60228970905f05dc0b58ff28f6f05b40bd8f728183005c060449d86420c9479041bf823a06fa233c46908cd04f60b9935f027a1edc005882f093937963a1873707ad151e35d86cb0a8d378677181cd2025202e02380431e992026404880b053a4252405d09910130a7c152909280230a8ca27880910161ef40078011029d373e94f802e93830dfc4e0481388e2074c4094dc1a79a11249b24dbd8d3254c4926802d2ab136c60e581cd1d4111c676484709b4f079c2accda703fa15626d3cf4304063f726cdd15702722d02513c2c9144d0ee634b84eb07724f226c9c215132a0cfa425c1c1109600ba6c8d2f709820a4c041868d05760f526c7c0070ca61d849a94d89859e355e32886ef0da9228e16288a29a2f04849794d1189b651f2684c17702f605f47c74cef8046057c0704ceb8a7e4d0a412c4df104a160a335c24b0666013c278866b224e0be4287947a99b3049caa7412982524eca667c07d2de131fe8c08d6898ef3e0480681cf1d9531660cf8b6e9807388c5b84beda06240cc2928eca979729dc565862b15792db60e481c51f252c3e082808295632ac475780fd1d412ac607c80f51f2d29c6026804f07a5089e9e082270442040c0414a6d9082459a532c04f055e)) (q (ReplayFast.packedGroup 6 0x1d4caee96732d1658f46368d288cf31b6c6218d1d2d161a643bb8be909ce230c5368cfc807f113401f423990de1b64b6d869a807f08e401f8679198e33c43b083e711fa186420b880719c919e633c8c759ab630a663a96948cf330a421186790c321d841bb8ce72d9e0f9c4038dc5205e58e45ff83b518ee0b241a6825311861fcc9524807847616b43b8876119ce5b3c1f38d8f1b8a0a4c14a902f0b520df440389cf04463384a0f88c310e618dc7578579186a26645ef4c29884634fc3b0837719ce5b3c1f38c771b8a0a5481788c3076a31045f387f31eb100fe614803f179f189430d8cbe807f189411d85ad0ec20ddc67396cf07ce37141498295205e0ed41be8c19179e094c65582c1007d30a6614861b0c4a34cc3958bba9853108c36d91fd0c3618945dd90db22112eee11d85ad0ec20ddc67396cf07ce37141498295205e0ed41be8bbb04a630a461ec2c5007d2f4e5e9826f19bd22465fe95071ae108e611c889118f2334c67884291879224611c84230d2a2244644cd5b1a76296cb4a489188461b6c30c88912622328450e8d4e9123108c67088c110de224461fc8cb192122462118ce1117643fc460886f10aa230c43986db04760dac448973b0df608ec3ab8c3f2d1654dcb398c6d8d8236f261fcc4d2d3a06541108223277a3714a0f8d050a9615e431b8eae9123108c67088c110de215446188730db65cec37d8d550eae254cb1986151a091a566458d25187a34fa11cc2390d2a189488246958c4a31b465d8c3d198908e63ad823b0c361d8411c8c9b22264424a98852f1c2e148c34a8693112130f636d8595143b04e42f58fae847308ec2d68a1d04721894211875b1912348c61e8595027217ac34c968b1f5e139c5ee4239847616b421186db0df233848fe88c3118218944398855187e54c429786992d1646dc01385170d26139c45597210186364c2bb82391f5930fe61b973b181528762118a1d0c4a322469c8d2306d61924429c13910a530f66448a47187d28763ad86db0df233848fe88c3118218944398a1d2a6214bc34c9065236e009c28b84eb1b2622aa50ecc37187a302c2ca8a1ca227108c52391fd0db6327a64dc61b19361f76a98852f2d1641947f280270a46414c21a883f0fba11c264dc4230eb6442452391fd0dc2326a884c62518754416214842318d94406214842318e5216645088590ef540062e485c520011ca639495e4a1fb10ac1a68e2c903f1e1c40f50f1a1e233b2879d60721e30c84b0850efa2ce21044618ce0a1d702ac11950e7aaea0f72229c453136306cc9e089b090cf0dac43350dd858a437286fc75b2132450286dc761219f0a54b6744b38ece0a740be836b096648ca862cce12133230c460888b10de4262200c43b21be100220cc17d09ba106284cc32f0b8a1d9a83fc59525325a52817c43311f93a9ea3c868b0526131c4e74d9394e23f9414a815b1b2527a675389e8a013094c01f4f8fa24e3b2a7c4cf89038e072c7ce4f899f12074480b4f0da05e3c348364813a0fe204c81d4ed99b6e383a63bc42319c12db663b8b6d1dba070c75549a38e8a1ce44d149e99f1e3b640e49008893b16b44f443238646073c24e450d89de1dc428694c32e6e181c90089d493471d1c4d18f009dff409c7df81c91dfd423e735908f0542426285fc415086942ee3b886bf0d8e1434ac650b9a01607e47f64ff18b9217147f850b1a12a40341028fdca15f3d4c0fe900aa15b29c47e650ab8f6e20bc7cc509d89d6516c5324547801a123c2a34e2b9b120b3c9f94499893238aa4bcc979298102460489433051e00ba2fac56b0bea15b284dc4f114c9425e38d8027295d42560fc81ff1fdd09961f38265142d424e6678478a1170c0c23c508986d61df205ac0f50169101621d8404a10f1cb4a655081915a2a8283dcdd5084631e283bc70f1b1141c69cc8906a0d74a54564841d15b141660869342a0a701ecb94505188422dc27f2c29507a539e673c8fe48327064c041504d800e4d4a824c34d189941161f388fca0870f9c23c5041a88610f421f8aa49fff00949554ffd9baa2b2a7f5c75315562afc568841d006131be210842718dd3eb61f583e901052f0e2158bc29ebb10842138ab8930706cc4c14f4f8a422d1c1528ea69b2b387c0e28d949d3b3d3c7fa4e8f9d3a3d7273ccfff087a3faa24ec49d06420c94747449d9cf23a5a191c49d1f5a0c8c7944f4d88ae0f4a0f2cf4d03ca07ac0f0903483cb3f8c0f28ffca06740cc82a80f71dc940ce07d80f51de940c621c950ea053012c028856ca0270a4c0174fff96de10ec5a549e993d20f5a7f9cad1155647ec54a47cf804a52323e5c36b03ae1f2c3e790ff118e4ae27f5c43f18493f966788bb7087231aa7abc5570aa63d5a79fcf3f2b3539f636d94df19c1384e37c86f7176937b60fe8f54811f136c0474da78d061c426d1c6130a3227122accda70ab207b473e4d9f9b3e37b40fe8da29b3f079c0f88d9e9bf337e46f681ff1c2525564b186a512a93f6e1a68bd69faf049c9794a33946606e27e6c9d507ad1e4607e879090c31d24430453b8a7614ba7e5cfeb2b3d0b9e0b982e69b4f06546d34e2b8dc238aa067c0f3019d266636f899889cf1854273452b8c3e14aa7e4c29b26250b8604d82e0827f05ac09f4f0982123c2276bc12d1dad39ae1528e6a8f6f) (q (ReplayFast.packedGroup 6 0x222c439886f10c643fc1fb827d0512232c36d84231ab2353cb039611033e0c8439443f79196313213ecc77118221bc46188731116232c3ab86fd10de1b6c50f8d5914463414b0396112a3a1704505876704fa0d440be836b0afe51521ccc4b107ee0e6429d44b189ce1a6a1ccc3f70846153c36d86f923fa12c434d8399131a26446298c4f033e219452c8ced2a2238b444b829d0be217cc064972089631be4226823b0b5a153c0ef85fd09ce0a246298c43229630b44618a0b0c5e38b46769511111615fc2c08871053a17cca23832e87ef113411d85ad08461d6c38084e7051212c43958c67189630cc32590df0b2a17ac373907f059a318c8c28faf06d20fdc609950702660f9c1da9009177d1c0634d87008963108c36d91fd0eb6139c8a588c110de43144658c488733286c380839918aa12c46af439988461b6c8fe898d1322314c8a588c3118238b46769511111621cc437829d07320cba380c4230eb6186c3808d7518ba437c8fd889122251c0636d91fd0b611a6e226823b0ba316b4aad87d70a46049c51045b18eb6431462d40db847615f42d880db191235b206dc7610a1a11342118c77117643fc2e88c5719320dacb4e8195033e036c6b045d198ee2304437844d187e31dc45d90ff1182215436d87610a1a108c1b585d10efa5a743598c4d0eae41fa2e8c195033e036cb9d8d4e81b708840ad93310b52036a2d8c57d0ec21434226823b0b5a108c2e8853b0db61be467091fd1182310c60688030ea6205c1b592ef189e0f7c28985b1098e16644f5849d04464dbc4e745d18afa1d84286844d047616b4211861b0ba21cac6258c130b2a17ac09c869b18ba0a24619469b8dce3eba2e8c61b0eb61d8428684230db61be467091fd118221542e88c452e76303a2e8c51308463384460886f0ec211342d685b1098e27ac06d81b11d4e1a243b483df1f41036e38587610b5a4cc411187490b56036c06a8d91005d16c6385856b0b3715dc750459981aa036c3b0844d098e13044f58fa1051a020a2bec761089a08ec2d683772d9e339c8f3855185260a34531815f1302278a29dc72b18a9143670b8a0e89cf115c63087490b5616a43d1853b144112c6164843b14010df63a99674859b0dac429414da4a216da01fc03f029a0b346b68cdd147228f46978d6b0ff6108c165c64b0db61d546708e2d11862304445887310de581c33d87152a3a1d9c14e84b10afa15440be87990d6e1fac16482cb04fd0a261be802522721d1439d8733277a185411d844d248e0a242c786451cea14342fd42cd829a00fc16687dd034229b43ac86ff0c96108c36d91fd096627ec4fb8d270832067c2cb80411c5a33b434d85070a0a0a741b883732bf512ce37f84e688331b6c3ac86ff13f627dc6708e2d2a2233b446188c1053a222c439886f0cf60e66b9084192a390b361668cdb197a308c3fd86db096a452a166c3991a5a35a46a296950e56230c45d8c5521924604166836b2d7e325c37486e117ee4e0c6b242cdad2a230c44591ef0e0a1d643958c551182192c51a8a3108464b342c985990b3644e468696212b46441c16682cb17ee35943c593830fc2325c09c85b1073a488412f43998bfa077c3fd83990966108c273c6db19c212d6461887311161d6433d85532e4112ce36d842313f627dc68e8c771c5a18bca888ced118620042f9829d10e652e4b90439988461b6c8fe8d2b145e314c3a98ce124b2230c460843710e6200c2738d0b22720df49de87490e760a3caa282172d9e094c1ef8399192906866ae861f1a55053601f81a1096634fc6c084b50eba33c46ad85952d2a17ac46188c11116216c43787010ba255ec13d814d07be11341e944b38966331c611923f19a5216636d88588967283421184b318ee230c44588a0941b108c36d8777118221bc4658d5889671b6c3fd8d3d142228343ae8e2d0eee230c460888b10e621bc2e096070cf61c54259951c8d374a6463b41a1807e068434d861b12db1894699469b979e108c30d84878c4a1d6c8628d30834300fc24382510c4a308c3ad90c5085644144b69507124e06846604487890e189434d4c6d919a2eee3c787788d3730a469144878c4a108c3ad90c508463384460886f1196348201fc03f090e1a6c6b68cdd1a5e358436d86fb0846067c2808779118622ec439886321fe180c3948725086e35cc35b969718ad1a6e34d8a6d9abe201e30f8d2c8d371a6c3eeccd50c3e32f234dc6db084647f4347829508ae1d8437c87531c5a1ddc1a588c104765b3cb4586b910de1f74b398dbc8d1f30e430f8c4e890f121c6b68cdd1a5e108c6a3868f19321134403468f8ec21b6c21187771182200c4618873147e1aac1ef86791a1e44e41be93bd0e920a4c10b46798df61b6cae64487890e336c51b872b2d2a1d4c62a88c10a5e115c34c953110de13ac013954d0ed227141ef8d92890f121c8a588c110de230c4398753197a1be436d823b0cf232bc30a96328cf321cc273c6db14d9121e3b0823b089a16b424391390c2a0df427393bd0e92491c1448293042e163caeb868e890f108c36d91fd0cf231dc45d90ff118221bc4618873047611342d6869b090e29b62bc9720890f1be461686992a6258f48db87532a9a009c24382bf2bd222aa34dcc77118221bc461887323de113436d842323fa1be461c8cf51776) (ReplayFast.packedGroup 6 0x6260c4803f03be089c22a8291143606841f1861b192e30345d28c9487c7286c1f784292536186c46188c1117621cc43790c927321d4c3c18465088231544c68c5313221ffc36d8ced2a225474b08829d1d420f8ca5c4465a53623143e688c110de230c21484651ad228c451a8bf70c961ba416086b70a0e14142ff8601259a35141b7836d02725ac43c281db03ae1f448754465a536230c43986db21e24a6c461887313322fd20d0c03f08aa0a4422489b10ea64e6410e84650342324c64f90c5193906863a981a1118221544618873096614346af973b1a991436862899917e113062ca92548967068446188731aea26645fd446598ba16c462744558892457423690d8852300fc22489b105224e6422a8c15194e32a45e6870321f9115694d88c310e6119422a8d6c88cb4a6c461887311162304214859d08ca31ac4ce8c6913424b3436d96072c221bdca88836d053a09fc75085ef2d41119694d88c110aa230c4398465096634ec8398d5a89671b6cb08834d24ea2fba232cd8113323012148cd611af235dc6508c5f0dee10a43d48e2d11820d342e08bff06d249ea113c189007e0a449cc92930ef2230443782270eae1d4c6b642918db6062401f9399096610443bb88c3118221cc4378291044e1d4c22acc5713322fe2148c449047616b423280df08aa589414881af1f66131c71c44b38db6062401f87570eea23044378227889208ec2d6870b06fe1d848f382270ed20f7c1ea83d7051a0a4c344815f090f298c74c42278ec24654345947908f6130414681ab02be089a23dc7610d1651e4263901288331bec6174411885210ac5e342c7a7322f320d0d0e319c22ff20c4c03f2d6a00fc0c4963f273211240d082c7085610a45e6861f17890b1e01f844927320624b1f81a108320b1c01f963f089208ec0ef86db19c222ec43184110c3e32646a3972724aa56f42478195232a088c8d9916d283e53a401d441199c222ec86488c110de230c44586db0a3a0fbc6418d2f13f627dc5f086f927d21d4c68e859724aa04e47d796b109c20dfc208868f088255344108d2b104e0e8c197441199c2230c3f9834d05ea0bc473e80ab04ae55f20d0c1a1043b10ac2148bc8834306846938d6117e2357c67084b30db61bec4618d5d10e60b0c10e868e85873384144c8c310e626620d0c5a10342328436d8d4f262228720d0c6250341087616c95368343321467088c110aa5cec68f4189807e4e640c4929d231e0c1c0ca81a10a1a0b1c2cc8550834314ec0d0821d0c4a10ac5ff421d88562f8a0d0c5a10512442431286db19ee2f8c3bd95252df9062601f9399089208ec0d09193043a10442388f6b0312424a10ec23b08924e6410e89bd082e0b0c23d8d2f1ada343c8778bf888f7143440391b30aa10b0e23684170476112410e89bd0586106630d86190d290b0e2d084870afa295c2bf41a1807e4e6422481df032a06ac0d781b303424f3420c850d0a2200bc23d82c30b331664215861f17f116662158be08a1b2fc4215850c8833065429d9399036610642cc88ad17fd16660d986250852321220cd399036616840d984190afb34d468a90ef17fd10660d9957f0afd068601f840b08da105c9cc81b3032a11240ef857d0b32143416185050b3e106440386db008215449b481a0883327fc68741a18c3e10640d045998a7616642d0c96d1af1166624393690afe0a2662f8d351a2a0a245ff457fa212189436d8cf7190a2f8c470877a8afb00fc224823b0b5a105c9cc942f036606bc0d5819503be00bc23d82c3282a185c29d857d0c4a34546508d4f0fbe2ffa2beccf7190a347c3ef8be28587143416182c7900e35b2161c6db0ef6230c42082c31a5e343c8b38bf885871dec460886f118621cc42086f90c3e1d4c6418cf513f627dc5f089ff015a1c942d089672e562594421823305860b1c3c445518db61dec46187f30aa2315c68796fd17f1154630f868f19ea5bf45f0450d9a4e2fc468390ef1abd121e286848710b234d229dc59d0c32186c4ff8cfa8a2327f430f8a3e8a1b34c43128d7689631e9c067447f81f255f206ac39901a90bd636f834d05820bd21fbc2c505922efa144c579113d09f6a50856c81b7273c45540d588ae174201fc03f01b603546788cdd19a61b6c2f587752a222304611885520e604e42be8c7881ab036c06a82510511035606d86db007e035461184b10eea1d6436d88c3117609f4445887321923074b0396110642457a1f5c7592189035611d86db007e15f41f5842918e2186c8a59101118621cc06a43eb807e15f4226823b0b5a1be436d8ce1118623048f7887310aa200c06a83f719aa332463885970ea604e492a82391f5e123c66b85e908fe1d841f589eb248e08dc2cc8511091911fe24781390afa08ec2a7814b0a1a370c8548dc71f2218dc30b8fc30a3a1bb488e80fd104a0afc23f86b68a1b15f43b0844d047616b4234843509ce119c2a883d489cf1cd41b495bf25090fde30d8c732e76332a06ac70b089a16b428997210aee15ac9eb84c10b3203547d643998ec21432144ccdb0c36338a13ec759213109e637b96070cf609ec257827881b7108c01f823b089a16b406d84b1073209f46b68a3d1ad6315c51c8d4718ee1bdc4608e2d2a2233b4437834f06a217c42f983212a3a543ca2a427d98ea31dc46188c11176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed4abe83571d45002622d87210e721d1c004824d05520f52004c0010d9a1d1c1da8393100e0b8c2ab80430012320c6d48d991b4a0cd46ce455799363274006803900ca1e6c41e87d50aae08d46444557801a123c7778c830aae210a3dac00d00721e5cabe87b51c3237244a68dfa88b30a9450143638ca62b1c1b18ac8849b003424787390e8a1cfc32886570e6211641264cbd961632ee3128af4827b16d409e4c898e8e0ed46448e0a8003000470c80ff1c11328e6ef8a80848738a41218e3298ef1854a1043bb877e0eea1c9cc7707260a847124c739bc631ca64ec00d09be138473f4c9b9b9a50f2644c00d091e328a0e3ce3f1bde071c70449cd884649cc4e64c85801a00e49fa8e85054a37c2641cd9d1b42070c6cc4c77872638ea63ac6cb0cae19540db89a698e7386c0b88dd698cf011c0228dd898c73b646db8deb039636e245cc8b908693186093890698a70084034814494573e7c70f49f7a262285c1e987612cdd074e0e989f7064e1ede78f81d51d19074e0e881d314560c9c74546118f6e28b430883271e4e073c74a4c4f837a4d0489a4c3f87ce285a34ec06d00d61a72507c739141d2906aa384330e721d1c3288a4098130ddc8988c0907a530be6c7869e985b112c89f4c139cda416a604c7612c120ed25fdc73b08cd2f8e03f807d0d3d2dae39e8b6a979f1ffcb634bc99fde3af40e28fe0978b36146c38e0f03aa36e25e1d0e707ad2efe214842b16492e961e993cf052d2d1e5ae8baf0e322cd2100cf13115a07ac10046778b9a1a5c05f8677004e56b22e3c5c71ea5295e83d8a570a7529b62148423169d295e21d8429149d1a1e343869692972d8c21d8b3e8d37252c34d81c703a23dea51acb47054a3a7c15081c32031252e8278fb103864082296c52d129528c632987710a264bd2510c121120d1c0e3818de103a6071c7674a1d889650ca508cdbf1c12070c6f74a0f8e8e119a506c74929a128062f28bb716962d745238b6e93ff373c0d7802e91031d4c440876a915b22b47fb417b93fe05cc0bd8fd893ff42140bb8f9c93f73bdc7db81cf20ad27de51581d51da927ae0b28763055a54d4b9c855e933720fca0a92ff029601fc41749918ec63f3244fcfc31e06073c8334573913e15ca4c6cfdb184d26260498617017e1dc430485cd0d0216824b2ceb51dc5069e08581a6913b22740e981c71d6d227675c81cd1fb9069e0d3958c849f093cb2644a98d1212a2448d1af214921d684f9025039a3bf242cc45b1dcd20be2d185e10bc61d7c44e480b8aae20923c4c2a50f11201e22d90be8f6f3bac7d581cf20951c063db882e8ce31b2c85d45e58312058411d85e5035254f4a0a86711de211a422d89648ce308ec0c481612a5a21d4a408fa68bcb05842f281888b430bfc18786d48b1b202c7a5455f8bc201444cd45418a825614338959486eb3c1c2d0902c82c308ec0b087011122062431e88591dce3dcc41f81592816088410f85e10e6e1d7ca3194810abe0dd419e92be82c350540c4889110b21c04778863d02c211244034161a0b2576c29181610b19201e2d688068fd31fa4411485983121c04234863d08b61f5a2c6c63d0b0a16342f08859099d259e83a81c51e21209e78c81c521051c0641381891122191497f854b1de211a422d8701085e259a380c1890c8a4bfc3808ef0904f0624448864525fe209c4c4846d1ee5262632285f70bf253d423085ad1311154e2a98ec6904f0624448864525fe209c7d48f72904f11344c68189112219142fc85f725fe11e415688271c6e0aec78d498d831211a49ac96d68aa7154c2ab8f6892db3d5c75449678a4625960b2876309391fee2d681650ec61fea417c82f215605c47b64827844a088c0b095da9003209c40090c091c31a0c2e6489190a62242456cec1039e3dda450d09d0d12173244fc89f1d6207147c2489f839e070c7674789853a407234dc69b200d1a3e34787889087160c413c4e3104d11f67498f25039e3d42191c32308f90b9e1738d09108521662f080510ebe132c42c970e8ff7150c3fd489183120594448475d8eba41a22bec4290af9224622688908e0741a4381902a912318cc0c485e100a218ec2a182210ec61fea394c7291fd91f5e3b187d690eb05940c4485ba02e3e740e5906c900f1d8c403485981261fea429c2ad0311210e82e817502f23e623eece9b0fba3d6a413c4df2169201e04982ad0ff5200627090b28ff75ce44cd816103811f7e831902703863efa3eec1cf1e55115e0b2845704411f5e0b2930b22b11e8e27184df214d1e2e02380431ec1115e0b284572cc91e2679090668ebb3f1481547299ede073c75d4703838a3c12380c2ad08691a6e0e58f8c8d2b1a04388468f8d1e071c0e88f828d1f40440e58f968cf73e247864619918622ec44590ff2d3e57bc61146119ea6418c193904a8bff41747dd81cf1df51746271879c8b8f3c9c0e18f4482b3052c0a492ff02b10c069e6973881e303c418045b19856312c2bc8c36834f042c0d385308b4307247e3459f8b7e171a2ccd415029216ac308457f869a39f22bec423178515466ad904917dd14ee21484231811144645684291799143636c88748967415481181c51de911962a584072405062601f96b503110bd605282f487c71bb40529660852300b42684227a39a1d320d0c0f90b05) (ReplayFast.packedGroup 6 0x208c3ff83490f5a17344aa80cf01c652e43ee4303965a189459442ff8b622d0c4368b3c83a3452c4618841038e2cdc5bf91671719071e3a9966c834f2e845cb886d16f902c630b82ff08e2520405880f18a264cc42b88ca50b521b240e340b188e2520430b89db0d1e02c41b0855908ba11841e683cf05ce1a6c3c480f10c260aa4b2940f180021a6c238948106c215641e783cd086e1dc439981d1290e39c403b80c5017e0b8c04281a720f61d743d185c701e2287c4f78709147103c6a5c80f10f4e51d482541a790d233a2058c0010c2e276c2388771077602c4ac3830902160c0c0d390bb273e0ccc0988612816300044ed83bb08e2520423c83df01621224249833f052a173485d44938c261d24098827b11e6124c5db923b1769124e20f8ce8891339e420f845196fe15e45c6441fa2960f663a98cf881630eec3ef83b70afa4a5483d910501625a2c2bc827b22e22dea1ddc43708960ede1db8b5f169a543c5b843b78ea62804187d27722bd0bfe30b846908da116c4f6843505fe144c18743af83e642c21c9c70f1b120b3c1a091a50ad50d9615293f485ff185c4f68435061e146430289c505fe0d8419680e92d1617321b0c36103fe07cc1038f4286c30d846f6900c86c3079c0f88f4685ff10d417182e705fe22342b98eaf13d214847208b6d09c60a94756835b06c2173419643618d8e1b4c1a289f506470c8c2c6435b8ec20d8445b8f00861f00043b886130e661d2439d85ab02620f5cb16948700fe574434f92850d063b8217fc001086a0b8c20b948106160bfc7d2830f0d8e145c85d834500f613341ad8bb70ea628021adc93706b62dfc5c683638af23a821adc7531c0e1de436d8e2d1186230451a887310de5c843b3876909c60d6c49f862512650d6e50193d327ea291c4b68b62861f0004185830f0ee2184c2d0873302621a0c33b433587ce3df218cca8114f621b453f42ef91420f62175c001290a049c3a7866101410ade00086970b9a1bbc91a80a1024e3f2a154c0010ee2184c35f86d30a2e146485d836513aa414c334874a84fb2c34574886d160509d65708af9264e2c1a135c0010ee24d5cad981b9013e026465281c684cb0004b6f424d8c5618a457642438f1e452a0fac6f90e0a2bd20e8c4eb238d05865bf81611731054e0a98a7a838f28c413e416189062ec20a9ca7f150a2a246668a7c828329c44c8413d8b0a150209bc41d211102460258090802305b400840818e76020209ac1e7212904c639d8860817b10cc132404f809e278a008c1eb002102ee0b88152817313ac46c40b589ba25c2058c6b9121102062d5845080bb11cc7ca40439f163dca00cc6e91145003615181348003000409b8e88800318dc361800100961b2c02885750e8a1ce45f2869d009a18cc6ef87b113f9002661184211539000631b86330c7600346e2800d0002151c00486cb0e8a195c32a8bc51936185c309867d024e00bc04281371c423a0c3c88db4801b00042a3800d091e1ce43a286510ca6195463985e30032010c78a8eed09aa377c02e8ae115da2c1c20f91a10926126c6d780131b59017600c80090002017402181370caa194c3a287390bc63c5477684d51bbe1944acc835b0e8e39a41d884108087151c021405d9e460c64a1182b68033000400481371cc62f14639800d1cd238847418d971c9237a4177852503da02d2000c0011b8a398c004800127d6020436686bb0626508c00c81371c4238046f489151ca1006636686bb062650ac135942305c61d1439c85e318e601743a393eb08263274006848f0d86194c32a81c7007e04dc02180b9017625ec0a0801909f21354aca8cb32866319c18e8c8481031d1439c85e30e8e1cc478086cd0826194c32a946303ea3bb410f84d51bbe2cb45408b9b16ce10ac0cf8df48003002439c87450e8e194432b873101021c846318f010c2e1474000834b26060edc2398dbb06c500063908c9d001a123c3a38731000202c41d981371b6202f2058c0010e42327400683c3026e02c405ece871c42374c09e8e008103326c0048c9d0e721b343a386510d76194c32b805d017a02041a58697260653d41db82e308e636ec726824302620d8a040c7450e72002405e85e30126017464d8c9d001a00e424787470e7e194432986570e6204dc0b083b31b62093413a83af0102319c244879b2832374c72e87d504660744495424d801a123c3a383b30e6236c402e80390e721b3439f8653114e01ec2448e691c42374ca0681d11cb9058600480bd01260f9c39c86c30e8a1b343a3873f0d761cc49f78313114e518c03c83bb08ba0f72098ce2103a2374a05ec0090e721d143a386530caa318c09880bd03ea178c776821f09aa328a004c0090a8e1ce436186cb0e8a1b343a386530cae195439886171346184c63a8a0f0cfa3bb4234845b08da0d140b093ab099e02049c94161824e1ce43a38a412c5a22e2004c0091b8a283a021c7450e721d1c39882ea801311b439c87450e8e1cc42348a0f0e423c0430b851d026e00247ea83b5008609340b093fd11d10936a3182e30726326c99b94330a9e0c741268c891cf63922126c001001a123c7778a111086213c1ab4043a8c60b8c7ea83930e8e0ed40008c9b193a003401c879b0faa010c0ef816104663222021c0010726003401c879b0ff24cdca19854f063a)) (q (ReplayFast.packedGroup 6 0x17f43b1844b2756178c45084eb0792521423e841f0cc219a436486c70d2a15a434083130c26153c703878b0d3e50bc14c898b113e52d4438862c883f1d3c958869682c30adc30b80b108b611a42368161077610d400084170b461dc43b180f12756178c39a83cb1b463b5c275815d110a027c04c8e77067e1b5c3778ca519c2102649b88c3117621cc87f87150a8e211c6328c3512a631021ddc26b0c2d058620b8b5f1732058494d88c1100603c41bf84e708690ade30b80b10b460adc1dd8409083e12c429dc7630bc6058c63081b9145a026415cc1f3040e0ae2258c471091352041b0441f886e185c2d1876308964eac257930d083d11f60008771290a1d3c33082eb055311c41549476883f1be436d8d5118464e9c187862b2209102630b83238b46276c86181b50c12111419143bb87260eea1fbc7d904650eee37c91530696107a191d3cd061300bc24684eb13760bfe91890f508f10ade30b80b108b611a423682b7086a0bfc1848617000210d420b85a30ee21d8c07893ab0bc61cd41e58da31dae13ac0ae8885013e026419f8e770dae0c3e37c877b1aa222ec86487530c564b2460c42ff886a11a422d82ff06134914b9286971ec61cd407842ff886a0b8c00082e7082e1be42d187710db61dec8a988c3118222ec420887310de4324294972101fe1d8c07887530ece1da49f485e30e6a0f2c27182a51b463b5c442809906450ade234845b04d727b420480f18ec60f5445093aa81cb10f43148ad2816302c430b80cf04fa1d4c18c80e501e2144c93b92c922be10f43148aa515a60b6404091b32afe11b417f40f1849a09f2072c43704fa1d4c18780cf95ce2c044368b0a816302c419a80b1019e185c3b8841708d211b4216843305ce039430386092b6650bc4468e4101e200041c48377209a363c51285cd29421a7c2fa807f09ae48749218e2f1bfa5a6c79a40f1a85e56cc30b86090c0e1dc40d383cf00021b6c720838906ee41346c78a250b9a528434f85f500fe135c90e9243181237f418e830306120b9cb4d83530bfe304c23e84b12971039600082e70ee20dec078836126da22342b98eaf13d214845b68e4103e6138c15281ff201e3b0c07285251a0a277c315957c81e32894173838901e222342b98eaf13d2148472084e32d3624fc2f5893881e3520406180c501e2009c01180770b9a54c410cc1671811033e22e845b1ef902c630b87710162181c30480cf0912086415b826b22d211cc51681f3040e0ae404c94f3066228ca15cc7b71ea509ae23c8cd9057209ac2d8853b252a41ec21f8868857328b410281f31fda3db40ea8eb8856f0eec23c82b90b19086605880cf0912118410c426ba68650bc2e690530e1a362210cc4370c2e181c0ca8445089609ac83585b1043209441fb888284d710dc30b8607032a21a483d85b11d4a227c3898557131a08663e787711de60c4417582b712363f2c3b0826b043116c6a408c611f9512260d383cf0726159c244430986121fba2c6c1b52a664f34abf8ba5199e059a244c3cf034e107e23c83df083d0eee86181b5279a0dfc017848d114213ac459876124610e4e22283ba819f02c4234846d08b6033a174c1392c89033e30b8609032a1dc406782e90a8210d41c98e790912094416488828a83185c266c3ef04a112266198c4b10da3152174c0cf099a105c30b8609032a1dc42a084350726122417485370937126c2c688ae8937126c21c8cd31196337229bc43f087a18a460e42e985d214dc787871310d2155cb258cd28a83033c26684170c2e18243038195085e102ca1782ff0a8215442d0c77911862304439886f093626645ef8bef10da2fe22a8c43f0ef223140f986290f9a075c6218139181915061748edb0a6e3c3c0e385510aea04e475585250bd6343a266c4170c2e18243b881a7079e1be43a98c6d0f06133421a83930ef2230442a886f03a21d9c21d8b650bd62d9a266c1a7082e1824303842f08160bfc249c77911862304439885503a226645968b2710da2caa0e8cb3916865cec5a040cf882e185c3048771019e0744ad984350912133424985410ef21b6c46188c110e621bc2d09531059e1a5c2e68d572ae64874a8f807f040a07cc10392e11e61168649b87150a8e10e424dc49b1899124e674843d092654c416785cd184655cc13d889b110e16363c78ce0899b14dc78784cd0ef222ec87f8575251a151c1284575aad232422abd1c30e4e313460a82cd18ad151e6638579197113360e38ce883a3105c304860707de10bc205942f05fe48ac0e88493099a15066b68d5b10da346a266c9372296454c46188c10aa221cc437849b064a26647e787dc8937232c62b4493887e18ac3148c3883a30ba476d8f0f04a2071c0e842ff836e0d242e6957311420a3c24689a683a348ac2a885b51e5207c47c940cf85ce105c30b86090ee2069c1e780cf2b6610d40e882ff0df2452c36d939085ff0b8c0d383cf0df2452c8a988c301fe2104445852905fe0c74a9882cf0d2e17344aa8d572ae6547c26b836586ca107a17fc2ff08762d945b0886d16cd1226000934318c2168447083d283a30f3c0e381a6819f0f3c0d38417085e06dca17888d019e07421e7cb7f174621b45cc40cf834e1b6c37c80cf1d210c265dd8896819f069c37c83ef2296454c461888b06060d341a9844105fe) (q (ReplayFast.packedGroup 6 0x52044839169285e04b4b8b80d1220a10a43128b5681a302bc9ee872d07ae0f7c1ec40b7886e2594a4083612902452c4608855118621cc44588410db610dc10b852f12aa02dc0688223863a200417182cf06ba0d14703833f2e2e1b1c1e185290c260b9c3998db127ea1fba05bd481016e0346ac380c3018a058438780d0816f14bc1ae971725860cfc363828f0c2622ac3a4873b12d602dc1eb84f91f59085e0e8843b16ce2d3cb9d8b64834f21a430b8153024a181c30481a683a704e47ce41a7a732054c0da81b7032a10dc400914b1186231444587cd034e33640b382e700fe01f403b81d30c5210442a8852f2afe0b64236957304f60a3c4d3848d095e5aa45fa8c951a164b6c6a141d3a296230442a88c311161e3c446939902c211ec2fa84d1095e00b41388217052e038424981d303a1085e9cc83ef086e0c7422088212afe2554236840b1c8255cc13d96a90f362ccc5ad8e6b06a6095c15341a7886e069c0f982051fed069e8a58153273205845df8ed300024e641bf846908ce102c1e9872d27a219d437995df0925058646088551186210418181b116a62e04b9d8b82826b144cb134125a5f2054a091d70315a502c62f287791186222c33f80b081d313244d540d98c52094464b8d0d087a191a058cb7b172a120c5d640af815e18945c08b7309062e1a057cb77171e120c5ce409f8c2e027c09180e9019e185c3b8827d015e04d400080071b8a185c3b8837b024a033c37c8753016249dc3c1862b086e088418c40af8db60524a0a80af0b564cc406c80b0824737142d185e30bc21d7c275869f224620ba078d0b903ce07b47ef40e9813e185c3b88189024603c407481358c0e4d3403e807f185d03a600081890246001c6e2877106f603a4092c51326621cec09283ab00fe01f434f870b05de15aa074c18902460dec6e28771026a0f3c2ac80a308ba118422d83b102c2051401180e882c3000411a41358002001c0c48dc50ee2085c0b08135034d05860008189042e001c6e2877102c204d62ac813508ba11841d882230e76049411ac0772ba2038c0738665067a0ce41a142238ab2184c28c80e9889603a20b0c0010df2085c00387710ea6058439d81250756574494383030856454cb36834b086e11e20b0c7530df2085c309822322a60d2c23c83a902c1088e37c843708c21e0c78588cd06061e3c97542179b8a0eb410b4135a16204d4314862b03e62fb467a421797f605820d8c62522ce2dda0b0c7710c261afc3e38d8f0d2d048e6e2814b029250549fd807f00fa01dc0148023024616ac34f88ab017e4cc435f832d0ab2069c1e786f902a605840d8856708f106c63a9843708c20edc3c192c50afa31b20b0d33108da10d41ad8eac82a7276c22d89ec81e325dc94390532ba231da06dc135216207b47f040a3a16207b40f98bc8813f185c04f95350c2e26f401f80cf04fa028c3a986db089a02bc3f7834b08f20f7c3b48243115d036631295e315c102c60788aec815f090c44b40a38c2e1dc422d846908da028c30381b1035a02bc21a8377144a0ed46c7869f0d2e13ac134884a815f000430b81ad0c1206c430380af042a056c058856d0ae2329427589890d9239da058c00102b6185c0d686090362181c13e877101621d849b7968b10961a544508ee1042e1cd494282750c4a03c2058c6970b9a4d0c26986ef091a212c4ea824f05a102be1e988a1091a212c856824b0e5a4a1434340a38442088c000948104fa185c3b8815f015e10d41bd83b501621cec2d4860507aa0b84893824b0cca036c36a80a301b2369a058c7710c26363c35f85170a325bec34b40af8002520430b8771015e1ccc3a4873b0b5218141ea80b10d063b8494282750c4a013c078caeb10da2b72058c0010ee21a5c377928504ce558ca7f80da815f4cc43098da30d7e145c28c8ead005e0d6c12782d10d2d027e0b080b1015e000430b85a301e20aa427588a10ee21d8c33685e3024e0c8c63081b9013e054c17f93a70d0216bc5e582351baa2a2c5748adb156e10e4850423583ea41049f388cd24ee0ff456c4153800231842578195086e118417594850dea1a04779813b02a62b2c3238ae882a74c3400c8a9c81e300042d186130a32145c36990e50ee21d8c1c18da313e24eac017841f0cd213aca9f84ce815f185c058816108b611a423683bb056e00042d182a909d62284ad982e70cda03c41e984351dae27540ae82e31c82021404f80991cee3294377830d1796054c52982350fa6476405781f303e23a5a15bc5a31b4603c2154c5df0bc21d7c5f1924282c3000430b80b10cda0582135d1632bc5058630b80b102c20adc13583090b461d8c9d585e309d6058c0ae82a908f23c5c4ca8e79145909ae30b846908da09ac21a8001082e168c3b8876301e24eac2f1873506d20f2c6d18ed709d605744428195013e026473b833f0dae39e49258250856f1174230845b05ce000430b85a3099a41ac21b87710ec60c4c2f187530792521423e841f0cd21bd4a768bdd24b1058630b80b1056e0584273830920f6168c3b193ab0bc62284275816302ba0aa423c80f11e2e2c3c4ca8da30c2214ec5a642a9800213ac3b89231269654e4340866101420aa2184c5a313b6430c0da93cd0c120c22273c161056e02c422e846105ce111483d83138002185c2d185bd0ee2) (ReplayFast.packedGroup 6 0x2dbc61e8b34807b005c04f85e51002185c06880ed022a15048358965032a181c01e853b01b100f64b2819520d6223406885e5100211a4236843505ce390417180d90ec6178c09381b90132090c6548d3b14de346c67890310f96191c0f782230079090e12881a7887a3c4a06cc0d91ada32a46288d5a822b5204092828f06c103b62f28957176e256c5cb8b7d16ba1d4c8e286e7085204e446188c1117623144458855100621bc86490ff0f9a41ccb588ba10b461d8c2f193ab095e03b455884cd16de2804395836b0d5614bc1ce83e117661e3437f867f0fc62512076c5a30bca2edc5ae80a5024a31840ed8b6f140243943098c470a5e2e2c27d83fb2bda2eca068c5e508b611141c9906b1da616c433d40178c2e005c4de9535007d025e78982051159005e00080170c2e027c06885a30ec619b42f193ab02c60574257824320f609a414b819518c206e4789809901da025c29d846908da10d408a82e30db6452c0d393a70a5e130c041828d057a09b420441a7a2960b9c44688010552074c37e8619034d025e83d861716be2e645b88b7f012e120c09c836b17620e741299604852f00042d190e512ca184c28b90bb046a55ba134c39304d2095a121c0010cda1d8c0a9837f2dbe111409281b70e9e3c4c0d8819307aa09ec133824319da09c665381391ab1099e6768bb481a3200430b877101a209c41338389066a0f9c22d846d05ce02dc44689651e26181c6c783cf03a6069e72081f3225a515483040b786ee0f9c1da81a7016d099e83d8267086a095c2d88ed284e309c4219833484e30b8c40086170ee241ec13382570c0e09a4138831d0a5e0d7414b8f131da6390423482a985ce22340e989fb0447088c9fa42a783e61f2a14bd481051f318477c4271a0f609a4138849b1e2508c61188c6884e356cc04985b118c2241c9a189d508d2119c1e980792d3109a622d85b1015d095e4b280b12902095a133cb5f17462e645b881390bd6372c166425788b60e4c42d824f83e2171a068c8010c2e0fbcb5a8445024a22347898257063a14bc068957f088611a4236882105ce39041274257a73214442d0424f83a61e6c111c1f32259074e0238ced14cd068e5f78bf92e762f32058c48912c902be22d8ed280bb10b41bc81a307660acc22e807124ce4f3436092aa802f185c04f80af0b461d8c44993ab0bc612bc0588017089614bc0e9805d087a308c111914a848707cc7ce422393ca230a0e9c0010a5e112c257866d0ec6054c1bf8125109a55fc0db8f1308d20f5413d828f134e13148a588c311165aa431581f31a42074c64340178c2e168c3b185e32756088c00b405d9e2652046308360802f000433685a30ec6178c0b193ab095e1be43b886db2296354446188c11116200c1978c23274e132411a861318c206e491580170afa0c3a00bc001098605743b1805d022a005c7d6828d057a09b434682530e9e3bcc9ea9485082e0da4789843f149e1fdc60d4223800212bc336876302a60dfcb6f8445273204940db874f1e2606c40c983d504f610fc8a588c3118a222c3e696a9182231245de8c31085204e40f992fa83274e64222846907d243849e682710d8219ca058c001015e185c2d187630bc6058c9d584af0cda0e4c058852f01a2064c04bc435012e50bc7694097812e25920c9d14b1186222c4aa88c1100621cc42086db059e0d741118c61037202649f0833f29b60c5413d841704a6064cb548c23172a0dac3fb422392ca520411140d1863a20041f781252afe2234789846908da11041738e4110421ffc40687d1046644b47ce90610f360f9409c8938816300042d187630bc605740b193ab095e19b4068914b1186222c1978219274e130c26482350c2631840dc922b048602c436d805d022a005c7d6828d057a09b4129972f15dd090e5a7872b167108d6363851913561a3210ccc230e562d22068c0010cda0e4c2578153273206dc0d880d11186452a068c7f311160cbc06841b186fe058c3b184c9135626ec1ea8469279903465ad8b3316f65bfc5a440af900202bc1f382e7066a10cc36d837707ce0ed4236845b082e5ad41c481890c2e338446188c110e621bc0688629036214bc0d3888d1e26390421e8c23138e5844b4d951c83630cd4219845b07ce14dc05b8f1281a30cd420b8ce11186222c3f9837707ce0ed4129843308da116c068852f034e259430481b11c3a17d4257832f16662dec86e8c22836333843a988c310820c0c0d88b83218a2e220d3d48101860d7c9f08ffe81a30ddc1f383b5066a10cc236845b07121dc405b888d12ca39043038d8f12aa27d4404879b28aa1f541199060816f030c062802300f201dc10c40af8312069c43486f90c2e1b6c8a588c50f9a02dc0ca80af1aa218a46388cc908525ada057c189034e185c43480b72b6618248a588c110aa200410b831d0a5e02bc66c812718c20b9c0dc8167111a026403f807701da13442fa816105c60d74068419399da2d6a068d14b1186222c4aa836513f502be8a5818910d2069c4608855042e185c05b95b30c1210dc3b880d1015e02c621a8ed2815f14bc3a986f9059e0d74057870f1c3a17d483b83411c5612bc13d8311082e02c2057c52f09aa13e40c9809913aa08d405784171da508d66c493dd06761cb41ee419386ba0d7ca6d811508d2064a068d14b0312)))) (q (q (ReplayFast.packedGroup 6 0x56c4068407fa922077c24786092b66129c03d807f0bea02c42f09243275502c60ef8ce9034502be30b8771292202bca18825704c608043338869086e02c212bc617015e1dc4a4882570402098e3b193aa84af185c057943103be001c333907b04ad080600080a303be098c39d926500fe521a057d49103be1824ad984a700f601fc27893430bea48740578201057b049c92193ab02cd098e00080a3091e52149a580b106c212c49a7948108da34dc5b689e90a423d3c0ff81f31d863de480282ed072a098c15bcd530635028e2ac948108e2116c05142a983be371430b9491052e15640a585e1286252041bd80a308b6117438180f1244e10ac211889d0b922f4214bd5b3269a01fc25341a39ab6346c6788d6d0dce108c92985b6815b005c30b8153099a0004a4881a3051e0654b5a914b1176231486487cd0c524e6420880ad18fa33f409c928327d102b69f481f303b2075c0568bc702722fa20d1c0010c1252440d1828fa6f65b7a13ec42d1261068ea48848f2d6a452c460885503463204687973b1a09068e8a588c50f9a23044378855118621040ca8527273214440d180ad03b60ba42d095d31a4909d69cc8bf884db32843148c92818b50bc06242698c52189453e409f8c36027a027c04f1502186c54142439eba2a3c20e8a8c84472b4c20e8ac084334f344ff40c5a902030c0628559004601dc0b34217973217ac5d141b99a4e18a45c241b1885621fa0d3cba706922d120c9d5110b8a05ea06ad14b118221bc46188730db654446768a0b2c225474023829d0b0203520bdc7552e61057e3b185df095e0cbc06c93a7129503665a4843b184503560be85d0816f0664601409f81aa2ab202ec04f161a187458a404f8c4618a458240178c2e005c099804f00ba2b9c580809f238a230442a90732a6a2c2a04fc00115122c0409991c5118221548398b0b0cda052a02ec04f002e04cc30b805d013e2c0c8a5953511822744586409f8002017402780171b8a04cc04f861715d22c0c545914b1386052c46188c11636001c44588550cea41cc1d08b0d0e3a4ac42f08751163e12bcb98405d8002013c00b861700ba03646e28133089a5724a6683e70ec20f4c13d914b118221546768b0920e62bfa02ec001002e013c30b80d90266185c02e814b2d6a02da02eca8114fe296c8a5404f802e027c02780010c2e01742f2866d031101766e280cf02963b7c090805d2699052e6e2814b0292505403b80230b564cc40718558819f00040998b9716fa4714460885520e603645d0404f8002185c02789bd0bca19b401f404f8002005c30b80d9009e027c00b8dc50266185c3b880cf16fe2e8c5cc8a5b23890456ad081f103da3cf2027c617009e03b6a9a818881cb15e42ae404f8002005c30b804f01b319b44cd404f813e005c6e286170ee2013c067c0cf000215649b680a308b624bc80b906d039a3d7a067c121269a505402ec07700ba3be2027c7531b8a04cc30b803d02424d34a0a860900ee013c2fa84af2296230c45d888b21920cbc8af843700ba4f5c364870f0e16499c10c405d81321532027d6b5009d00f600087531b8a04cc3b88153007a452c45d90c922be10dc02793310e760eac898404f8ea6452c45d90c922be10dc46188410df214a40278b67127e2e0c21183e722620b2c3b08b9e809f230442a90730c4a2e0201ec753029605248a5927700ee00a401185ab1182457c455933110aa10dc10b81610da61b1c19691bc802f000430b8017007a013c33680ce809f000401e80170c2e013c336827c809f000400b803d0c2e027c336805d0db60cd420b845b086602dc0ef85fd2296230c460888b10e621bc02788fb15c22b4c06c91fd161214bc556404f8ea61be492c90c50c4a0394297804f1fe503966118af323fa039201ec0170c2e00f45908ae70ea6471445d90c9019e168c44987631512178c964862b02c6057455a8af508961c3c872893d248a4f5c04c802f132a06e416e964e807b005c30b809f0db600f4565914b04fa168c460886f1186222c3b185e327560454449852f151603b455b968715b5045658f86f721f103b60008153088a5b7c0db81b124fa2c7a06cc7530d4a544467684192c225474505817b053e5c14317403d8c2e027c00b803d137a54d422686db2296230445d886f21924fa406c80ed0a5e3fac0278ac115a60e34556404f8ec214bc312957b07be045421d8aa90a2651e434584c7009e057c24e411580021d843b88acf0276144ca3c913d009d03b65848ac7184618941c68af301cb57d455940d9918221bc461887311161be436d96912a220cbc21a8c010b8a4f7413a403d8c2e027c00b86db007a02dc3b193ab095e03648a588c31176222c864832f27d2410421e8fc081b329dc53c914b071a230c53a888b0a5e0cbc54340b7a29622ec86493e901ca0c6201ec0010c2e027c00b86db02a611141bf93990c0e18240da81b7007a1d8c2f193ab2dbe05740d8874f03260f549e886730d8243b420b846d0ec60dfc1ea827b0ea61be46769259158e2a1c315843f03e6294c579915701ae4914762403d863200042228753229622ec86486290c564b24576915708f655fc3488b0908da2c6435c4017813e185c00b803d00020174336833506ee0f9c0c4845b08da10cc1da80b704a6036412881a71a3630f460340d996fa) (ReplayFast.packedGroup 6 0x10a409c85972b7a16ec1c98195016e123c87d91b322da2cdc5a682f50075064e10e81a11176218c46188731116099c136819305ca2e3405b95bc84db00043af800706f210b4496899f0a06164c0ca84490c0614045c642678db60b945da8b8d04bb1d5420c42198432265c47c86c10a160ee433741a3834223044378855118621cc28e854f255e068c2f2895f12c62e645db8bb51c26099c2cb86db2a22584438a849504630a742f880c88347068c10ec2e5176d068e95781a1118621cc44588c10db608c40d189d908660b941bb8bb517621d5451d41a3843a068a118d5890e1e2ed490884af02f5087617289991699068e1728b3683270b945cc4125843223e4251893c8147068445d90ff10c6230c439888b0c2a14740ef819903261884ab586b50d4e1ab428281a31a7e06c469e80a31916344c66381250692266462040a38ebe0874051844b219d0876000800703be4a741bc842d125a263c4cf89591b8255244cb846108ba024c13e8f2d1b8a2f9c2158fca8347068445d88630332064cab585070a0a1a9c460885505ee165c43788c323de147495781a3043a29bc6c08d3b19524b342dc85bb06da5b641b785f12d89087645d88632ad6141435686a70d6a165c87f88c310e6222c28e821d273206c46538d131845087646287cd118221544618873111647bc28e8511043a06c4653827125ce4b440ed848f07c635f210ec1b11809068e00092af034222ec4318199032655ac35a88c10b2e077c87f8615000e068c6c092cd06d25ad40de8cf10ec6108c32f90cb18d610dc38781d99bf253349ea92108347000400392af034222ec4318199032655ac28286ad0d4e1ad40ef88c310e6222c30a851d2d6a06f40d1842b03b21c3c8dc921101ba13144d481b11846432c21b87631bf24f54a6641d990c60664ab585050d5a1a9c0ef81b10462097461141b1aa2205ecb08871501fe4f920d1c0010c2a077c0de81990342230c44581a30e1e484425781b113b24dac34b8e02836305ec60241a38332068445d90ff034627642198697066a37144979016834706c45eb92df178101c6000842d06f245f4038926f2b2e09f42308d171de50686975914b0eea4a6c6038e7313b232a20c9c51d143e288c6ad86db2296230c460887310de188469292af1ab21bdca888ced2a3a584438a84e302fa0a7c064416194a22934b5a8ce50846197c165876318be58e422596ce824b4e645f340a39882197c6634015802e062430a80a3002a04945d48b9124ea2e6a092c125029b18a46af41258db61be48a58d512e9218a445d88c519aa4e64b5a90c90f9a1d4c136821d22be03b609c81f303fe075a00ac6230ea603b430f97490c36452c46188c1117647bc445887310de218c864915f086e1d9c4a885970ea617c400a956b033e2d9c1bf8124802b21bc49f86db0ea61ac42828507114a0da40928b67084647f41b9837116860054aa6882b173e12dc0bd412580022e0c284927b165a26645a1929d0d222d5c37682391739028e0c480a31a9e358493a8d788147028c091cba3173249d45db40a38146066436d914b118222ec42a886f10c618746a385972ad61ad409185b9026604e464c87670e465ad419a8cdd082e1df2091d14b1176218c0cc861d1a8e55ac3568a39147a188446188730db614742f985f102461d546b591530e2a03fcabe834f06a6315cb458bf8824706648a588bb10c618746a385f12ad6141c28286b10b2e28e451e83470c4223143e688c310e647bc460851d114a048c0de8cdd084609741b9837103e61e1c80881d910920682091c12318ae266413a412380021424348929d0dda15d411c8d6681db186c5d0403d83322d7a00bc0170c2e52441318017007a185c07681252922123c06887751186230445d88411116215486481230326053465e85b702c1064e3a985132bea15ac37a870b0f06064c2db8ad308762ab20c9cb0115f2064c57f41239176432446188410ea60a3c0d1812304d210f4540428f8a2615ac37a870f20821e0a0d1c1f50f0632f43ad8160829b2b7c580852715d50496a48812504c62c32092cb0315d2123c09240ed8002005ca488617051e185c4de8017007a03b41f794910c2e123c06881530c121dd446188bb10824324128814d04d20586570852715d905363a9856b0e1e455c964831881db000400b94910c2e00f42478b0315d204941478b0c81a31b6c3738ae6819f2c4c30d8b0a80ff2a1c3118b1080f301740278a8a807b185c07680172922185c1318079002e524430b807f091e053401e80cf11862304420885501a215b40b094810c0e56c44b240d181a21894674852716ed033e8a591c516f900f614b803d019d0586a488513266256ccb3f85f4829b2dfc5cc8ba3024b05348e240798c2e26f403c40d1970216dc5c140798c2e005ca48825700fe123c0d1815327325ad409284450c120804068877902c215b42fa856b00f601e403b81051c3a453c25382bd08d200b45d241a3ad6a068a12bc001051d08062f28bbe83472dfc5d18b9916be1b9c26040d1972e2d745d08bdd09810316013802d0a2e22aa058c2050e5102be15c8a2c815b35e4051c61d1ad901fe00b80ad0552185ca4880af00fe098c05194310ee2077c0589481018a0d84a8381a30cce0342058c48f12ca02c4ad893308347000422d94852252)) (q (ReplayFast.packedGroup 6 0x49a49d384cb1a32169c4c042f5834a0dac20e8777008222ec35a92bc85e31bf42bf42ef871e2302175c6dd0dd62a7a174c19918b1001631b8004818b56cc06241b98a5606e2058c0b114590b9e083921c80030004b2a42e1800248a216ec0012099028600080a085a30004a434129800204a2166c0010cd50b2e00089b2857b0004a5142b980021fd2154c00105f10a9e00086a0852f00044a7428f800219b2145c00105f509de00089f084eb000438e42718002125a133c00129c108c6000936a843b0004aef4219800224b20ecc0010ac106c6000946c835f00049ab41ab80024f520d3c00126d90686000937082bf00041ed409f800222fa04bc001227901c6000911e80bb000436a404f80021d2a00bc6db2e41001600b800500ba185458a804f15aa2c4c3a9914b117643248af843d08762a0c55780a32b122912027c615162a2c4c3a9914b1186230445d87f310aa21bc864915f086e013c0389589055a2912038cafb22ae5ad49cc82ad15862a64582842720e655ec1ca82f0809f2c5452f804f255a2c441bf8763032501760388005002e185404b805d013e028c2cb86231512235c53c875314be1b6c8a592ad1186230403f88730c965a3400e409f8c36033c3a98ad32296188c45d8a81148a027c86496a680bb025c02e815f15162304226886f0342232c586415fa2962c8204bcb030c362be4580914b117643249f48623086e068453f4071800a005c30a8071012e057c0d382ad1512297c8a592ad11822a1c3b1837f088a21bc0c941a78c36033c540914b11862914439958922ae4e644cc8a9682bf01c4545815f055a2c320afd2751641025e311805d8b2e1474486891116421b6c8a588c31182222c439885510de188457b805d255a2c7c24a86f72c0e5444b0882310e2901c6581861b15f2188c1568a7e80772a848718aca803b21bc36d86f72c2233b4a88951d053a011c2f882670e2900560b1855e800b00ec00a80170c2a025c002801d00e2057c0d18ba916d2250c4a38b850ea64fa436d86f92296108c39582cb086e230c4608b45174e21cc43786992a6e55342648a0882bf08740d588c317522e1444588730ea61b6c20c9399024b069c4cc8b2e803b005c30a8005003a01c6466878f043a076200ec015000a005c30a803b012e00740d1815f1751007600a8017255e1854002803b012e0874138812511862d145d48ba710e60df436d90f0800b005c30a80150076025c00e80710362001430f81a31715001628e81a32296230443788c310e6222c30f8b631702108c0cf84010ea64fa440b8005167e10dc5a983772a9a2e22038c1ab00e223343c7914b035d01c603881af8c3e2e2a0d5c5e50892463c003842d0a0644d493781ab060206bc10c40718db6187c37c914b118623049f4887310de10dc03882d92a6e1d8c1bf8193171101c659f939913322ca200ec017002a00ec04b8071003a06c6466878f22961de4975842320d627344ec8bd4803b1d4c0af81a3255e2dbc5cb8bb30e561d8c40b918116962d7421b870f23725334b67921101ae057414584bf0039057e957875322be10dc0af870f2372484406b80dd098a12fc3b18fad13aa05041ea815d0516390a0afc75322be153c0d1815e800b1be436d951119da0cbc35281b12c22547414e84dd0e2a0014133c0ff1405057e8a588c110de230c445843701b21d8c0af8749032501c600b80150076025c30a827104ce23343c7929b024a1de4215914b16ba01c459a412588920492138c0010ee6005c2848015255e153c30a803b012e1474ac4929d05b2111c38791b90d224dacab2921101ba1b5c376853d040213143ba874f168e1a5c2968277005e230c37c880122a60e1c445887306963814916841527aa255438a8469282a1c04847957c84cf4abc3a98a1b0f0610dc0928267172e2d2c5d985970c965ad49cc8b5d168e080459a813925361bb437482c11186231492a86b70f9a123c300826d99a25982133c783086e0494957914b11862304439886f0ec60dfc9cc8193166626645a441258bca10b48c7926f1b82103c09240a3889a068204bc03b002a005c30a86230c56025c0ec88bb2192028c6998cbf0ea610f48af40a380021d8c30a81df037a4abc3a982670896028c8dc8df902b24db49b5843508e1099e9648a1b130e307a04bc03b002e185400a86230c56077c10e88c1117621bc86480971a661d4c8af92c9086e30ec3b1837f0692064c69840978002005c30a80150076188c10e88bb21922304437877303be4abc2848267253a0b64223870f23721a4429895652422037437684c5005e1d3c34b8387082a4f54a0a809684cf1d4c9648a1b18ba316c3c1951d19da10dc1ef827b0ec647c210ed14b24e64a6c9758d71193e10c45fe41d9a4e64bac3bc8417084644045e98c3e83431fec8c64161a3621aa43578d50814700041bb80070ec61c3c22581d88077005c00a86150342230c46088bb10e621bc87f803b1a9e35e40518d3502c22eac0d1c2e50bc905866a781df02c2328421481390ec6068c6728e23054e4a320d1c1df27320dfc2228bff032635dc1a4899918bd064eb658cec82c31bec0b040a38db62944526851d0a9e4abc6bb86f72a2233b4b0887150be608c201dc017034222ec43188c110aa230c3f980150c2a028c0d181930bca2d7c5cc8bb7171a) (q (ReplayFast.packedGroup 6 0x31c25780e488ff17a4a88447b960611ec2f48839160111f63a9928088f717a43208b0108f61b6c37c84370ea61d8c1568165231a53345688195157e10ec09b94c500ea1acc46188c108725a34445886f15fe164c87c447b8ea60a2421f843d00ea2b44abf8405882e0f6e9d48ce087b3132c1ed42fb8d921b04083809e85130f64460886f05122a044658a7e85132a2c54483d9117643249f48437080a2a1c37c82fb14e61ba446188730512119e1d7807485132a2417d8a7305120f62202ca8b15120f6445d90c9118221bc461888b0eb2460421b817b0ece12bc2f485c515021d8c897819285f72a2417d807507b222ec8648a8b080a4604b458a86880b0f64461887315161be417d8075059e1b6c21b9537150e0d74445889b04f612d41a0870f14f90bee9cc8a7907b222ec87f90c911862a2c42e843b14ee2a2436d82fb2cea1c8c3ad8405150218041478a8287631a64aa684c70761117631b863b0c660cea221ca0702790f663bc844314ee107421383d914f1110e221950714e61084b5a8a78888749cc54243d9a73229ca00fc01f07b10ebe00f83ae847b007c11e4439803e26ba1adc01f06b50cee00f833a85ff007c17f40c5803e0312187c01f061d001600f800482a7007c0a94431803e15ba20fc01f1305106600f8fac8817007c53142cb803e0b2a204c01f23c5100600f880487f7007c40c43ed803e13ca1f4c01f11cd0e9e00f83a684ef007c13b43e3803e27b21eec01f0a05063600f818c8777007c4ee43b1803e27521a9c01f11dd0c7e00f89c88103007c0404247803e163a10ec01f134d070600f88bc822b007c4d240bf803e431a041c01f132d01b600f899480d7007c4c24069803e25fa033c01f0a1d00be00f802e80a3007c041404d8db61dd4460886f118621cc445864b0dee33b4a8887552c22547402583b10e2a05f427d94b90d6e1f8c18f824704fd012e37b973127461c52010ca3b1131007e0258051003e15b401080bf07ba01a4033806b00da06244a089350c4a2582010c051009a178405f8021022a24d400f8051009618cc2a94115803e40a2010c1a307b9007e010801f017e019c028804b00da087408a891f0eda0704881952d0b21087601080bf00d201ac033806d12c2252430d83e31281045601080bf022a0f742bb83bb122e01a4035806700da258439593991251070605f806900d6019c036802112c2007c028804b0eda440c3c04115817e2574010c01f0c8616b200fc11507ba019c010801f00da087422481c1007e0d4ca9685a30c621fc42c8421d8042045400f896e822b190c629845b07ba11c47b98539284902fe02883e914c2012ca78804d017e178408a8a37147e188c5148a31043a28bc4c9843f0f91045602883e9205202fc02681150c72400485e85cf2005045605f80510096013408a8ff10b8a17240f88f3a87d3014402680bf0bc2077c1f440bf817e01b403483ed2a5a17ea1f6c1df0042007c025804d037619042ac40bf8c8201a4010814507ba007c026804b00ce02fc3198ecc87d31e045098627147d0f960f68f5487c718f41a943dd87ba236c48986230c5218ac481890111ee0d4c814863121d10f76226823b0b590f6e96a917f055e1d7c385961725ee006c2d385f9090d0bde96a917f055e0d4c0ae8a6305ed0f6600389a9009d09e613c88891132037c1ec9611057e35ea1ecc64b0dee09e44438889111e226427d89be879f10cc9519287244e0fb486b43bb88560bc21dcc8b7009d0ede292847e876b07fc0fc8ff887630a9438b43138ab2371418943afaa6e0a5434c870d236e0b6c26489e113aa058c97143ab8dce13fa1d1c4e30cc50e8652f839da8ca2c543108af687270ea49e843878b9205521bec16d26410dee2f28074852313ac254868905210c461888ef31e1638aa1bcc3c705150dce27a8a6486e34534b42436fa69200b4a7c436d857625d211ec23f047a020a121c57d04850d9626d852524c20e8a1adc00713820d1a1a9c04d240d0d1e21690ec86871bdc716433d9a1e0cf4570433f8ea6243c9f4433d867e32bc19e842b27322f6a19ecd0d0ea60cfc657833d16ee33f48a5966d118a07fc0f987cd03ae5ad409c8c7c867f0cf45bb8d0d0db61be46a8433d83122b8219dc0050c890a4e21c843f15b502f605e83351b8a0cba03ac07514ea0a4c5568629156d0a4e55b807514ea0a4c3118aae852701d453a9157154a168ca968aa70dce0a3c551836b083a2adc820924b0c5606549988aa880eb0cec5568075155e0a4c55995350bd2544455a407586762ab4552807506d60b94551429386762ab4471823b02ca11348a482210a8613244e7829310090cee55b833b0c4a2aa219dc61b155e08ec2de833b154e44e42c28615248e1914a4d813c867721b45554075956e08ec552816505ca11345558aa30442165c20e81950ea6219cab580752bc10cbe1f389f68647285c12589f686030c040568bb686070c0c314862b17c10c6637d886a862b1d4c3ab8b0c86270c4c78f81fd1ef10c4e0f881e71e3902de7118adb016e33920a6d3d70ada1c2cba040ad829a02b2180c14d06022e82187c63300090c26b60874c860318a430d8ba8829b188c0a640db875e036a0dcc34703720d1c295861b0c462e0a17fc981287200ba17dc43b2a261c7c8af42f983261d2487c42f78e16) (ReplayFast.packedGroup 6 0x2314020848f10aa1f3427d85b903b6075c03885e9014a08a40028e3484631404118403b8dc2074c163825b2366065438c8be72b7a1e4c462803a846346ccabf8195082e010201dd2410075074e3878773007a08c4163825b061e1b8c4a881d30e320134602430f8e32301a163c2c716be179456542c7858e32a44da89b9007a188430e8c8b19321c3c957804d194d0b1e1758c791952305461082c685ef140418c42eb84b60bac18785e5033e2d7c1b5841b05ee22ec8a0430f85d60fbc01e864915962c8454586d91ffa1ddc46191ef076e2a8437891790cb6094c247823b079e01d46b98af7061e46b21e7c23b007a1bc41f78ffd15960dac12d85fd089e3ee457b8a05032a115c52243b78db21ddc46191ef25a10bae12d82eb076e2b2c55086e505e90ede17595b507de17f40ef81bd034a10d422e902c85d7096c1758acb16421b6417a42eb84b60bac65486e105e90bae12d83ef20f60baa17bc86321fe578406a42eb8db2069417a87770c42010492488c31176322c35a8c15111643fcb0c870f258e0b3c1ae843706821c8c13d82952436329a12dc2f719a63244370865904b600f42fe82eb03be0694b438c4d037a1884692823106f711746ff42f799224e6438c8bee85d70bac5cc42d38b2e4b9a06ac5972c7500f601e80d505a61c645ef42d381aa0bdc36c803d15d217945bf8d050bfa0b4c17a8cb885a70b4c5748d050272185c214842f0f3e3f1a06ac2f7138603521a3c27f0fd61eca06ac2f7007a2c0c2f28b991606066411385930b3a18846a38d250036356450f80d485ef356c9938d1a807b3204648910710f2218cac98acb0bca00f2175c5e5160509de5a083491729096626f83b6848b066403a40dd81ba0bfa112c25119c5087610e8075007e2cec60e8629184d08766128c270df2087459d8623183e54b42d18c17238a230c460888b10de18ac3b18c1921f2295210ec2e506f5086e0db821c835f081c7474141835e241a072c76305b903466828141185603441f3844b01ca2dd41728cfd04363d343128dc519e60cd4236967a843703440a08c2b01ca2dd41728cfd08961d4c68182951a021894679870f089e2f6436f8278835b0f9cb6783d30ec6551a072cd03028230ac068929d195a10f49f488cf10de112c1bb87530df21b6c12c81c72a9a2f6420b83cf121e33fa068c753028230ac68186f901a22dd456f80e5195a111c16c90ed0692105c6808623218a3384035833d180209920a0c141195a0b2421d8d030df21b6c0d68fd282835ad4681821b044a32b437c875302810896681939917b21b7c1a687531f45086e21f80d116e906b62118ade82832b7c072cc7b06d6106c2f293f716e903462f28ade80d7353c0358ccb01ca0342035cafb2d6a353c2f28b9100d6311421f8707191a11f40a0406b9a9e2bec0358853172101ae6a682d903be0d246a587590dfe4e645f586e9068e32348d9952b15f61ea446188c10c565d24445887310de347c3b1870f009601ac87c4141a7322faa074c42d088a0d6c1f383352a8e4f3a072cd4d0df21b6c074823b01c903a66a68753089605043b385e9000a112c6a681410ea61b6c37c83ef01d2352cb458761052a2facb678c6f2446230c439963282831b6c45a88af10e61e3c3f794c519c20d2c6468417208503a63a986db0df21da43b383df2c66192c44c8897112a22243c790c92c0e33849f4827b087a0fc42cf83d3172205946a040e59722354457d40d1988a10ec8fd8d4d17d61b6c9f4838d11a232348f789272a0e094c32e8d48818f132c1ec82f70bc101b623d85e900da2c8406386db2a5a544458f83d901a1031e03685e916422ba436d91c52a22230c58f887307b2578c57b406d80da031c22982892a5a17a4072863321d1039607288af0f1e47143158adc81cb1d4c3b340c7818e01b458980e5055a0e82072c5e907b2544458840c780da188c156828880db11ec06383d901ca07d4036968b00ea17a43a980e9035a08ec226918d02ca150c0ca852302820f7c440876b087622bc4328ad4835b0a24820862310722c4a074c0e50ea601b4063968b00ea16f40748289259223343c791c52296583a074c23b089a46340b291490a8606b426480e90801039603680c72d1601d41ec847b15b62c8416486db01a20a3c56586a32a4604dc10d828881a32bdc58a8775074222ec11d844d048a4632036c0c707b211ec2fc85f701a2039456d8b2115ee2ba455084210db601b4a968075162a14043ca80410742086e21b819504764632072c5f70bf2031c036807501ca2b648fd8a9e81cb031c1ec80d1043617dc2fc806d00ea1b6c0728243051e0b941d040e5a3fa187c0728acc80db01b434c844b13964d9c2e984c90e6a1d0c16d827684372a4c56e8acf23f654b403a84390741034606383d905d6471446188bb10e643240688af515ee2a4c56786f927d247ec21b846681a34714461887305d60344af18b2081a30bac2f48753275d031e2f480c7163a2b643aa821b01a24eba10dcb212a5a2c4c30f862315ea0a24ac482e500ea290c56440c78bd2031ca888c2281cb54b456a40c78db611fc58f80c71622187c3ba807f15e622ec172818d21fe2b1c42e8074818f2c7c37c87530db654b41478ae5158e471420e838d0bce230c0e380750512211421b821b04760594112914915e6))))) (q (q (q (ReplayFast.packedGroup 6 0x193c32580611c62011c14187e300b2383404a811b1b5603bc3c684d70bf5046e04a80591c1a193c32580611c620a0c3f187d10fca011c02b8dc3006a1934a3f8df30386046c3c380891b1605ac0ef822e82d7360c0d340958c9e192c0308e3105061fb44158d830c9a16f43b1816302ca17542ec82dd1cb252ec25e8e5b0a9e156c6d59337241e0b9c9e5861307410166327864b00c238c414187ed1056193402c85bd0bb23964a5d863f1cb50166327864b00c238c414187e5008e015c6e180351b0619340c08df3023601643c34061812a01847064095879a394c02b83c31efa392c6e18185012a05d40b98e5703e608ac3ea880d063605ac7134173830a02541e68e531cc205cc0bbd4971ccd05d607e80fb1cb638f415583ec82e7015c6e1803500aa176472c81f3009213648d580fd0c62396a04ac05707863df41e683cb1b8617940e181cf1be639846c5812728ce318404985450baa10349e69533012a00bc369853f091905aeb8f8e6682af360c14f82a31c62399c71383cb07a20ee2030c6351cc1017e14e8e3d07d2399a02bc05f00ae392c6c1829f00c1017e41f8d830c9e192c02f87e30506018671883d10515017e02b83891c96015483740579b060de202ac64f0c96017c02a8e0d02e605e40b68dc31c96376c1e1883f1c624cf402b4059811602246d581b11b15015e327864900ad015602f864f0c96192402a8e5f02ee05c40be8dc31bb6392c1e18e3105061f94007883f00af0e241d4817480ab015c02a805f1b06193c326864b00c2376c0b5816f1b86392c02c81571c620a0c3f2800f041237cc08e8787011602246d581a71b15082632786492e6a21dc104415780c2376c0b78e4b02d6370c6c1815680b301846ed816f1c9605ac6e18d8300b205a67188157878a0a2a02cc1df02de392c02b805500be05a4327864d0c96192414187e50fce1fac00787ab0f8a01646d58103041637cc08e878702ae021404485cf1b163964a4989f305c60acc7de8e2680b3003c0b78e4b02d6370c02f864f0c92016404580871be6362cb9a911104130e240bac2611c4d01660ef805900ae0154327864d28e61e1c729811d041a37ca030c05900be193c325806103be0824108820f1be6394c6d5808b02ea38c414187af28e505d66c183c307a2392c0ba828b1b85018602b805500be193c326864b050236ac0308117024e047c6f98dc3011605d43c38e4b0fca0f0c1418e3080c3018402f81691b06193c326864b2766151489985bd0baa396416e84bb10761fac141836c8503018402f81691b061934325810305024ecc2a291330b7a175472c82dd097620ec3f5839b06db38c41e18e4b107e05d46e1428180c2017c0b4864f0c9a192c015802302c633bc08f80e3063a370c2a781751c960f0c1e38e3105021fb441584b91cb213a41b689788737193c325828286b33dc41018f2886a33fe41018f66869f0d3c0f681f11d7a069c79c434f9fde3b7410181a71ea90b8639e839f05c107e61a781fd03f23ce21a7cf4704063f82074d29d085a11140748b31066a27d40d643198c560a24187c06d2a6909a6135826884df18ac3138b0c84d71b7413591c484d32bdc3a982690dba0c3c56797211132225c437878f0ed2531486683df157a105c2108a1706ee28ec549826f15e10c3e57b875327322a4c222837f04d25ad48e28abd141623042138af310de0bc4aa6807484d315e457b85790aee09a4576830f00da0cec11d828f07410c3e8e2857904d22bb455e806d0ea61be42bb86dd1186230445d887310de43249f48437067608ec14485e725922b3c03a837f0ec60ebc0c98af284d31d6c2bb86dd04d208ec19d85e9275d0bae15689b114890b1e37b938a84b7008458642238b5600ba010c021161501e616d83b08043008403c807515a61b6c11191fc80f31be43a9807915a6096c56082c70bce0a22163c07904b608ec5608ad30ea61be411194c51d4223042bb826d90de496c19d425b80f2008656987530df2008454b86db0082108414487770476230c460887310de02de22e963280f301e49cc8a9680f34a7456084470ea61be421390e311862304445886f1c5a3a843b38769069615dc2f483df067646cc1ac81811612597c1e94071948a562403c4021862a10cc1bb9507160e1b6401086db07121be447d88ff062a249c00b871704a603fc764937f09c61162020c43d003100f631c800480770b1c12d8597007a00ec5908d3b0dc2490421492550bca2304462848f176e21543e681990c4216e40eb8d3f0bd208a4002813c807717f412d803b058e0bac2cb803d0a3a1b6405b89d313ae309c56d80711baa1bf409c8499008238b47508faf0a020d441a795b6816f00f412d82c7007602da0e9c45d1f8d02de05b871902cf4e645e040b78dfa165c36c8c2124e6454cb978d37118623041a58351069e094c8f7887310aa200c43782390e2a125405b94b5101e059c20b8429221642020b3c72302ce16d43b2839a82cf3ebc18d876e816f4e644be40978a5e1d848328fe523320e64ae888c9012e059a01dc2c705d6096c2cb803d007633c436c80b703a61bc456d8dd50272490492a8041118a123c28087cd198e08c62c2826c83a71c645eb40b78bfa01c656d85e5016d00ee163825b007a074c370803b2c1a165c1188af70272490421492551182) (ReplayFast.packedGroup 6 0x3cc01c8e570026376c02280550c9e19343c380570f7e153c2aa81511cb216f492640578c9e193406640538bd20012028c5e90452015a01cc64d0c9200e40238e5f09c2014424f8dc30a3a39840298e5b0a4a362c784800480a7011c027c03d1cc1012672580491c4d011e3198e60807300e426f8e5b09c2397c3188e608073011c70688290f7a20c43f088330072004c6ed805f00a603ac027806080a701bc6e180391066016c72f80131bb6011402a8d8300ca014c71e82a5053a05a472540538026376c0228055106600e4032829900b6397c0378dc3031620a441a83ed1cb6014c6d5810513e60162030c37d1be5014e02d8e5f00de370c0c580471c1a20b43d28829106a00e40308e5900a6042c6c584ad289637ca030c64d0c960182037c0391066011c706805f10521ef4009943b1bb501862aa84b880bf004c6ed804500aa07840f481eb1be636ac7298d8d1c7a03ec03282a5053a392c1df8e3080b7011c2f48057800a3982027c64f0c92016c07d80f51c7a362ca6388b105c6097c713404790621fac01c8057008e017c72f85b51b86061c9a6804f1be5017e41887eb00ae20b43d28833105200e40098ddb008a0154327864d0c7e396c03080eb021e040c08480651c7a36ac6c5805f054a0a84a3480871c62392c71382e30f0a0e4c08c8dc280c318fc72d818f10621fac02b8829106a00e40098ddb00a601669aa8e5880a720cc41880131bb6011402a864b09d227cc14c806501fe38f472282b11c62014c71340578c96138426f84d91cbe396c7338e59031e04441b9851f1c623f24713404790661eec40e8849105220d401c80131bb60114327864d0c96011c6e18119224a04fc3c28389010a179402b8df300b2362c04380a9014e36ac8a1854f0972396438d85831cb5016602388330f76004c6ed8dc3224a193401c8829008a193c08c8785027e0e242f2881d10be015c6f994950a3a360c15e8dab0c9a192402c8e5f0c7e396c079880a80b3004c6ed8055293d015e6e180131b0606540e4808b1b163a046d5404790521ef401c80131bb6011402a8d830c9e19349b1811702421e140238df2809f20a43de80131bb6011402a8d830c9e193408e8785008f022c0448dab1b16069c0ef814e806f18ec730401380aa004c718804f03060f0472980371cae01646e1804705320a747338e3d017e043c082810b1c1a36ac6c581cf03de0c9c065404780b2370c01a80371cae013c0c180131c62011c02b8e5f00aa193c326864b05061fb43f187eb10560184159807b1c7a01bc72d84e30cc61e646c580eb01fa03cc2728e0d1b56396410793370a9e12e2037c4ed022601ba03dc04f00c20acc327864b002638c414187e30fa201646e18035006e395c1e08e53008e015c72f80552972396c27689ad00de383408681071b1636ac0f78bf280c3193c32580131c620a0c3f2800f006e395c027818300ae397c3248e271f7a0b8c03084e31cb6399c08a82bb1c7a03041768d8a80c3193c32580131c620a0c02780590fd6370c01a80371cae060c02380550f3203ac2048e6680b3013c0098e310c9e192c324811f107e4d741c48e2705364cfa01bc0371b8a370a01bc0571cbe138402783c11ca6060c0098e3100aa193c326864b0b6a00dc418882910661fac41a87bb05060a1c14e831d064e399c71e8dab161e041427590b71cb237cc25c93450a9e507c6c5404f802638c402b8e5f0c9e192c725829f05061f9440e8dc51b86013c72b805189c200da027ce4b002638c414f864f0c960a0c3f28e671b8a370c7be800f00920dbc71340498c9e19241ca82608027004c73340378c9a19242da84a080270f0c72583d10796360c3278649002602e41e883cb1b061ccc02c807b009e38f400982af0786392c02b8e5f00aa012426e80611cb603fc0288e57090a4d2450b8e27107e00dc6e183952d35018627a89ad1c1a03ec0288e572b6214cc7304059809e38f400982af0786392c02b8e5f00aa193432585bd0bb6396402484dd097620ec41a8811222e0e2441f8dc3006a2854a5c8e0d1cb613d44d6404f80c2058c0b2815d022a396c02785db0b4a396402c80f301f236ac0488d8a809f018400983c31c960f441e58d830c9e19240728095009d018600983c31c960f441e58d830c9e192403080b9809e0b7404ac8b7107e389c6e18395056e0982030c3d10796360c399812b00c2016403dce5909d6234a030c3d11b06018472d80fd01e638346d5820f0251018607582af09ea26b41b98e0d02b603d40778d8b1b560cc4a19405980ae397c26e804900260f0c72580551b06193c32480511cae0b3450b8e27107e00dc6e18797072a393a028c0571cbe137402480550c9a192c324803900ca20ac41984bb0bd61282009c2af0786392c1e883cd0796360c02d815705460a94399812b1c4e38f412582cd0666395c00980b900b239644548f7504e605fc332811500a201ec1b384ab065610c415c805d074e146a009c12b0e66015c72f80551b0619340d5815d1cb2045472d80130b6a39846e19363000901661548353091501463268649022a2c3c0288e5b1b56042c2aa8d8b0a4a209202bc18500ae016471883c31c96055c2ea817680b3015c6c1829f053601647258e271cce1d8c2ea83bd09ee0a9a02cc29f1c960644733405780ae370c01a818500aa)) (q (ReplayFast.packedGroup 6 0x2af2037cabd0c4a2b2a034c4370eb61b6c30d8ac30c520a244d88ab9087601d41cc870f04f22b1a033ca0d0c1500368488fc7213e003481640658a224202031c4651de101864b980a080bf1cd4170405d80d2086a02dc6d105f5016610a9218807b18c401e405790a208e202ac05116be292c63c405180a2293c21d8b3880a310f421f821c809f0d441ac81d51d2e080c75e4047876a409c1028fde808b08141038f36806f1be4370875324e634dcb979153275e230c46084e1054221cc43780170ed203fc1c88a02806729b414440258ea610ec63696748023000c6ff8011145636cc0088e1f03c61dc436886c50ee6116c2368e6f068a391c1928b3b033e2d12008c7731b661b44362846308ee11bc7378e47068a39940fd832507e62cea001c0330006069c0088025006e11a46f24037800600cc0d39463004a10cc237883f1f3500ce0019463004a10cc2f240258022000ca31803304523e7c0d380250bc900ce00180331bfe405411d81a68067000ca31801125fa00cc01b85e505ca00fa01bc1a70e6e39bc6f38e65299a07dc53640338022000c01981a71cca072c6e28dd08067518c2f2820f004b30fc1f3908a8023000c2268a1c800700dc0089015008e000c2f28ee7074a40940bc83ad20360a8c76880f50712077c88740118476000e0018463006e011c0018011030e009401181ad028d009601b80252046011c0018011203e40d46e28fe3053a3b4407b9685008a40ec9b18dc51fc600cc0b78475204900ce08b802b1bfe00cc27184db207e40f481c8685051501162a7863f0ac6016481e4033808a28643e18205029d009623b80028023040c0c38dc5002211ac22f833101c20094011832f028d004676887db1b8a3f8c0818187204603dc321903b207e299484d84eb206e40e42e583650a9e0dc2001c037008e37147f18ed1202a3b9c02a8389075a0e9480d9025009e000c02884b305da004481a8339227e40ec15180f502da01140198dff28aa138c81e80570515014619890d28007013c01b80471dce01541d29025075a406c1518389202a37fc6e28fe31da2014481d8003207a0a2c02b9023020a0aac19887612891015e15180f502da011401982ed28aa004426d9035207240fc19c85d7052101460278037008e3b9c02a83a5204a0eb480d82a31b8a041c001903d0316014481f404f806e011c7738055074a40941d6901b07123b4480a8dff1b8a3f8c0b68045203e016c81e828b009e015c81d85631eca40e42e781552a421f1202bc05d09b6137c81c90370bae015a02ec2a301ea00cca2a404f84823f8c151901501ea05b4022863d2076013c26d84df207240dc2eb924c80b73f8c80f82a31da2405407a816d008a00cc001805d2076041c89f831d128a1f8c3c684d70be2038c89f8027013a026c02d405d84820a8c271804f868e23d418e90d32045000e768901501ea3f8c0b680450066153c00190390ac640ec7b2804f070d016e0228dff016a40e4a5784cf0b7a0c14340879d00ba138429a903680b3000c81c4055808e05240238117006e3b4480a80f51b8a015497f804680ab3d947f1901502da40f42e487c101a500de01b805510b1015e0c5949a80ab00dc02381030426112c8a680e080930ba4b8e8ce2806f011c6e2803708de079402a811d0092209c0b8846920be015c4b48ee50f7a1f44119846d20650126024803708de011c234905f00b2012401b846f008e365402a896708da40cc2598b6b05161cb414b818b023a079482f8969037e1f141c487fd0bca051c02d831d066e0d5c171880680b7008c983938880af00dc2368049006e11bc0238d9500aa011482f816f023a07944b487c30f7e476402c8089038a1ef41d1881300b6015c01984b32066517405d851d07f241f202dc107075a237c9e8903305c60bf418694450166076483c851d11a9016615182a500ae237c259404f89c61f0c3de91a9074603f47724037808e3b9c6e294170712013c024803706620c8a027c4751dcd01260278475008e0164027805b07a500de43a80370091016e10781ac806f00dc0e68f7f2149013e02380591dce0e9482f83ad00ae0a8c1c48dc503ca013c02a4059808e0164773883f08d20f4a02cd417008d015e82381c51dd1015675f81c51fe901260248ebe80a313dc532404f823a05bca294049839a3fea023c54b008e11bc1ba8f41039a3aca023cf871da207541ba846f0a9500e614f82410722023443e40379d7e3bd47688f11037e3bf201acb5302722e02009c0672c5d003e023804f0072395c6c1864b00a2397c277800f006a0bcc6e1818b05161d7c2fd400f9cb600dc70680fd00a2397c01c8e570026376c02a864d00ae362c02c805b1b8604640e7822d0fa21f4c41a87bd001e3444a078e590b7a012202dc05f00b501660098ddb006e07b4706405780b600e472b8057020233ac730404989024934a48854f0a3a47ac0318e6726920644024405780b600dc7068e5b0026376c6d581e900be370c08c8057010e362c7308e5b0072395c0098ddb0a7e524472c85cf00b1017e028944b1cbd016e01b8e0d1cb6004c6ed8df3023a078402d8dab0116015a02dcdf300be02140448d8b020200e402d8e5680bf00dc70680131bb6078408e80450c9e19343c387bf06f9016ea4c8e6080b31934325808e80a3014401b8e0c80af) (q (ReplayFast.packedGroup 6 0x189c14440e595b2037c134803f159e0a24a96862115a9037e1448adb01ca096c06f8adb15b21d4ca96806f01064104b3640e580f62b6a025c7550095020e0398069082e020c134803f08422a4461f950704a65cbc57140838db601cc034841701ca1084041825b0eea230c46091ef10aa21bc0948a9501a230fca8382532e322bf2094c41706ee0472041c0e50db601cc0348775117643240418b03023f0024b7380d700e9020e039806906ee039436d877511764324461887323de230403980830036002408f890d0039020e20b807310aa01a42c987410e7657fc00e827104a6047c38584cb0652020c8bc812914d604aea838b1a82531be43a98783087a1454144411f80122c7a072c6db00e62b3456891c51186230443980e4823b41cc4fc957a81cb2b6c3a986f910de23c447693af22a65c84947876880e701cc20e8c231baa0394566826915a24714460886f1196031c01040e58712090c20e8073184637540728acf00c31c2c37892af04b6186c56a82cb0c2a0182072c41d1baa006600c952d0c3e2b52039c11d083a1b6c3258389048637543e4807307be0e2c56880e52cb2410401080f782ca01b40504073a47603dc190834b00ea0b3c039411d886e1f246ea40e58896090c1ae82cf00d2107409d86db0c96105c22e807307be0e2c23c96590476008414480e501bf188c56a4073a476547413d88b50682222c439870f04ba2b3a01cc88b10e6581cb08827b069601ca00cc62504b500261f787530db6006401c80092cda47f421e80750512047457980df0e1e063411b835f04b6186c588840b27ad047630f862516220c3c010400987de105c20e800900d2541c1bb8a3b162d00e636d83ef0032230446794c50eee4fa4b738069082e002421b843d00ea0f9c1ae811c80331b6c54d86db0df21d4c428888910de581caf786a50ece547414f84dd02fa0f7c08f8129038e00649ba8417083a00e407f806922f2280c1bb88dd244e2412094c86f2a3a0f7c444960704f60fbc37c8437087a0f4c144816504b617041f883ea823f21bca8e83df1112581c13d86db07de1d4c37c8fa31c5a10dc21e83f107a60a242e081650041047623c823b0511046e17187b9058504662d181178a26042a08ac35b031203a2088c1a30311043e164843b0e0e46ea086c45d2bf1042e22e860a821304243aa8315163e0a3c06382e507390426590810b00ea10cc1c486e11222243406b892706ee2c7c1298a3b0dee0422085c43307121b84488890d0dfa249c1bb825314760426764937f0a1a22640be84e3198500fe65b8cb902120cf401f862916c1042665c86db2296230c45d888b10e643240848cab018e308c8c2810b031a43cc10e410b9972031c611875916c2188c9648cb100de0872084ccb90c3e18ac6588b61051e1794566403f807e2b32015c7530bd21012011c02b0046058c856410784060f92082c2d924e1040e0de8c4f024209f2070c7e90881007e3b88223003d02ee0688b8123462e5a04fcf7302823bc2047c0db1b8a027c19a808e813f027c0f981ff2015027e83181e7204d0276126826f15ed023e97682431bf20d840ef81a701b63714238810300d2023c36086c9059e027c133807708f20ef4083841d0275023e70a82431bf20d840ef81a701b63714238810320d6023c082835d01c233bc05d809d0212159419d806d2ae104261a582431aae4de4562408f848641ac70a8479011e0f7c05d88ea820f1b0436486d3059e016c133856b08f206ac1e382d08207041c08183610662077c1b08105065a4cdc06d8dc508e2042486883a0821304c430981b8820f077c06d8361266e11e41e1845d1dce0e840d481310c19040e1b081df266e036c89f887b08ba0cec773806c82030d8448380ae81db1be436d914b118222ec462885521921f34080939903a218a42088c0d188603b49f4410190aa08746a881d0811b02347c0401192e60042073c45b1ee5017e3b9933701ce48ac9388ee70a9601dc02f841481fb2b741348af480c3144c307860b0b560182017c385005e105207dc36b087a0ffa07cc64b0dfe5caa07bc755058d03be580826901a103960d480ef01c90206040884d0c1503ce214828881af0f9c1bb876108965762037c44b21d243943b19245007a56cc09a80590132035c03740ef8e920e04096831e81d7081474e40e58ec609d2071c15f20b1034e0018f49202903362ea80e48197505c0a540c188de0cd205fc42525b100be16f802e81770a2403a90ed052502e6a9680b58a261dc430a86ed277a44e48d688370b0a1524a9e8093025e12940d083bb21460b5ca1940b387025af2054cd79007635fa053c1f9040a081c0ff8f2e81431d8c98583d6812b0c0c5fc4091967e187c5a2408f859e0c5c35e8310811b358c8468397213d022e128830081134f343e740878242288416a4015804600a43b18014810b021404386230c522fc2043cbff0c3a2fe2042cb37165e186c596406980d22b0c0428abd0c3e2b2a042cacb00d22b0c30d862315820a2411d806d067616242c5844d08321f5a037c419215901a6042806f157e2b2c47288e90c2a2aec8e288c3118222ec445886f21922b249f480691582168c00d8ac72a22547450592210be216045014085959201bc55f90e9158217ac5658069107101ee314828880df01bc5608acb0632) (ReplayFast.packedGroup 6 0x77c01083ef01150086030802f002618a40178025004200940548c55002600bc21e842307ea065c5fb872f2d16233463f40a980c20b241f78013005e10fc01291b100110186012801303be022a029c6150172110a017c02f00260094056402f805e5ad45908ca9005e00946b68595085204e42f5973b0612215468d88c10c2a16649118fc7085e301a017c0251ada33c46148b20804f5a2ca988699052a23cc3868026804b00940178623002500be01285fd0ec6004c0ef8b21033200bc1bb83e72d6a33c40de84230756346c03087930c4203540298d3f0d6a04cc2c290cb070610dc73c91b901661c3c06e40538f9a2c8421180130332014c11481d680c3108c4628b790eee301c9cb8e7280a7004c59081990b2e215c2dc805301a500be0098b210332165c2fe80a9195234ec2148023044e33c468d93990dda301c37492eb24aa1884462848f1a7e1f341184025802600945908d79051e54b46548d3b1a361d3445d88c521fe1f3421485b304a10096012802f07de01841288b1280c34e643a9801325261de445d88c521921f3496484cd03be327c62e813923660d240ca96f31ae900be012801320d608943a9843d0b0e0dac0b08ac8804b1d8c009828f16265ad4671872b087a0fd462e8bfd2706112c0304023834a0bd420e836b0d521a9c201881b2ad5004e00982890476008c004844d00da05948c6854313d5008e5908453055a033a009c11100262dbc2118bb70ef22304437802316ba001c4658ba080472dbc21187791182200c42a8bb7004a2d2c2258753102e5cec3558ba917420f7c2d18763004602cc00ac45d063d004e0888bb707de1d4c08a8b5d085204e43bc88c1118a21bc3e696b106fe4e642228b350dd2004c18e954d23662ecc0ca9185017e075c22080ab179d004e37484290ef223041bf88552e762e843b188c323de04e41f78b4b058209445d495650b2e187c1698faf0052123c2f480c7127a00545d98bc3005e4b4407c8fd7175e2df42c28012817b077c065402d860e03a2013d24d004e00b439a95590d82559a04bc09720c6081c7a9408d88e6117423080bd00124f34062893100d254cca82808c818b118420796e9028a552c6b78cce817b118407b40b5824e04bc6f283d3210e4e2204bc1f32d91020e8288b3680f7116c06d404988ba3bc201ac21500f500ae04c8127042a4f3417f92e100ee55fc85b401f85ae0b6c00f402997020a245c586db0eea230c460887310de00a45c6970d00560a3c4cd8b53006a10a40e9845b08de11747e8877f2c6500ae5c5828900522e345c1802b16c603142118b830e562cfca9883eb171100ae5c586db05121dd446088552d6a5cec5a94029970a00a45c1861b171900a62cb8b8b0db60a243ba88c110aa1d8c5c6970d000e2d4c01a81590852074c2dc85e908de166c19d40118da600a4016953f0cd208d2003c0070df21d4c1ad828f0ec60a240de914b11760f9c8648783086e4e3c8228dc5086600ac30b801108de03342a594a7067500ae1478763000e1be43a9914b117643243c184372d9e0f9c9c78dc51d96092c0118377050a0574460886f03260184822835b048e012404b80d70056020c19d86930479025e5d3861f1711012606380d90e1e03748dc400786b60ddc147800716de2ea45cb861f17160f9c14480970e5601245a58a5908961c3c5be938f0356484204bc289037a01241bd40918ea617a41ed4083810610ec048408396d2187cb84407b8132465a039c5e5051e0622038c1890c362a5a004c00904b50186b67837707ce0f5c47e8dc508663e3a01bc28f15310036004825b00c22a843dc811b244601d4461888b01ae0ddc1f3844b0ec632d458f40098012003403080091642002400c8069298a2304437803680c304240954009801200340308433017a113403d40618eb60064004807508761c1c3c188cd102a4b3c0344009801a0024227807a8013002403d844b001a0d743ad8019047607d43c188cd07fa01a421990428013003400c843d0512113cb45800919750036030800d0eb600640388075087659d4466878f23f64714548407180c201c4580886d15cd01c6006801900e2035c00440718db60184006801900d2090c21a800f0df21d6c2f3968d00120a242ca839901dd0186006801900c22a545808ff30df2010414495890c4a2baa030c0190b7a003430d80610c2a54f40388a9f001217ac0398075087620e2039c771089654c4ac480b5012d01c600c85bd001a186c03082c523f61ba4b478075117643243128629277a0a240ca9589026e2bd408f806880c32a648fd807100e900360068b20806f232c581400d95421ee491188c110de046c03a85bd062a24444868019001a2c7c3b387690dee0d0c67685ef0bda0a7c2e0835506d65152006caa10f72488c460886f00320b14374844b01ae14bcaa68069086a0ad41b4813708ba003c3b38769032a22942e183df001a20fc7fd401980322b6c01b857715b21be40418ea0806f037c11d8019159a0cec0368ad110da096a00ccadb01be00645678585006e2b5c376806104760cec036845d271a04f2030c0e515b201cc0348377006e2b5c00c8acf082e018494392a3244e1294918403795b2039447888ed006d039606f80e5159e161456c8ce115b6230411d875304d9039600c8ada81bf037c56780e504b6)))) (q (q (ReplayFast.packedGroup 6 0x222c4398863001e00a437d85012b7a09740ca8bb500361c7c17b82bf22da2dc451393c7169a5a2c59b401b80162e645d586db001e00a48a588bb10c656f40ca8597000e00ec5af895f12c6006c17b968d057e45b45b8401ba296230443796b10db61bec42a88c310e6193413595fd0e2a1da407f857b07c21e5c40e849f05a60a22007c00b1732452c460886f10aa230c4458597000e2d7c007821721ee0a22007c6db0ec6031c7098bb50c961d54a8e960721f25a341ef827b0e9247cc5b8400b8db61d4c37c800b0036153c00e80f319c2230c460888b10e621bc007806b2d625b843178b9b10e2031c5d3951d2c2205ec38a876707c203fc26e9446801f338446287cd118221bc42a88c30fe61d4c2a7803102a60a240298195001e5ac4013813924ba18bc0ed80f507ed003e9cc81c7086e1be459580d1001e5bf41f582768063144c67088c110de230c439888b0ea6071c21b86f90db600c45b28a490e1e012c5ca80792a6d00c6019811719c2230443781c7086e1d4c3a4873b0b4604c40c98031052a2e7a019cce111822154013d73b05110076003801d000e002c5ac8b55003633840e388c311821fcc437802700aa01bc4658b56804f24844929399164a0a240298b512dfa005c1a4870f009a2d6a00dc00b0df21b6c003802900362d640138ce1038e230c21b8625111621cc5ab825d2a5a2d6c5a883af0af201440458b38804f001c00ec0ab0065006e07980290c4a001c005801b0df21d4c36d8ce1038e230c4608437111621cc12e801d07de0e341b589b7004e0d8c054803f075e2e9a013cb9f173a009c018403f8db654b459e83af16f500763a980070016006c67088c110de5ac4461888b0db600a4439825d108a071c21b86250df200745b48b671846168ca968763075e00fc10e80910af2468c27e85df064a571a00ecce11186222c36d802910e609749cc8125273233844618873118a1f340a98289032a04e492e81db01ea08cc3e887ff0882020401480952a5a19e4593401b80521be436d806b003a33840e388c3086e18944458873171e0974a968b9501760ebc5a08a49069a006a00ecb55015610745b2400b800e002c30f802880372d949cc8b2a80171be43a9914b0c3622ec864915f086e003c00d800b16ae031c5ad400b8df2186c3a9914b117643248af8437001e153c2cb87532296230402b886f2d62254446287cd10aa230c43986f90db6454c9d787150ed217a42bb80ff07c20cec114828908520b4c09c81dd04b214940058824803725442cb8753229622ec864915f118621cc46086db0c9633b4b08801d2d1a0c8400d400fa296230443788c311162e3c3b180c705f22e52003c00f015a105c0098ce1118221bc0e3800701d20e2405983eb11962e5406b8a4916c902ce67088c1118621cc45d8b6712762e3c087801d016502b6074875307120cd40998013000e02b48a588c3118222ec4458855219241cc8af8b67086e10ec0d6965f016502b60748b65187e094c1bb8007171e02fc5c99507165647ec2108b4107d602b205fc6db0ea61924764833f147645e42df88c110f21e841f88ce0801f003c14781228107085c5d18757268d003e5cc895f07122eac009845d2296230c4608873003a2ed407480d716e22d34007846d086606f47119023069a2cda007c0e916e20e242cb914b118621cc4af88c1003a2ed406b8b4d05920ddc437885511761b6c19a8c3f023a04cc1298ba30b765cbc063848f176200a494382f70106003a059cb571686035c5cf40ad81ae2e52018cb6700622d0a055c28927320802045c2f127322c92016d51908f1006e46085970eb2192c45288bb21924604461887311161b6c3f7889b053a0924070827e802f004c016808b002e006c5a2806b0c5630ec0638c5b0f9207fc0f980e900ea303c8a58a6924b9006e37c85a32a5a01d43b1914b1186230445d88c51082222c43790c90f9a43e49f4843707c606540558b3d16924e6400d8b2322ce00a2055c28f0b4618ac0f980ab24ba302cb928c108157312400d8c3681532d14a968b3c802f188c30f8919123a00a436d8b410b2e452c45d80a9167a4abc5a4864b0eb246143d0843706d249ec591914b118221bc46188730db6544467696112a3a17c42f9829f002e0d54abe40a99682452c45d90c91182200c03a86db123a24641f78a5925d206540ce819b09224fa421b90fb13ce2c8c1008b391b36110412a881e81172d3401680130116317c3108c410db626844ce8c4d2296230c460887310de02a428e92af18d21bdca888ced2c2254742f885f3053e032438a40a9805a2d340458c5f189a30d41228a588117004ca96828f00ea30d48a58c15189a266c46188c1085204e4420886f03a6022c620916702cd022e3b1837f21ca5c94203819318d100b6045802d002601d408a80ec805b317c5a68c570c4e3104626807500a617ac2ca8c35061200b460a408b81162d3430e8c568117186c3118b4281031bf487e4061840a041a017c453010100962f28a56802700940098d5a804b00bc3118024805f004c0178b9703122c02017c01300c22e5a012c025005e01840098b9704a2004c580828f191e356c0cb842901f646fca9688c70e9a340a030c01303462c02017c01300d50096009806b002600845cb8d450c52356a010c18908a60022009c0250026) (ReplayFast.packedGroup 6 0x4e642138a9900ca188c1568006803701a42138417001e4e6422e8a970c362a6400d841f060500460388a988017003c00581bc800b00740078005002200840009519018100760088021000206d41bf8445000a117423781c108190046002828f0b461d8ca96800f04ca0dfc9cc874f088a190423a825707aa52449e888a10ce61afc0854005803a0a3c0078453000206d413287630b46006c3a7801f0676095c002953d221a0c7c00894dc803f0074147800f088a114c00081b72a5a4e6406180070ec6056400d845d00da00bc02f8445005201b200ec021003a006c000921d05ce39d419d401d803a001c22e801f1e7d007600f801d043d007e010800125c2007c03b8127004e41c4a63402780024b8403b83c90782551c222800f001200c41d9401faa8e001c00d87710002049ca3392e10676001403b82e72a7a007c01783fb00ba4384013802900360274003402781c6531c185953f0e21007e00080070012241c019401b804e043422e953d0fe21d2400d801f2a3211d4237808907660174007401f8036009c029801308ba54f408687f10e76007c08c8771006e00ec19d814d1cea48d201dc7492a7a001c2bb90591e6600a4004807507f6103437e84171d4100de003828b1b8a0cec79980228037009c22e810d0fe21cec00f80070ee2118c00d828b1b8a0cec7998f3e803f1c3c013810d08ba54f43f8802f08961cec2d5800f2e7e007c9509044804f043400ec0730366002c007400da9e6008a001c1bd0019000600680070c8200740138001001e0f9c0508009014e11740014027803a009c007800d08de4352013cdc5066a11bc006401d88c60036003800d08ba367c6fc86bd003a1b3c50e95ab185a152200ec7710c2e3ed2006c007001a0c4c09983610037116c2228335001d0036003800d1b8a012a006c1a7008a009c0078007001a033403680470035003600780050a96004c00c800d0df20cd400e8623008200da013c045034e00ec01e854b004e006c03684470bc2158c89f4027807601141bf9399004e176c2ee871b0432026c403841280770114024833b06fe1764013c03b004e116c2094049808a069c00d833b00da011e22d8470808b01140238048809711747b240498002003a023c047008a003c19d844522d64f6c0134047808a003c84b802722d9011622e81a70a9603a400440018ee6001c8b6844523661b04364801b0002029a01dc37f082a009e36486d3020a0b6402d856a8047008c012c0611e7207c47f7401d886610bc007401b81b608840034015885210ac5dc400f804e118c013846f004e11dc007801d12e600ec12180150036248c15e83108037009c23b803b0486006c02291052e2e0074b9a800f037a001c0298025292a013a022c03b0036003c003862b20f500ee013801d001e001c01d9143002a00fe0228350802b0074013800f0f9e06f40c081270b46005201dc027003a003c0de85130076060422e910c8077003c0138475003a11740de851300cd009e007801b003a009c01f8047048606f40248479222a00ec22e860b11221fc435f86c712160092024c00f00360074013803f008e090c1ae94f3004a50544b98007020202bc09380a5069d011e4b98007012e5cfc02c81a7024202c201fc00f003a25cc003803f18c2069c22e8f3e807f011c013800f003a006c01f973e808f1184013801b0092009c007801d0f9e001c41f81431f9601f41219693010d00fe0908048807706f44b987330e76181c04f4031837a001c22d845d00525cfc90e812f0fe1009e007801b003a009c018800708b61174019d2030052081402c8e9c8063505400e4029835e480a013c00f003a25cc0d38c61014a116c003834f004701840f982071e61007600780070052009c00e845b1bf2069c1b0401d8052008c0078007003a37dc0f38e10803b00a40078007004603c441f8027003600740d3824e804f006c0148027001e00a441f8023000e01ec078402988de008c0078007005207f41038463204d00a601180291e8a003c6fb81a70036001c231804708ba20fc1ba40298046006c007800703fe118c0238f671caa20fc0d88efe8047006c01480232202003c00386231c2900a611f84770486105c01880330ce200a2019cf0b005100c670a801b001e001c3119100805311743074023801e001c05e87710036008c0d3802788ba152a011c00f000e02f400d836108ba039a00ec01b001e001c07890af107e069c238401b8026006c034800f001254b400c80070d4601d4037826901fa18ac574401b80d2006420e8ce1117643244618873001e001c35180750db60024225801b087a1be48c083af00fd006e58a80231605003e2f2800904760c3c03680a280170a3c00440078026002c0078007005200740058082800f002c013864b176a19245d88725001e001c5af8b990172031c5bf82170035009e003800b16be2e6401380290062031c10b8ba30eae165407982ef19c100c6007800700162d7c5da875501e6338446188c1111621bc0bd8767095e17a41318216804f003c0058b9900622ed491f80268063002c5cc800f00621654013403180162e640038b5f001e00c42a786db2d1a2dc49cc80ab06922cdc6708b4d11820bc41c784512a5a085a018c757004f2e8c00ed52d04d62dfa00dc3090511003e0058b990db62eac8a588c31176)) (q (ReplayFast.packedGroup 4 0x7c9e68019002211d42399399011e002c010802319b2049c1e1914f13c100860038437011e00149158f3303e6081400b870b018e00ac7f4834d0109007e2348019803210b400dc011001217940008007000a10dc237845d0036008c7eb883f0051006e00485e5000250cc00e4019800a10dc00c823b00020dfc2069341024e4f3a00cc4370032006a006c00d000d006e1bf9646803310dc9cc801108f22974667845d051a391497680b502265ad43229579003d0046abf846f08ba001400491b32732006c003929d086e004400e80291b8a006200ec009000e00d400e400b81260264005401f8086002200ed41501d5006e94e85e50011006694e85e5000e10dc0114011a53a00242f28007086e518c7eb8022801700240118dc5015d0026009800b00320024008842d0892463c04683e7005a3df200cc01105ca002e008800b01d20062005c3ef00160002008c00f2732006c0078ce11176432400e8075003e00843a992c9000e001415680108043007403a801b0585007e00e807500363384461887313322a8200ec00f088e0074007801f088e006c67088c30db6003c00283a10e1e00e41a48b1e803f003cabf846f0036338446188730db61be4460886f0ea602da00ec45505d5006e00e801f0036019200fd399001d00760078069000a) (q (ReplayFast.packedGroup 3 0x3a4222800b0022117401280090ee6069ca0a8062802300240ef80e92e6a4e64a64800d088a002c008926312450046237804e801b003423781df024e43b40029340801b077c00680051fad00366e28009088a002c22e92028017004400580190002248c0048007000a10dc23784752732040c1bf840d2682049c01f8065087e0052005c43700320004003800500221174005800d004650cc0098479085a0072009c019000e10dc0088001001a004c23493cd2aea07cc10280171fce0c846ee400b886e00640008007000a049c074801b001606ea00cc8530011004e21b801f0026006400485e507ba062200cc007086e) (ReplayFast.packedGroup 1 0x9000e000c11d800701d2000400281bc8007044407480050005001e00785e5000e077c000800d03be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34509 : (runProg 6 (evenMask 217) (s34509,get4 s34509 0) p34509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h46 h47 h52 h60 h62 h64 h78 h91 h96 h106 h112 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s34509 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,(R Z7274 u46 46),(R u1 Z4 1)⟩,⟨Z722,Z4524,Z722,Z722⟩,⟨(R Z1471 u61 61),(R Z5179 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u47 Z2310 47),(R Z6286 u52 52),(R u47 Z2310 47),(R u47 Z2310 47)⟩⟩,⟨⟨(R u68 Z173 68),Z3782,(R Z7477 u52 52),(R u68 Z173 68)⟩,⟨Z940,(R Z4742 u78 78),Z940,Z940⟩,⟨(R u65 Z1689 65),(R Z5362 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R Z6658 u46 46),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z361 68),(R Z4016 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1113,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1113,Z1113⟩,⟨(R u53 Z1885 53),(R Z5667 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z6840,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4198,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5002 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2046,(R (R Z5865 u120 120) u127 127),Z2046,Z2046⟩,⟨(R u47 Z3231 47),Z7059,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3609,Z7333,(R u65 Z25 65)⟩,⟨(R Z754 u111 111),(R (R Z4586 u106 106) u127 127),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u62 Z1509 62),Z5229,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u47 Z2416 47),(R Z6342 u52 52),(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨(R u65 Z219 65),Z3833,Z7733,(R u65 Z219 65)⟩,⟨(R u4 Z982 4),(R (R Z4767 u78 78) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1736,(R Z5396 u127 127),Z1736,Z1736⟩,⟨(R (R Z2718 u120 120) u124 124),Z6733,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4057,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1134,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1134,Z1134⟩,⟨Z1928,(R Z5712 u106 106),Z1928,Z1928⟩,⟨(R u57 Z2921 57),Z6888,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z612,(R Z4251 u127 127),Z612,Z612⟩,⟨Z1322,(R Z5025 u120 120),Z1322,Z1322⟩,⟨(R u57 Z2102 57),Z6042,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3675,Z7399,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u1 Z814 1),Z4626,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5267 u127 127),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6461,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨Z277,Z3876,(R Z7835 u52 52),Z277⟩,⟨(R u53 Z1027 53),(R Z4790 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1797,Z5536,Z1797,Z1797⟩,⟨(R u117 Z2741 117),(R Z6762 u52 52),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,⟨Z1177,(R Z4927 u106 106),Z1177,Z1177⟩,⟨Z1970,(R Z5753 u106 106),Z1970,Z1970⟩,⟨(R u121 Z2940 121),(R Z6915 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4382 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1373 91),(R Z5072 u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2191,Z6126,Z2191,Z2191⟩,⟨Z3425,Z7129,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3729,(R Z7442 u52 52),(R u4 Z156 4)⟩,⟨Z888,(R Z4693 u120 120),Z888,Z888⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5298,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2597,(R Z6553 u46 46),Z2597,Z2597⟩⟩,⟨⟨Z328,(R Z3982 u78 78),Z328,Z328⟩,⟨Z1070,(R Z4840 u78 78),Z1070,Z1070⟩,⟨(R u4 Z1833 4),Z5561,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6787,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z532,(R Z4118 u127 127),Z532,Z532⟩,⟨(R u96 Z1216 96),Z4967,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2007,(R Z5795 u127 127),Z2007,Z2007⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6961,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z706,Z4478,Z706,Z706⟩,⟨(R u60 Z1409 60),Z5139,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R Z2237 u111 111),Z6210,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3495,Z7179,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3581,Z7296,(R u1 Z10 1)⟩,⟨Z732,(R Z4538 u120 120),Z732,Z732⟩,⟨Z1479,Z5194,Z1479,Z1479⟩,⟨Z2330,Z6302,Z2330,Z2330⟩⟩,⟨⟨(R u1 Z180 1),Z3787,Z7506,(R u1 Z180 1)⟩,⟨(R u91 Z945 91),(R (R Z4747 u78 78) u120 120),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u65 Z1700 65),(R Z5369 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R Z6694 u46 46) u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z371 68),(R Z4030 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1118,(R Z4871 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1900 117),Z5674,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2822 53),(R Z6846 u52 52),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4214 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1288,Z5007,Z1288,Z1288⟩,⟨(R u112 Z2061 112),Z5982,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3323,(R Z7066 u52 52),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z7356,(R u65 Z31 65)⟩,⟨Z758,Z4592,Z758,Z758⟩,⟨(R u62 Z1519 62),Z5247,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u47 Z2420 47),Z6362,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨Z237,Z3840,(R Z7744 u46 46),Z237⟩,⟨(R u68 Z999 68),(R Z4773 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1761,(R (R Z5414 u120 120) u127 127),Z1761,Z1761⟩,⟨(R u53 Z2725 53),Z6738,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4068,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1155,Z4910,Z1155,Z1155⟩,⟨Z1947,Z5719,Z1947,Z1947⟩,⟨(R u57 Z2928 57),Z6892,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z623,(R Z4274 u106 106),Z623,Z623⟩,⟨Z1328,(R Z5032 u120 120),Z1328,Z1328⟩,⟨(R u121 Z2126 121),Z6058,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,Z7096,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,Z7412,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u1 Z825 1),(R Z4634 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 Z1582 96),(R Z5272 u106 106),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6486 u52 52),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z301,Z3880,Z301,Z301⟩,⟨(R u53 Z1038 53),(R (R Z4795 u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1805,(R Z5542 u106 106),Z1805,Z1805⟩,⟨(R u117 Z2745 117),Z6769,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4092,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1181,Z4932,Z1181,Z1181⟩,⟨Z1974,(R Z5762 u106 106),Z1974,Z1974⟩,⟨(R u121 Z2944 121),(R Z6928 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z657,Z4390,Z657,Z657⟩,⟨(R u91 Z1379 91),Z5080,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2196 47),Z6146,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3441,(R Z7135 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,Z7448,(R u68 Z161 68)⟩,⟨Z899,(R Z4708 u127 127),Z899,Z899⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5306 u127 127),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2601,(R Z6562 u52 52),Z2601,Z2601⟩⟩,⟨⟨Z333,(R Z3987 u78 78),Z333,Z333⟩,⟨Z1082,(R (R Z4848 u78 78) u127 127),Z1082,Z1082⟩,⟨(R u68 Z1853 68),(R Z5573 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6802 u46 46),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z546,Z4126,Z546,Z546⟩,⟨Z1235,Z4971,Z1235,Z1235⟩,⟨Z2022,(R Z5807 u120 120),Z2022,Z2022⟩,⟨(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64),(R Z7018 u46 46),(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64),(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64)⟩⟩,⟨⟨Z710,Z4493,Z710,Z710⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5148 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2242,(R Z6226 u52 52),Z2242,Z2242⟩,⟨Z3503,Z7190,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,Z7301,(R u1 Z15 1)⟩,⟨Z737,(R Z4551 u127 127),Z737,Z737⟩,⟨Z1497,Z5203,Z1497,Z1497⟩,⟨Z2346,Z6312,Z2346,Z2346⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R Z7527 u46 46),(R u65 Z202 65)⟩,⟨Z956,(R Z4756 u78 78),Z956,Z956⟩,⟨Z1717,(R (R Z5381 u106 106) u127 127),Z1717,Z1717⟩,⟨Z2665,Z6719,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4047 u78 78) u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1123,(R Z4878 u78 78),Z1123,Z1123⟩,⟨(R u117 Z1909 117),Z5681,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2857 u120 120) u127 127),(R Z6852 u46 46),(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z592 68),Z4219,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1299,(R Z5013 u106 106),Z1299,Z1299⟩,⟨(R Z2079 u120 120),Z6006,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3333,Z7072,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z7362,Z35⟩,⟨(R (R Z782 u32 32) u48 48),(R Z4605 u120 120),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1531,Z5253,Z1531,Z1531⟩,⟨(R u112 Z2491 112),Z6409,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨Z250,Z3860,(R Z7801 u52 52),Z250⟩,⟨(R u68 Z1008 68),(R Z4778 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1771,Z5524,Z1771,Z1771⟩,⟨(R u53 Z2731 53),Z6743,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z436,Z4078,Z436,Z436⟩,⟨Z1161,Z4915,Z1161,Z1161⟩,⟨Z1959,Z5727,Z1959,Z1959⟩,⟨(R u121 Z2932 121),Z6902,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z640,Z4294,Z640,Z640⟩,⟨Z1336,(R Z5046 u127 127),Z1336,Z1336⟩,⟨Z2140,(R Z6086 u46 46),Z2140,Z2140⟩,⟨Z3390,Z7108,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3696,Z7425,(R u68 (R u65 Z118 65) 68)⟩,⟨Z859,(R Z4647 u127 127),Z859,Z859⟩,⟨(R u91 Z1590 91),Z5279,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6526 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z310,Z3884,Z310,Z310⟩,⟨(R u117 Z1056 117),(R (R Z4816 u78 78) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1815,(R (R Z5547 u106 106) u120 120),Z1815,Z1815⟩,⟨(R u117 Z2750 117),(R Z6775 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z515,Z4101,Z515,Z515⟩,⟨Z1192,Z4940,Z1192,Z1192⟩,⟨Z1978,(R Z5774 u106 106),Z1978,Z1978⟩,⟨Z2999,Z6935,Z2999,Z2999⟩⟩,⟨⟨Z664,(R Z4408 u120 120),Z664,Z664⟩,⟨(R u91 Z1387 91),Z5106,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2213,(R Z6156 u46 46),Z2213,Z2213⟩,⟨Z3469,(R Z7141 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3754,Z7455,(R u68 Z165 68)⟩,⟨Z911,(R (R Z4720 u120 120) u127 127),Z911,Z911⟩,⟨(R u96 Z1649 96),Z5331,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2608,(R Z6594 u52 52),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z340 4),(R Z3995 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1098,(R Z4853 u78 78),Z1098,Z1098⟩,⟨(R u68 Z1860 68),(R (R Z5583 u120 120) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),Z6820,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4150 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1253 57),(R Z4978 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2027 u111 111),(R Z5824 u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7044,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u47 Z714 47),(R Z4510 u127 127),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1448,Z5157,Z1448,Z1448⟩,⟨(R u60 Z2256 60),Z6250,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3530,Z7195,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7309,(R u65 Z21 65)⟩,⟨Z745,(R Z4569 u106 106),Z745,Z745⟩,⟨Z1505,Z5224,Z1505,Z1505⟩,⟨(R u47 Z2412 47),Z6326,(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R Z7641 u52 52),(R u65 Z212 65)⟩,⟨Z970,(R Z4760 u78 78),Z970,Z970⟩,⟨Z1726,(R Z5389 u127 127),Z1726,Z1726⟩,⟨(R (R Z2714 u120 120) u124 124),Z6725,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4053,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1127,(R (R Z4890 u78 78) u120 120),Z1127,Z1127⟩,⟨(R u117 Z1917 117),(R Z5701 u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2882 u52 52),(R Z6874 u46 46),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z603,Z4233,Z603,Z603⟩,⟨(R Z1310 u58 58),(R (R Z5020 u106 106) u127 127),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u57 Z2091 57),Z6030,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3352,Z7077,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3647,(R Z7379 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z792 96),(R Z4617 u127 127),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1567,Z5259,Z1567,Z1567⟩,⟨(R u112 Z2495 112),(R Z6442 u52 52),(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨Z264,Z3868,Z7818,Z264⟩,⟨(R u68 Z1015 68),(R Z4785 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1788,(R Z5531 u127 127),Z1788,Z1788⟩,⟨(R u117 Z2737 117),Z6749,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z459,(R Z4083 u106 106),Z459,Z459⟩,⟨Z1172,Z4921,Z1172,Z1172⟩,⟨Z1965,(R Z5739 u120 120),Z1965,Z1965⟩,⟨(R u121 Z2936 121),Z6908,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4311 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1340,Z5057,Z1340,Z1340⟩,⟨(R (R Z2159 u46 46) u58 58),Z6110,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3418,Z7122,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3716,Z7435,(R u4 Z152 4)⟩,⟨Z879,Z4676,Z879,Z879⟩,⟨(R u96 Z1633 96),Z5286,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2560,Z6541,Z2560,Z2560⟩⟩,⟨⟨Z321,(R Z3974 u78 78),Z321,Z321⟩,⟨(R u117 Z1064 117),(R (R Z4822 u78 78) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1822 4),Z5554,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),Z6782,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z523,(R Z4106 u120 120),Z523,Z523⟩,⟨(R Z1207 u32 32),Z4944,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z1988 47),(R (R Z5782 u106 106) u127 127),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u57 Z3010 57),Z6940,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4420 u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u91 Z1391 91),(R Z5128 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2224,Z6182,Z2224,Z2224⟩,⟨Z3475,(R Z7165 u52 52),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,(R Z7464 u46 46),(R u68 Z169 68)⟩,⟨Z916,(R Z4737 u78 78),Z916,Z916⟩,⟨(R u96 Z1653 96),(R Z5339 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2613,Z6634,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4010 u78 78) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1103,(R (R Z4859 u78 78) u106 106),Z1103,Z1103⟩,⟨Z1865,(R Z5659 u120 120),Z1865,Z1865⟩,⟨(R u53 Z2808 53),Z6833,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4174 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1268 121),Z4996,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2033,(R (R Z5834 u120 120) u127 127),Z2033,Z2033⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7053,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u47 Z718 47),Z4518,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1459,(R Z5164 u127 127),Z1459,Z1459⟩,⟨(R u112 Z2275 112),Z6260,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3547,Z7248,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R Z7283 u46 46),(R u1 Z5 1)⟩,⟨(R u47 Z723 47),Z4530,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R Z1472 u61 61),(R Z5183 u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6288 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z174 68),Z3783,(R Z7479 u46 46),(R u68 Z174 68)⟩,⟨(R Z941 u27 27),(R Z4743 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1692 65),Z5364,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R Z6666 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z365 68),(R Z4020 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1114,(R (R (R Z4867 u78 78) u106 106) u127 127),Z1114,Z1114⟩,⟨(R u53 Z1887 53),(R (R Z5668 u106 106) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2819 53),Z6842,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4206,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5003,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2052 u48 48),Z5914,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7062,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,(R Z7339 u46 46),(R u65 Z28 65)⟩,⟨(R Z755 u111 111),(R (R Z4587 u106 106) u127 127),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u62 Z1510 62),Z5230,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u47 Z2417 47),Z6354,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨Z225,Z3835,Z7735,Z225⟩,⟨(R u4 Z984 4),(R Z4768 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1744,(R Z5407 u127 127),Z1744,Z1744⟩,⟨(R u53 Z2721 53),Z6735,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4058,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1135,Z4904,Z1135,Z1135⟩,⟨Z1931,(R (R Z5713 u106 106) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2922 57),Z6889,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z614,Z4258,Z614,Z614⟩,⟨Z1325,(R Z5028 u127 127),Z1325,Z1325⟩,⟨(R u121 Z2121 121),Z6044,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3373,Z7086,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3677,Z7400,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u1 Z817 1),Z4628,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1575 u27 27) u32 32),(R Z5268 u106 106),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6470,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R Z279 u78 78),Z3877,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u53 Z1030 53),(R Z4791 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1799,Z5537,Z1799,Z1799⟩,⟨(R u117 Z2742 117),Z6764,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4089,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1178,Z4928,Z1178,Z1178⟩,⟨Z1971,(R Z5756 u106 106),Z1971,Z1971⟩,⟨(R u121 Z2941 121),Z6917,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z653,(R Z4383 u106 106),Z653,Z653⟩,⟨(R u91 Z1375 91),Z5074,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2193,Z6129,Z2193,Z2193⟩,⟨Z3427,Z7131,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3733,Z7444,(R u4 Z157 4)⟩,⟨Z890,(R Z4705 u127 127),Z890,Z890⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5299 u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2598,(R Z6554 u46 46),Z2598,Z2598⟩⟩,⟨⟨Z329,(R Z3984 u78 78),Z329,Z329⟩,⟨Z1076,(R Z4843 u78 78),Z1076,Z1076⟩,⟨(R u4 Z1836 4),(R Z5562 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2759 53),Z6788,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4119 u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1219 96),Z4968,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2010,Z5802,Z2010,Z2010⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6964,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z707,Z4482,Z707,Z707⟩,⟨(R u60 Z1410 60),Z5140,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R Z2238 u111 111),Z6214,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3498,(R Z7184 u46 46),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3582,Z7297,(R u1 Z11 1)⟩,⟨Z733,(R Z4540 u120 120),Z733,Z733⟩,⟨Z1481,Z5197,Z1481,Z1481⟩,⟨(R Z2342 u111 111),Z6306,(R Z2342 u111 111),(R Z2342 u111 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3789,(R Z7510 u52 52),(R u1 Z186 1)⟩,⟨(R u91 Z948 91),(R (R Z4750 u78 78) u127 127),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1703 65),(R Z5372 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6713,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4034 u78 78) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1119,(R (R Z4872 u78 78) u120 120),Z1119,Z1119⟩,⟨(R u117 Z1903 117),Z5675,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2844 117),Z6848,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4215 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1289,(R Z5008 u120 120),Z1289,Z1289⟩,⟨(R u112 Z2065 112),Z5989,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3325,Z7069,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z7357,(R u65 Z32 65)⟩,⟨(R Z779 u32 32),Z4598,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u62 Z1520 62),(R Z5248 u106 106),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u47 Z2421 47),Z6378,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨Z242,Z3854,(R Z7759 u46 46),Z242⟩,⟨(R u68 Z1002 68),(R (R Z4774 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1762 u106 106),Z5521,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2726 53),Z6739,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4073,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1156,(R Z4911 u106 106),Z1156,Z1156⟩,⟨(R Z1948 u46 46),Z5720,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6896,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨Z637,Z4278,Z637,Z637⟩,⟨Z1330,(R Z5035 u127 127),Z1330,Z1330⟩,⟨(R u121 Z2128 121),Z6061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,Z7097,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,Z7413,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z840 65),(R Z4636 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5273 u106 106) u120 120),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6493,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z302,Z3881,Z302,Z302⟩,⟨(R u53 Z1041 53),(R (R Z4798 u78 78) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1808,(R Z5543 u106 106),Z1808,Z1808⟩,⟨(R u117 Z2747 117),Z6770,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4097,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1182,(R Z4933 u120 120),Z1182,Z1182⟩,⟨Z1975,(R Z5763 u106 106),Z1975,Z1975⟩,⟨(R u121 Z2945 121),Z6932,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z658,Z4398,Z658,Z658⟩,⟨(R u91 Z1381 91),(R Z5084 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2198,Z6149,Z2198,Z2198⟩,⟨Z3451,Z7137,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R Z7449 u46 46),(R u68 Z162 68)⟩,⟨Z901,(R (R Z4717 u120 120) u127 127),Z901,Z901⟩,⟨(R u96 Z1646 96),(R (R Z5309 u120 120) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2602,Z6578,Z2602,Z2602⟩⟩,⟨⟨Z334,(R Z3988 u78 78),Z334,Z334⟩,⟨Z1087,(R (R Z4849 u78 78) u106 106),Z1087,Z1087⟩,⟨(R u68 Z1854 68),(R Z5576 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2763 53),Z6808,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4134,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1242 57),Z4973,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2024 u111 111),(R Z5810 u127 127),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z7023 u46 46),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨Z711,Z4494,Z711,Z711⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5149 u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u60 Z2245 60),Z6234,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3505,Z7191,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7302,(R u1 Z16 1)⟩,⟨Z739,(R Z4552 u127 127),Z739,Z739⟩,⟨Z1498,(R Z5204 u120 120),Z1498,Z1498⟩,⟨(R Z2347 u111 111),Z6316,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R Z7576 u52 52),(R u65 Z206 65)⟩,⟨(R u91 Z958 91),(R Z4757 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1718,Z5382,Z1718,Z1718⟩,⟨Z2695,Z6720,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4048 u78 78) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1124,(R (R Z4879 u78 78) u120 120),Z1124,Z1124⟩,⟨(R u117 Z1911 117),(R Z5683 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2875,(R Z6854 u52 52),Z2875,Z2875⟩⟩,⟨⟨Z595,Z4220,Z595,Z595⟩,⟨Z1300,(R Z5015 u106 106),Z1300,Z1300⟩,⟨Z2083,(R Z6014 u46 46),Z2083,Z2083⟩,⟨Z3337,Z7073,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3641,Z7364,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z783 u32 32) u48 48),(R Z4606 u120 120),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u96 Z1537 96),(R Z5254 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6410,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩⟩,⟨⟨Z251,Z3861,(R Z7806 u52 52),Z251⟩,⟨(R u68 Z1010 68),(R Z4779 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1773,Z5526,Z1773,Z1773⟩,⟨(R u53 Z2732 53),(R Z6744 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z440,Z4079,Z440,Z440⟩,⟨Z1162,Z4916,Z1162,Z1162⟩,⟨Z1961,(R Z5728 u120 120),Z1961,Z1961⟩,⟨(R u121 Z2933 121),Z6905,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z641,(R Z4298 u120 120),Z641,Z641⟩,⟨Z1337,(R Z5047 u120 120),Z1337,Z1337⟩,⟨Z2145,(R Z6088 u46 46),Z2145,Z2145⟩,⟨Z3412,Z7109,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3707,Z7428,(R u4 Z144 4)⟩,⟨Z864,(R Z4648 u127 127),Z864,Z864⟩,⟨(R u91 Z1591 91),Z5280,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6533,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z315,Z3907,Z315,Z315⟩,⟨(R u117 Z1058 117),(R Z4817 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1816,(R (R Z5550 u106 106) u127 127),Z1816,Z1816⟩,⟨(R u117 Z2751 117),(R Z6777 u52 52),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4102,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1195,Z4941,Z1195,Z1195⟩,⟨(R u47 Z1982 47),(R (R Z5775 u106 106) u120 120),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6936,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z666,(R Z4417 u127 127),Z666,Z666⟩,⟨(R u91 Z1388 91),Z5107,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2217,(R Z6162 u52 52),Z2217,Z2217⟩,⟨Z3470,(R Z7143 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3756,Z7456,(R u68 Z166 68)⟩,⟨Z913,(R Z4733 u78 78),Z913,Z913⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5332,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2609,Z6602,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z341 4),(R Z4002 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1099,(R Z4854 u78 78),Z1099,Z1099⟩,⟨(R u68 Z1862 68),(R Z5653 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2805 u120 120) u126 126),Z6823,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u4 Z557 4),Z4154,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u57 Z1254 57),Z4991,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2028 u111 111),(R Z5827 u127 127),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7048,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4512 u127 127),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1450,Z5159,Z1450,Z1450⟩,⟨(R u60 Z2258 60),Z6253,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3531,Z7197,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7316 u46 46),(R u65 Z22 65)⟩,⟨Z748,(R Z4570 u106 106),Z748,Z748⟩,⟨Z1506,(R Z5225 u106 106),Z1506,Z1506⟩,⟨(R u47 Z2413 47),Z6330,(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨(R u65 Z213 65),Z3829,Z7644,(R u65 Z213 65)⟩,⟨(R u4 Z973 4),(R Z4762 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1729,Z5391,Z1729,Z1729⟩,⟨(R Z2715 u120 120),Z6726,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4054,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1128,(R (R Z4893 u78 78) u127 127),Z1128,Z1128⟩,⟨Z1919,(R (R Z5704 u120 120) u127 127),Z1919,Z1919⟩,⟨(R Z2883 u64 64),(R (R Z6879 u46 46) u52 52),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z606,(R Z4238 u120 120),Z606,Z606⟩,⟨(R Z1311 u58 58),Z5021,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u57 Z2093 57),Z6034,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3353,(R Z7078 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3649,(R Z7384 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u112 (R u96 Z794 96) 112),(R Z4618 u127 127),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1568,Z5260,Z1568,Z1568⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6450,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩⟩,⟨⟨Z270,Z3873,(R Z7819 u46 46),Z270⟩,⟨(R u68 Z1016 68),(R Z4787 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1789,(R Z5532 u106 106),Z1789,Z1789⟩,⟨(R u117 Z2738 117),Z6754,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z461,Z4085,Z461,Z461⟩,⟨Z1174,Z4923,Z1174,Z1174⟩,⟨Z1966,(R Z5743 u120 120),Z1966,Z1966⟩,⟨(R u121 Z2937 121),Z6910,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4374,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u91 Z1369 91),Z5062,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6114,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3420,Z7123,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3719,Z7438,(R u4 Z153 4)⟩,⟨Z882,(R Z4678 u120 120),Z882,Z882⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5287,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6545,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩⟩,⟨⟨Z322,(R Z3976 u78 78),Z322,Z322⟩,⟨(R u117 Z1065 117),(R (R Z4825 u78 78) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1825 4),(R Z5555 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6783,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4107 u120 120),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1208 u32 32),Z4947,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 Z1995 47),(R (R (R Z5785 u106 106) u120 120) u127 127),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z3011 57),Z6941,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4470,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u91 Z1392 91),Z5129,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2230,Z6193,Z2230,Z2230⟩,⟨Z3488,(R (R Z7168 u46 46) u52 52),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3776,Z7468,(R u68 Z170 68)⟩,⟨Z917,(R Z4739 u78 78),Z917,Z917⟩,⟨Z1659,(R Z5353 u106 106),Z1659,Z1659⟩,⟨(R Z2634 u52 52),(R Z6638 u46 46),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4013 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1105,(R (R Z4860 u78 78) u106 106),Z1105,Z1105⟩,⟨Z1871,(R Z5662 u127 127),Z1871,Z1871⟩,⟨(R u53 Z2809 53),Z6834,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4186 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1270 121),Z4997,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2036,(R Z5853 u120 120),Z2036,Z2036⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7056,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z719,Z4519,Z719,Z719⟩,⟨Z1461,Z5167,Z1461,Z1461⟩,⟨(R (R Z2292 u106 106) u124 124),Z6270,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3548,(R Z7253 u46 46),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,Z7293,(R u1 Z7 1)⟩,⟨(R u47 Z724 47),Z4533,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R Z1473 u61 61),(R Z5186 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2326,Z6294,Z2326,Z2326⟩⟩,⟨⟨Z175,Z3784,(R Z7481 u52 52),Z175⟩,⟨(R Z942 u27 27),(R Z4745 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1694 65),Z5365,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,(R Z6674 u46 46),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z366 68),(R Z4025 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1115,(R Z4868 u78 78),Z1115,Z1115⟩,⟨(R u53 Z1888 53),(R (R Z5671 u106 106) u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2820 53),Z6843,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4210,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1279 121),Z5004,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2058 112),Z5958,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3317,Z7063,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7349 u46 46),(R u65 Z29 65)⟩,⟨(R Z756 u111 111),(R (R Z4588 u106 106) u127 127),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1517,(R Z5231 u120 120),Z1517,Z1517⟩,⟨(R u47 Z2418 47),Z6358,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨Z228,Z3837,(R Z7737 u46 46),Z228⟩,⟨(R u4 Z987 4),(R Z4770 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1750,(R Z5408 u120 120),Z1750,Z1750⟩,⟨(R u53 Z2722 53),Z6736,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4059,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1137,Z4905,Z1137,Z1137⟩,⟨Z1937,(R (R Z5716 u106 106) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2926 57),Z6890,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z615,Z4266,Z615,Z615⟩,⟨Z1326,Z5030,Z1326,Z1326⟩,⟨(R u121 Z2123 121),Z6046,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,Z7087,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,Z7402,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u1 Z819 1),Z4629,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5269 u106 106),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6478 u46 46),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨(R Z280 u78 78),Z3878,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u53 Z1032 53),(R Z4793 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1802,(R Z5538 u120 120),Z1802,Z1802⟩,⟨(R u117 Z2743 117),Z6767,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4090,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1179,Z4929,Z1179,Z1179⟩,⟨Z1972,(R (R Z5757 u106 106) u120 120),Z1972,Z1972⟩,⟨(R u121 Z2942 121),Z6922,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z654,Z4386,Z654,Z654⟩,⟨(R u91 Z1376 91),Z5077,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u47 Z2194 47),Z6130,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3428,Z7132,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3735,Z7445,(R u4 Z158 4)⟩,⟨Z895,(R Z4706 u127 127),Z895,Z895⟩,⟨(R u96 Z1643 96),(R Z5302 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2599,(R Z6556 u46 46),Z2599,Z2599⟩⟩,⟨⟨Z330,(R Z3985 u78 78),Z330,Z330⟩,⟨Z1077,(R Z4844 u78 78),Z1077,Z1077⟩,⟨(R u68 Z1848 68),(R Z5565 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),(R Z6789 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4120 u127 127),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u96 Z1222 96),(R Z4969 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2013,(R Z5803 u120 120),Z2013,Z2013⟩,⟨(R u60 Z3062 60),Z6976,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z708,Z4490,Z708,Z708⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5144 u120 120),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2240 u111 111),(R Z6218 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3500,(R Z7186 u52 52),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,Z7298,(R u1 Z12 1)⟩,⟨Z734,(R Z4549 u127 127),Z734,Z734⟩,⟨Z1495,Z5199,Z1495,Z1495⟩,⟨(R Z2344 u111 111),Z6309,(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨(R u1 Z192 1),Z3801,(R Z7518 u46 46),(R u1 Z192 1)⟩,⟨(R u91 Z952 91),(R Z4752 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1706,(R Z5374 u106 106),Z1706,Z1706⟩,⟨Z2661,Z6716,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4045 u78 78) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1120,(R (R Z4875 u78 78) u127 127),Z1120,Z1120⟩,⟨(R u117 Z1905 117),(R Z5676 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2845 117),Z6850,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4217,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1290,(R Z5011 u127 127),Z1290,Z1290⟩,⟨(R u112 Z2067 112),Z5990,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3327,Z7070,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R Z7358 u46 46),(R u65 Z33 65)⟩,⟨(R Z780 u48 48),Z4602,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u96 Z1527 96),Z5249,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R u47 Z2422 47) u48 48),(R Z6386 u46 46),(R (R u47 Z2422 47) u48 48),(R (R u47 Z2422 47) u48 48)⟩⟩,⟨⟨Z248,Z3858,(R (R Z7764 u46 46) u52 52),Z248⟩,⟨(R u68 Z1004 68),(R Z4775 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1763 u106 106),(R Z5522 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2728 53),Z6740,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4074,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1157,Z4912,Z1157,Z1157⟩,⟨(R Z1949 u46 46),(R Z5721 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2930 121),(R Z6897 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z638,Z4282,Z638,Z638⟩,⟨Z1331,Z5042,Z1331,Z1331⟩,⟨(R Z2131 u106 106),Z6078,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3386,Z7098,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,Z7423,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z845 65),(R Z4645 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u91 Z1585 91) 96),(R (R Z5276 u106 106) u127 127),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6494,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z303,Z3882,Z303,Z303⟩,⟨(R u53 Z1043 53),(R Z4814 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1813,(R Z5545 u106 106),Z1813,Z1813⟩,⟨(R u117 Z2748 117),Z6773,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z493,Z4098,Z493,Z493⟩,⟨Z1186,(R Z4936 u127 127),Z1186,Z1186⟩,⟨Z1976,(R (R Z5764 u106 106) u120 120),Z1976,Z1976⟩,⟨(R u121 Z2981 121),Z6933,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z660,Z4400,Z660,Z660⟩,⟨(R u91 Z1384 91),(R Z5087 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2200 47),Z6150,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3456,Z7139,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,(R Z7451 u52 52),(R u68 Z163 68)⟩,⟨Z903,(R (R Z4718 u120 120) u127 127),Z903,Z903⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5329,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2604,(R Z6586 u46 46),Z2604,Z2604⟩⟩,⟨⟨(R u4 Z335 4),(R Z3993 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1088,(R Z4850 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1857 68),(R Z5577 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),Z6809,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4142,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1244 57),Z4974,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2025 u111 111),(R (R Z5813 u120 120) u127 127),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u60 (R (R Z3076 u52 52) u58 58) 60),Z7038,(R u60 (R (R Z3076 u52 52) u58 58) 60),(R u60 (R (R Z3076 u52 52) u58 58) 60)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4498 u120 120),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u96 Z1431 96),(R (R Z5153 u106 106) u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u60 Z2250 60),Z6236,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3506,Z7192,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7303 u46 46),(R u1 Z18 1)⟩,⟨Z742,(R Z4554 u106 106),Z742,Z742⟩,⟨Z1499,(R Z5207 u127 127),Z1499,Z1499⟩,⟨(R u112 Z2376 112),Z6318,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R Z7586 u52 52),(R u65 Z207 65)⟩,⟨(R u91 Z961 91),(R (R Z4758 u78 78) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1720,Z5385,Z1720,Z1720⟩,⟨Z2696,Z6721,Z2696,Z2696⟩⟩,⟨⟨Z384,Z4050,Z384,Z384⟩,⟨Z1125,(R (R Z4882 u78 78) u127 127),Z1125,Z1125⟩,⟨(R u117 Z1913 117),(R Z5686 u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z6859 u46 46),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z599,Z4222,Z599,Z599⟩,⟨Z1302,(R Z5016 u106 106),Z1302,Z1302⟩,⟨(R u57 Z2086 57),(R Z6016 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3341,Z7074,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3642,(R Z7366 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z784 u32 32) u48 48),(R Z4607 u120 120),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5257 u127 127),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u112 Z2493 112),Z6426,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨Z254,Z3862,(R Z7810 u52 52),Z254⟩,⟨(R u68 Z1012 68),(R (R Z4780 u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1782,Z5527,Z1782,Z1782⟩,⟨(R u53 Z2735 53),(R Z6746 u52 52),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z447,Z4080,Z447,Z447⟩,⟨Z1163,(R Z4917 u120 120),Z1163,Z1163⟩,⟨Z1962,(R Z5731 u127 127),Z1962,Z1962⟩,⟨(R u121 Z2934 121),Z6906,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z644,(R Z4309 u127 127),Z644,Z644⟩,⟨Z1338,(R Z5050 u127 127),Z1338,Z1338⟩,⟨Z2151,(R Z6094 u52 52),Z2151,Z2151⟩,⟨Z3413,Z7112,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3710,(R Z7430 u46 46),(R u4 Z145 4)⟩,⟨Z869,Z4673,Z869,Z869⟩,⟨Z1593,(R Z5281 u120 120),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6536,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z316,Z3954,Z316,Z316⟩,⟨(R u117 Z1059 117),(R Z4818 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1817,Z5551,Z1817,Z1817⟩,⟨(R u117 Z2752 117),Z6780,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z518 u27 27),Z4103,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1198,(R Z4942 u106 106),Z1198,Z1198⟩,⟨Z1984,(R (R Z5778 u106 106) u127 127),Z1984,Z1984⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6937,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z669,(R Z4418 u127 127),Z669,Z669⟩,⟨(R u91 Z1389 91),(R Z5111 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2219,Z6170,Z2219,Z2219⟩,⟨Z3471,(R Z7148 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3757,(R Z7457 u46 46),(R u68 Z167 68)⟩,⟨Z914,(R Z4734 u78 78),Z914,Z914⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5335,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2610,(R Z6622 u52 52),Z2610,Z2610⟩⟩,⟨⟨(R u4 Z345 4),(R Z4006 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1100,(R (R Z4855 u78 78) u120 120),Z1100,Z1100⟩,⟨(R u68 Z1863 68),Z5654,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,(R Z6825 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z560 4),Z4158,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1256 u27 27),(R Z4992 u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2029 u111 111),(R Z5828 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7049 u46 46),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z716,(R Z4514 u106 106),Z716,Z716⟩,⟨Z1453,Z5160,Z1453,Z1453⟩,⟨(R Z2264 u48 48),Z6254,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3534,(R Z7198 u46 46),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,Z7321,(R u65 Z23 65)⟩,⟨Z752,(R (R Z4574 u106 106) u120 120),Z752,Z752⟩,⟨(R u62 Z1507 62),Z5226,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u47 Z2414 47),(R Z6334 u46 46),(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R Z7648 u46 46),(R u65 Z214 65)⟩,⟨(R u4 Z976 4),(R Z4763 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1734,Z5392,Z1734,Z1734⟩,⟨(R Z2716 u124 124),(R Z6727 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4055,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,(R (R Z4894 u78 78) u120 120),Z1129,Z1129⟩,⟨Z1924,(R Z5708 u106 106),Z1924,Z1924⟩,⟨(R (R Z2885 u52 52) u64 64),Z6885,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z608,(R Z4249 u127 127),Z608,Z608⟩,⟨(R Z1313 u58 58),Z5023,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u57 Z2095 57),Z6038,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,(R Z7080 u52 52),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,(R Z7388 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u112 (R u96 Z803 96) 112),(R Z4619 u127 127),(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨Z1569,Z5262,Z1569,Z1569⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6453,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R Z275 u78 78),Z3874,(R Z7823 u46 46),(R Z275 u78 78)⟩,⟨Z1018,(R Z4788 u78 78),Z1018,Z1018⟩,⟨Z1791,Z5533,Z1791,Z1791⟩,⟨(R u117 Z2739 117),Z6755,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z462,Z4086,Z462,Z462⟩,⟨Z1175,Z4925,Z1175,Z1175⟩,⟨Z1967,(R Z5746 u127 127),Z1967,Z1967⟩,⟨(R u121 Z2938 121),Z6912,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z648 u78 78),Z4378,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u91 Z1370 91),Z5068,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2189,Z6121,Z2189,Z2189⟩,⟨Z3422,(R Z7124 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3725,Z7439,(R u4 Z154 4)⟩,⟨Z885,(R Z4690 u127 127),Z885,Z885⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5288 u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6546,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩⟩,⟨⟨Z323,(R Z3977 u78 78),Z323,Z323⟩,⟨(R u117 Z1067 117),(R Z4838 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1827 4),(R Z5558 u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),Z6784,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4108 u120 120),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1210 96),(R Z4948 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2000,Z5791,Z2000,Z2000⟩,⟨(R u57 Z3013 57),(R Z6942 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4474 u106 106),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u91 Z1393 91),(R Z5134 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨Z3489,Z7173,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3778,(R Z7470 u46 46),(R u68 Z171 68)⟩,⟨Z924,(R Z4740 u78 78),Z924,Z924⟩,⟨(R u1 Z1663 1),Z5354,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),(R Z6646 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4014 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1107,(R (R Z4862 u78 78) u106 106),Z1107,Z1107⟩,⟨(R u53 Z1874 53),(R Z5663 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2810 53),(R Z6835 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4187 u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1271 121),(R Z4998 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2040,(R Z5856 u127 127),Z2040,Z2040⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z7057,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u47 Z720 47),Z4520,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R Z1469 u61 61),(R Z5168 u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2295,(R Z6278 u46 46),Z2295,Z2295⟩,⟨Z3550,(R Z7261 u46 46),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,Z7295,(R u1 Z9 1)⟩,⟨(R u47 Z725 47),Z4534,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1476,(R (R Z5189 u120 120) u127 127),Z1476,Z1476⟩,⟨Z2328,Z6298,Z2328,Z2328⟩⟩,⟨⟨(R u1 Z176 1),Z3786,(R (R Z7484 u46 46) u52 52),(R u1 Z176 1)⟩,⟨(R Z943 u27 27),(R Z4746 u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u65 Z1698 65),Z5368,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z6682 u52 52),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z367 68),(R Z4029 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1116,(R Z4870 u78 78),Z1116,Z1116⟩,⟨(R u53 Z1891 53),Z5672,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2821 53),(R Z6844 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4213 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1280 121),Z5006,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2060,Z5970,Z2060,Z2060⟩,⟨Z3319,(R Z7064 u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z7353,(R u65 Z30 65)⟩,⟨(R Z757 u111 111),Z4590,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u62 Z1518 62),(R Z5234 u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u47 Z2419 47),Z6361,(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨Z230,Z3839,Z7743,Z230⟩,⟨(R Z992 u52 52),(R Z4772 u78 78),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z1760 u106 106),(R Z5411 u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2724 53),Z6737,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4066,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1146,Z4909,Z1146,Z1146⟩,⟨(R Z1945 u46 46),Z5717,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2927 57),Z6891,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z622,Z4270,Z622,Z622⟩,⟨Z1327,Z5031,Z1327,Z1327⟩,⟨(R u121 Z2125 121),Z6054,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R Z7091 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,(R Z7407 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u1 Z823 1),Z4630,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1581 96),(R Z5271 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2507,(R Z6480 u46 46),Z2507,Z2507⟩⟩,⟨⟨Z281,Z3879,Z281,Z281⟩,⟨(R u53 Z1033 53),(R Z4794 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1803,(R Z5541 u127 127),Z1803,Z1803⟩,⟨(R u117 Z2744 117),Z6768,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4091,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1180,Z4931,Z1180,Z1180⟩,⟨Z1973,(R (R Z5760 u106 106) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2943 121),Z6923,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z655,Z4387,Z655,Z655⟩,⟨(R u91 Z1377 91),Z5079,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u47 Z2195 47),Z6132,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z3430,(R Z7133 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,Z7447,(R u68 Z160 68)⟩,⟨Z897,(R Z4707 u127 127),Z897,Z897⟩,⟨(R u96 Z1644 96),(R Z5303 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2600,(R Z6561 u52 52),Z2600,Z2600⟩⟩,⟨⟨Z332,(R Z3986 u78 78),Z332,Z332⟩,⟨Z1079,(R (R Z4845 u78 78) u120 120),Z1079,Z1079⟩,⟨(R u68 Z1851 68),Z5572,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6791 u52 52),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z541,Z4122,Z541,Z541⟩,⟨(R Z1231 u120 120),Z4970,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2016,(R Z5806 u127 127),Z2016,Z2016⟩,⟨(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64),Z6992,(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64),(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64)⟩⟩,⟨⟨(R u47 Z709 47),Z4492,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5147 u127 127),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2241 u111 111),(R Z6220 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3501,Z7189,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,Z7299,(R u1 Z13 1)⟩,⟨Z736,(R Z4550 u127 127),Z736,Z736⟩,⟨Z1496,Z5200,Z1496,Z1496⟩,⟨(R Z2345 u111 111),Z6310,(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨(R u1 Z193 1),Z3803,(R Z7520 u52 52),(R u1 Z193 1)⟩,⟨(R u91 Z954 91),(R Z4754 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1712,(R (R Z5378 u106 106) u120 120),Z1712,Z1712⟩,⟨Z2663,Z6718,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4046 u78 78) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1122,(R Z4877 u78 78),Z1122,Z1122⟩,⟨(R u117 Z1907 117),(R Z5679 u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2848 117),Z6851,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4218,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1291,(R Z5012 u106 106),Z1291,Z1291⟩,⟨(R u112 Z2071 112),Z6002,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3331,Z7071,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R Z7360 u52 52),(R u65 Z34 65)⟩,⟨(R (R Z781 u32 32) u48 48),Z4604,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u96 Z1528 96),Z5252,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R u47 Z2423 47) u48 48),(R Z6394 u52 52),(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩⟩,⟨⟨Z249,Z3859,Z7797,Z249⟩,⟨(R u68 Z1006 68),(R Z4776 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,Z5523,Z1765,Z1765⟩,⟨(R u53 Z2729 53),Z6742,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4077,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1160,Z4913,Z1160,Z1160⟩,⟨Z1954,(R Z5724 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2931 121),Z6901,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z639,Z4293,Z639,Z639⟩,⟨Z1335,(R Z5043 u120 120),Z1335,Z1335⟩,⟨Z2138,Z6082,Z2138,Z2138⟩,⟨Z3388,Z7107,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3694,Z7424,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z849 65),(R Z4646 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1587 96),Z5277,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6514,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z306,Z3883,Z306,Z306⟩,⟨(R u117 Z1053 117),(R Z4815 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1814,(R Z5546 u106 106),Z1814,Z1814⟩,⟨(R u117 Z2749 117),Z6774,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z514 u27 27),Z4100,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1189,Z4938,Z1189,Z1189⟩,⟨Z1977,(R (R Z5767 u106 106) u127 127),Z1977,Z1977⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6934,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z663,(R Z4406 u120 120),Z663,Z663⟩,⟨(R u91 Z1386 91),Z5104,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u47 Z2207 47),(R Z6154 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3458,Z7140,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3750,Z7453,(R u68 Z164 68)⟩,⟨Z908,(R (R Z4719 u120 120) u127 127),Z908,Z908⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5330 u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2607,(R Z6588 u46 46),Z2607,Z2607⟩⟩,⟨⟨(R u4 Z339 4),(R Z3994 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1090,(R Z4851 u78 78),Z1090,Z1090⟩,⟨(R u68 Z1859 68),(R Z5580 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),Z6819,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4146,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1245 57),(R Z4975 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2026,Z5823,Z2026,Z2026⟩,⟨(R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64),Z7043,(R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64),(R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64)⟩⟩,⟨⟨Z713,(R Z4509 u127 127),Z713,Z713⟩,⟨Z1447,(R (R Z5156 u106 106) u127 127),Z1447,Z1447⟩,⟨(R u60 Z2252 60),Z6246,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3509,Z7193,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7305 u52 52),(R u65 Z20 65)⟩,⟨Z743,(R Z4558 u106 106),Z743,Z743⟩,⟨Z1500,Z5223,Z1500,Z1500⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6322,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z208 65),Z3827,Z7637,(R u65 Z208 65)⟩,⟨Z966,(R Z4759 u78 78),Z966,Z966⟩,⟨Z1724,(R Z5386 u120 120),Z1724,Z1724⟩,⟨(R (R Z2713 u120 120) u124 124),Z6722,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,⟨Z1126,(R Z4889 u78 78),Z1126,Z1126⟩,⟨(R u117 Z1914 117),(R Z5698 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z6870 u46 46),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z602,Z4230,Z602,Z602⟩,⟨Z1305,(R (R Z5017 u106 106) u120 120),Z1305,Z1305⟩,⟨(R u57 Z2089 57),(R Z6022 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,Z7076,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3645,(R Z7373 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z790 96),(R Z4608 u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1553,(R Z5258 u106 106),Z1553,Z1553⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z6434 u46 46),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩⟩,⟨⟨Z257,Z3866,(R (R Z7813 u46 46) u52 52),Z257⟩,⟨(R u68 Z1013 68),(R (R Z4783 u78 78) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1787,(R Z5528 u120 120),Z1787,Z1787⟩,⟨(R (R u53 Z2736 53) u61 61),Z6748,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z452,(R Z4082 u106 106),Z452,Z452⟩,⟨Z1167,(R Z4920 u127 127),Z1167,Z1167⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨(R u121 Z2935 121),Z6907,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z645,(R Z4310 u127 127),Z645,Z645⟩,⟨Z1339,(R (R Z5053 u120 120) u127 127),Z1339,Z1339⟩,⟨(R (R Z2157 u46 46) u58 58),Z6106,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3417,(R Z7116 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3713,(R Z7432 u52 52),(R u4 Z149 4)⟩,⟨Z875,Z4674,Z875,Z875⟩,⟨(R u91 Z1596 91),(R Z5284 u127 127),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6537,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z317,(R Z3973 u78 78),Z317,Z317⟩,⟨(R u117 Z1062 117),(R Z4820 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1818,Z5553,Z1818,Z1818⟩,⟨Z2753,Z6781,Z2753,Z2753⟩⟩,⟨⟨(R Z519 u27 27),(R Z4105 u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1203 u32 32),Z4943,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 Z1986 47),(R (R Z5779 u106 106) u120 120),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6939,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4419 u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u91 Z1390 91),(R Z5114 u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2223,Z6174,Z2223,Z2223⟩,⟨Z3472,Z7152,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,(R Z7459 u52 52),(R u68 Z168 68)⟩,⟨Z915,(R Z4735 u78 78),Z915,Z915⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5336 u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2611,Z6630,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z346 4),(R Z4008 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1101,(R (R Z4858 u78 78) u127 127),Z1101,Z1101⟩,⟨(R u68 Z1864 68),Z5655,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),(R Z6827 u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4169,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4993,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2030,(R Z5831 u127 127),Z2030,Z2030⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7051 u52 52),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z717,Z4517,Z717,Z717⟩,⟨Z1458,(R Z5161 u120 120),Z1458,Z1458⟩,⟨(R u112 Z2273 112),Z6256,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3540,(R Z7200 u52 52),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3608,(R Z7328 u46 46),(R u65 Z24 65)⟩,⟨(R Z753 u111 111),(R (R Z4585 u106 106) u127 127),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1508,Z5227,Z1508,Z1508⟩,⟨(R u47 Z2415 47),(R Z6336 u46 46),(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨(R u65 Z218 65),Z3832,(R Z7693 u46 46),(R u65 Z218 65)⟩,⟨(R u4 Z978 4),(R (R Z4764 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1735,(R Z5393 u120 120),Z1735,Z1735⟩,⟨(R (R Z2717 u120 120) u124 124),Z6732,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4056,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1130,(R (R Z4897 u78 78) u127 127),Z1130,Z1130⟩,⟨Z1925,(R Z5709 u106 106),Z1925,Z1925⟩,⟨(R u57 Z2920 57),Z6886,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z609,(R Z4250 u127 127),Z609,Z609⟩,⟨Z1320,Z5024,Z1320,Z1320⟩,⟨(R u57 Z2100 57),Z6040,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3357,Z7083,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3674,(R (R Z7393 u46 46) u52 52),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u112 (R u96 Z804 96) 112),(R Z4620 u127 127),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1573,(R Z5264 u120 120),Z1573,Z1573⟩,⟨(R u112 Z2498 112),Z6454,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R Z276 u78 78),Z3875,(R (R Z7828 u46 46) u52 52),(R Z276 u78 78)⟩,⟨Z1023,(R (R Z4789 u78 78) u106 106),Z1023,Z1023⟩,⟨Z1796,Z5534,Z1796,Z1796⟩,⟨(R u117 Z2740 117),(R Z6760 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z464,Z4087,Z464,Z464⟩,⟨Z1176,Z4926,Z1176,Z1176⟩,⟨Z1968,(R (R Z5749 u120 120) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2939 121),(R Z6913 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4381 u106 106),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u91 Z1372 91),(R Z5069 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u47 Z2190 47),Z6122,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨Z3424,Z7128,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3726,(R Z7440 u46 46),(R u4 Z155 4)⟩,⟨Z887,(R Z4692 u127 127),Z887,Z887⟩,⟨(R u96 Z1640 96),(R Z5291 u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2585 u58 58),Z6549,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z327,(R Z3978 u78 78),Z327,Z327⟩,⟨(R u117 Z1069 117),(R (R Z4839 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),Z5560,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),Z6785,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4117 u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u96 Z1213 96),(R Z4951 u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2004,(R Z5792 u120 120),Z2004,Z2004⟩,⟨(R u121 Z3039 121),(R Z6944 u52 52),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z705,(R Z4475 u106 106),Z705,Z705⟩,⟨Z1394,(R Z5137 u127 127),Z1394,Z1394⟩,⟨(R Z2236 u111 111),Z6206,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3493,Z7178,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3780,(R Z7475 u46 46),(R u68 Z172 68)⟩,⟨(R Z938 u27 27),(R (R Z4741 u78 78) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u1 Z1666 1),(R Z5359 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2639,Z6654,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z353 4),(R Z4015 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1110,(R (R Z4863 u78 78) u106 106),Z1110,Z1110⟩,⟨(R u53 Z1879 53),(R Z5666 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),Z6839,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4190,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5001 u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2042,(R (R Z5859 u120 120) u127 127),Z2042,Z2042⟩,⟨(R u47 Z3230 47),Z7058,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R u47 Z721 47),Z4522,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R Z1470 u61 61),(R Z5171 u127 127),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u47 Z2306 47),(R Z6280 u46 46),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3553,(R Z7270 u52 52),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34509 ok34509)
