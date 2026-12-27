import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s34472 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178773) (lf 6936768483318561112078) (lf 286725)) (node (lf 158331889188880) (lf 1015815) (lf 158331889188880) (lf 158331889188880)) (node (lf 1423205656064114732) (lf 1080959576402952238) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 13134604257418382426180) (lf 9371972927815693402198) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1253521) (lf 3342663) (lf 8191291199919214952470) (lf 1253521)) (node (lf 12416524455) (lf 1144046255204073479) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 117653516156982) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056363) (lf 140754333892628) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 3424633) (lf 7674638259462424887334) (lf 14026940559)) (node (lf 105015240155279) (lf 139648580960332) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226540187664) (lf 1144016568389894202) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 111830139851395718072385586) (lf 846767996055027750) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 1144013269854748677) (lf 1153030369411907652) (lf 14563877013)) (node (lf 103915996881045) (lf 94564040409132) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601495359512) (lf 139654083887216) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17249018041) (lf 1022431477776384068) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1204359) (lf 3178785) (lf 8191327224318187470862) (lf 1204359)) (node (lf 11476983971) (lf 136348502523980) (lf 11476983971) (lf 11476983971)) (node (lf 105015844126878) (lf 113261777895476) (lf 105015844126878) (lf 105015844126878)) (node (lf 15503777959) (lf 138001326563388) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403045515) (lf 3490133) (lf 8191291202118238208026) (lf 10403045515)) (node (lf 3959775243) (lf 963865988372807726) (lf 3959775243) (lf 3959775243)) (node (lf 1712329) (lf 131948912214070) (lf 1712329) (lf 1712329)) (node (lf 15906676909) (lf 140754333909014) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 3473791) (lf 7305739412282139934768) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 117658348109910) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117661905731730) (lf 737356) (lf 117661905731730) (lf 117661905731730)) (node (lf 9224480056518695862450) (lf 1130506872374657072) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 837756402512576650) (lf 125353386082358) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730989123407855638) (lf 837765192095285294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388194831515674) (lf 1117010363385823308) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436585663037500) (lf 140752723837016) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1220741) (lf 3457327) (lf 7231916391796985692180) (lf 1220741)) (node (lf 125906229436579) (lf 9060434004) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 1026919677798547508) (lf 1613893) (lf 1613893)) (node (lf 16712081609) (lf 1022435872064864268) (lf 16712081609) (lf 16712081609))) (node (node (lf 43433863553039) (lf 3318163) (lf 1153022670414479392) (lf 43433863553039)) (node (lf 90673421238057828838834188) (lf 125354929586230) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 1117019159478976566) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 828750299010629664) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268876947) (lf 10604306556) (lf 1153043562209460272) (lf 10268876947)) (node (lf 3691421747) (lf 131951999549552) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907479) (lf 14362001492) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523817079) (lf 1022424879901212728) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220749) (lf 1026922978548154426) (lf 1220749) (lf 1220749)) (node (lf 136901614280857) (lf 9150422825756193669166) (lf 136901614280857) (lf 136901614280857)) (node (lf 140202699579551) (lf 113258019848270) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 7674566187574735667212) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 204817) (lf 3522875) (lf 1153009475603660822) (lf 204817)) (node (lf 96218610196643) (lf 126452897726554) (lf 96218610196643) (lf 96218610196643)) (node (lf 47834058006599) (lf 1080966172666970166) (lf 47834058006599) (lf 47834058006599)) (node (lf 811083) (lf 140754333843470) (lf 811083) (lf 811083))) (node (node (lf 7600842271574581174406) (lf 3506539) (lf 8191102056431446442020) (lf 7600842271574581174406)) (node (lf 8707709976289488437388) (lf 14362591318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858267791) (lf 927843783054819386) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177905) (lf 1022408385884373028) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253401) (lf 11678048302) (lf 1153029269363392572) (lf 1253401)) (node (lf 33538930286613) (lf 102266124582956) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 15435874394) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 1022431477239513148) (lf 2039929) (lf 2039929))) (node (node (lf 105014031999119) (lf 14362386518) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558541550600218) (lf 927837186387722286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1712289) (lf 1144031961552699476) (lf 1712289) (lf 1712289)) (node (lf 3178761) (lf 1153029266142167052) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 8191183109130111352846) (lf 155659)) (node (lf 10805829785) (lf 17046683655) (lf 10805829785) (lf 10805829785)) (node (lf 12685058221) (lf 963869282075590708) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 125352647884890) (lf 15906676901) (lf 15906676901))) (node (node (lf 1646745) (lf 3490125) (lf 1153009475872096282) (lf 1646745)) (node (lf 1384613) (lf 139646433460231) (lf 1384613) (lf 1384613)) (node (lf 5973286983) (lf 131948912148534) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 792716004433461270) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879587985) (lf 3219847) (lf 7231952430489609371686) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 1026933975342153806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448465) (lf 963872583160873018) (lf 14027448465) (lf 14027448465)) (node (lf 2007251) (lf 1022424878693253158) (lf 2007251) (lf 2007251))) (node (node (lf 7969822190145161576596) (lf 102263507337270) (lf 1153035867104346182) (lf 7969822190145161576596)) (node (lf 9002857885867424759956) (lf 1144008871808434220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 113255335444556) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 140754334285892) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335435) (lf 3326241) (lf 6789077440436839301140) (lf 1335435)) (node (lf 29140078338083) (lf 139646433067015) (lf 29140078338083) (lf 29140078338083)) (node (lf 1144019321196232862) (lf 125356405981236) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16175128805) (lf 1022405085738827788) (lf 16175128805) (lf 16175128805))) (node (node (lf 13624369291) (lf 3211609) (lf 6789149504627947126816) (lf 13624369291)) (node (lf 11745452195) (lf 1116988375703683118) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 1026938369496236086) (lf 6107537483) (lf 6107537483)) (node (lf 7584211023) (lf 846761398985261082) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 8925921287) (lf 7010609521500759752752) (lf 10403111059)) (node (lf 132503030849709) (lf 117658348388438) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 16643981388) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131093) (lf 1022431476434206768) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094669) (lf 9060712502) (lf 10403094669) (lf 10403094669)) (node (lf 1515577) (lf 963865983540707374) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 1035953265466703948) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529086) (lf 5903597691702104670220) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 122887) (lf 3424565) (lf 1153022669609173012) (lf 122887)) (node (lf 8412526037914533249156) (lf 8926494804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505183301) (lf 98964368687156) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080990369708572840) (lf 1130485979371716622) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 9961593105863934074886) (lf 3391845) (lf 1153025968949411872) (lf 9961593105863934074886)) (node (lf 103915728511141) (lf 139648580960310) (lf 103915728511141) (lf 103915728511141)) (node (lf 61029271347279) (lf 1144050653250650166) (lf 61029271347279) (lf 61029271347279)) (node (lf 17114718383) (lf 855771896774901792) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 11543814188) (lf 1153029269094957112) (lf 1237015)) (node (lf 3691405331) (lf 139648580960380) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 16107044948) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 1022439173552586808) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357615255) (lf 1144016568389681157) (lf 88521357615255) (lf 88521357615255)) (node (lf 1116994424494424216) (lf 117659421818926) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1827025) (lf 963883578277150798) (lf 1827025) (lf 1827025)) (node (lf 17249018097) (lf 7674593209172499939340) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 598041) (lf 3547567) (lf 6789194535126662774806) (lf 598041)) (node (lf 1035920284480454790) (lf 9060712538) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 13825065014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 792714904921833492) (lf 1958125) (lf 1958125))) (node (node (lf 2214731791) (lf 3441009) (lf 7674638258362913259556) (lf 2214731791)) (node (lf 26941189316623) (lf 16107421808) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 1026922976333365306) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16174948529) (lf 1022420480512458788) (lf 16174948529) (lf 16174948529))) (node (node (lf 5972893719) (lf 1116988374025961518) (lf 1153035866433257532) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 11543347244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 17046683738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466033208) (lf 1022439173821022268) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7010483411371519295630) (lf 1106010) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399648939) (lf 9371873826633658515502) (lf 103916399648939) (lf 103916399648939)) (node (lf 17248690337) (lf 139646433181780) (lf 17248690337) (lf 17248690337)) (node (lf 3293449) (lf 7674512145478718750734) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3227927) (lf 1153025967741452302) (lf 548883)) (node (lf 1335331) (lf 8926167116) (lf 1335331) (lf 1335331)) (node (lf 69823216705591) (lf 1144013269854765108) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074083391570215076) (lf 139646433460314) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1006739467) (lf 3178833) (lf 1153022670011826202) (lf 1006739467)) (node (lf 1400875) (lf 94568603877420) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 113255738097718) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 1022420479572934678) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 3441021) (lf 1153025969352065062) (lf 1204243)) (node (lf 1450033) (lf 1144027565653999694) (lf 1450033) (lf 1450033)) (node (lf 1080978823360086160) (lf 1116994970223067194) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023635) (lf 1022435873809694758) (lf 2023635) (lf 2023635))) (node (node (lf 1270046982567772170) (lf 1105974) (lf 8191327260602071187536) (lf 1270046982567772170)) (node (lf 34638441930803) (lf 9371873825534146887724) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711884953) (lf 1144027563506122828) (lf 16711884953) (lf 16711884953)) (node (lf 1007675) (lf 140752723689542) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597603) (lf 3309861) (lf 7969714097152671875092) (lf 1597603)) (node (lf 55528894308389) (lf 113258758094926) (lf 55528894308389) (lf 55528894308389)) (node (lf 97322144410151951708749891) (lf 12080611380) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16175128745) (lf 828739303894351884) (lf 16175128745) (lf 16175128745))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 6936768493214165762080) (lf 9887652990688889487364)) (node (lf 12550758539) (lf 98966650437684) (lf 12550758539) (lf 12550758539)) (node (lf 113263322349706) (lf 1144031961552699446) (lf 113263322349706) (lf 113263322349706)) (node (lf 7449927727) (lf 1022431474957811738) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 10604306508) (lf 7969840213335401267248) (lf 14161240211)) (node (lf 132503030833297) (lf 136350046027866) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 117661569302606) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1130525564072607792) (lf 8389566517) (lf 8389566517))) (node (node (lf 1548443) (lf 102263507484730) (lf 1548443) (lf 1548443)) (node (lf 66524279136297) (lf 1116988373153005614) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967038159) (lf 1144046255204073548) (lf 14967038159) (lf 14967038159)) (node (lf 141304358953151) (lf 1152999579327774732) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1171591) (lf 3178809) (lf 8191210134026410508308) (lf 1171591)) (node (lf 30239724216359) (lf 117656804606038) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 9371972909123995729972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909421) (lf 846754801915494414) (lf 909421) (lf 909421))) (node (node (lf 113811198713999) (lf 3359079) (lf 7674737335355692335136) (lf 113811198713999)) (node (lf 130304007577741) (lf 963872585442574394) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465414) (lf 117660227125306) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657386792662171696) (lf 1022431475360464928) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 87421443301523) (lf 1026915281966759980) (lf 8191291218610912624696) (lf 87421443301523)) (node (lf 12550824099) (lf 810742496027377708) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 14362034262) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 140754334187576) (lf 7986798647) (lf 7986798647))) (node (node (lf 105014166282391) (lf 1089612) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638710399027) (lf 131953073193006) (lf 34638710399027) (lf 34638710399027)) (node (lf 14967054497) (lf 1026933973060452430) (lf 14967054497) (lf 14967054497)) (node (lf 3227907) (lf 8191147079233580695564) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1187975) (lf 3227973) (lf 6936804516513626652694) (lf 1187975)) (node (lf 2751782949) (lf 125353386279012) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 15301640246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941675) (lf 1022420479438716948) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 3391859) (lf 7674692301558441803812) (lf 3288473613)) (node (lf 34637770711055) (lf 113260301500492) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 927843783457488954) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958547) (lf 1022431475628900388) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 12080021509) (lf 1153029269497610302) (lf 3825475609)) (node (lf 101716973740197) (lf 11543461932) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603545) (lf 15301836900) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130777) (lf 140754334220348) (lf 16712130777) (lf 16712130777))) (node (node (lf 8191210140627843072142) (lf 15435874311) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227824150619963546) (lf 1144009971320127534) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 1144040757645852756) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 1153006176531857422) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1153029266276384782) (lf 1204357)) (node (lf 3422904355) (lf 9060433996) (lf 3422904355) (lf 3422904355)) (node (lf 105015911243935) (lf 7896044232040197341236) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563297027211302) (lf 1144040757646032998) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9597722763) (lf 3342673) (lf 7674701303260138422298) (lf 9597722763)) (node (lf 3020251147) (lf 11678236718) (lf 3020251147) (lf 3020251147)) (node (lf 14027399365) (lf 113258019799094) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 1022431474689376278) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570207763) (lf 3359103) (lf 1153035864956862502) (lf 5570207763)) (node (lf 62125695672361) (lf 131951999451220) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 1144016568390221882) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 828759095103651888) (lf 2056371) (lf 2056371))) (node (node (lf 12550627475) (lf 117656804573238) (lf 12550627475) (lf 12550627475)) (node (lf 31339772698647) (lf 9371909854331165917228) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033349713947) (lf 131948912214092) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675347516) (lf 140752723771472) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 172037) (lf 3309863) (lf 6789149498030877360148) (lf 172037)) (node (lf 88255274414891845003001860) (lf 113258758373454) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 1144013269854945332) (lf 13624729795) (lf 13624729795)) (node (lf 16175112393) (lf 1022424876948422668) (lf 16175112393) (lf 16175112393))) (node (node (lf 11610988683) (lf 3490139) (lf 8191147090228696973344) (lf 11610988683)) (node (lf 26941055082509) (lf 113260301500470) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 1035953265466703926) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 1022407286104293408) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836929063844724740) (lf 10604306522) (lf 1153029268558086192) (lf 10182836929063844724740)) (node (lf 1080961229026328720) (lf 125354929782884) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775720983) (lf 131955220676686) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114405) (lf 140754334122032) (lf 16712114405) (lf 16712114405))) (node (node (lf 12684894349) (lf 102263507550266) (lf 12684894349) (lf 12684894349)) (node (lf 94300641405253634983526424) (lf 837765193840148526) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14966972575) (lf 113255738146894) (lf 14966972575) (lf 14966972575)) (node (lf 9445881521099734106334) (lf 7674512144379207122956) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 204807) (lf 3359035) (lf 7231817313704694988822) (lf 204807)) (node (lf 88858040197222780681601030) (lf 1117010364392734806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026930679425286276) (lf 927843783054671926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909411) (lf 1130512367651176462) (lf 909411) (lf 909411))) (node (node (lf 113811198828687) (lf 3359083) (lf 1153043561135718432) (lf 113811198828687)) (node (lf 8707709976289488486564) (lf 1144016570537721914) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945547) (lf 131953878499386) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175194321) (lf 1022439171941974048) (lf 16175194321) (lf 16175194321))) (node (node (lf 711652314142883974) (lf 95666437537838) (lf 7231979464182001549372) (lf 711652314142883974)) (node (lf 33538930286643) (lf 94563637575724) (lf 33538930286643) (lf 33538930286643)) (node (lf 118211661586583) (lf 136353804124246) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 1022424880169648188) (lf 16712130775) (lf 16712130775))) (node (node (lf 105014032031895) (lf 688133) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576115739) (lf 95663149383726) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777873) (lf 1144027563506499662) (lf 1777873) (lf 1777873)) (node (lf 3416479) (lf 7010609501709550452748) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187973) (lf 3162439) (lf 1153024868766679062) (lf 1187973)) (node (lf 3825541157) (lf 126452897906790) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 1015862) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958059) (lf 1022431474555158548) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 3539315) (lf 1153029267752779812) (lf 5436219409)) (node (lf 91277957943849737030778894) (lf 125354929586252) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 927843786141843514) (lf 62127843434513) (lf 62127843434513)) (node (lf 974899) (lf 140754334023716) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 927840488345157684) (lf 1153040264614051902) (lf 10805780631)) (node (lf 103916265447573) (lf 136350985551916) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900403601495457864) (lf 15436054630) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16712114393) (lf 1022435875420307518) (lf 16712114393) (lf 16712114393))) (node (node (lf 158331889188880) (lf 16644087928) (lf 158331889188880) (lf 158331889188880)) (node (lf 33539064504365) (lf 1035923578652672046) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 1026938369496268886) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 1153009475066789902) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90119) (lf 3195157) (lf 1153018271159943182) (lf 90119)) (node (lf 10805829785) (lf 1106044) (lf 10805829785) (lf 10805829785)) (node (lf 103916399665325) (lf 12080037940) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134604257418382426148) (lf 8855473100950141190230) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1384593) (lf 3375437) (lf 1153035863883120662) (lf 1384593)) (node (lf 1384615) (lf 136348502556792) (lf 1384615) (lf 1384615)) (node (lf 1646665) (lf 6040420406) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 1022405086409916438) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 3449251) (lf 1153018272770555942) (lf 10805715085)) (node (lf 131403519221903) (lf 113260301549646) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226405969936) (lf 963872580879171642) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023669) (lf 1022420480646676518) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 1144013270325116980) (lf 8191291225207982391364) (lf 12416458905)) (node (lf 134702322458773) (lf 1026915279751970860) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691900403601361141784) (lf 16644014200) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 141303956054201) (lf 1022435875822960708) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1335431) (lf 3211553) (lf 1153040261392826382) (lf 1335431)) (node (lf 12013854883) (lf 8926494796) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044462) (lf 12080283700) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407143297191) (lf 124807724097604) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3424599) (lf 1153035864151556122) (lf 11476787339)) (node (lf 11745468587) (lf 95668115554350) (lf 11745468587) (lf 11745468587)) (node (lf 1777865) (lf 136347495596086) (lf 1777865) (lf 1777865)) (node (lf 1957999) (lf 1022405086678351898) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3506559) (lf 7674674293757002055728) (lf 10403094675)) (node (lf 11216124826914660876304) (lf 1026938373388664918) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369477) (lf 15301640268) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 1022424879364341808) (lf 2007157) (lf 2007157))) (node (node (lf 10805797013) (lf 131950321729590) (lf 10805797013) (lf 10805797013)) (node (lf 93696104703966975552176150) (lf 11677384750) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825607806998102042) (lf 1144031961552699468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089087) (lf 140754334449752) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3211569) (lf 7674638249566820237332) (lf 1351813)) (node (lf 125906229502117) (lf 125353251864660) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128323) (lf 1035926877187506228) (lf 46734412128323) (lf 46734412128323)) (node (lf 16712081577) (lf 1022439170599796748) (lf 16712081577) (lf 16712081577))) (node (node (lf 9961448974183116652550) (lf 3342687) (lf 7674692299359418548256) (lf 9961448974183116652550)) (node (lf 97318390292645) (lf 126454441230390) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523139599) (lf 126452159529014) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911055) (lf 1022418281220735008) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147925139) (lf 139648581017726) (lf 7010609525898806263864) (lf 12147925139)) (node (lf 3959857203) (lf 1144046257351671920) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 737364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 1130512370469748792) (lf 8121147495) (lf 8121147495))) (node (node (lf 1548437) (lf 1080966174076698682) (lf 1548437) (lf 1548437)) (node (lf 101716906541208) (lf 11677564974) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202699514015) (lf 1144027563506171982) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304358969585) (lf 1153009474932572172) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 335889) (lf 3195197) (lf 6125057705276382412822) (lf 335889)) (node (lf 127005338427555) (lf 131950321729626) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630151028807) (lf 1116994970222805046) (lf 56630151028807) (lf 56630151028807)) (node (lf 811051) (lf 1022405086275698708) (lf 811051) (lf 811051))) (node (node (lf 7600842271574514024582) (lf 3285391) (lf 1153012775078117412) (lf 7600842271574514024582)) (node (lf 1433647) (lf 1294426) (lf 1433647) (lf 1433647)) (node (lf 122609573945487) (lf 102260219150394) (lf 122609573945487) (lf 122609573945487)) (node (lf 132507057660081) (lf 1022413883442593828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910037) (lf 927837189810274350) (lf 7674737350748855124028) (lf 1677910037)) (node (lf 31339638464533) (lf 837764093791649836) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 16107044954) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440164409) (lf 972880880249536572) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 122606218043535) (lf 14362402902) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124557991190806554) (lf 927837186790375470) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2105505) (lf 131948912263252) (lf 2105505) (lf 2105505)) (node (lf 3211529) (lf 1153030365653811212) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3326229) (lf 1153022669206519822) (lf 286731)) (node (lf 10805829777) (lf 17046757502) (lf 10805829777) (lf 10805829777)) (node (lf 103916332548268) (lf 98962086740020) (lf 103916332548268) (lf 103916332548268)) (node (lf 16443547845) (lf 126452159529050) (lf 16443547845) (lf 16443547845))) (node (node (lf 1646761) (lf 3408207) (lf 6936768489915630878746) (lf 1646761)) (node (lf 12416589993) (lf 139647037456508) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 8322121782) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 1022413882503069718) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027071633) (lf 3375485) (lf 7010609516003201613862) (lf 14027071633)) (node (lf 8781442908838841073806) (lf 1080977170870698062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595473) (lf 9371909862027747311674) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007219) (lf 1022425978204897318) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 442373) (lf 8191327255104513048646) (lf 1269787)) (node (lf 9002839869819446395028) (lf 927836087278747692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043081) (lf 963883575726948428) (lf 136903762043081) (lf 136903762043081)) (node (lf 1024123) (lf 1022435875957178438) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597579) (lf 3178789) (lf 6493974571253223391252) (lf 1597579)) (node (lf 55528894275619) (lf 139647037456460) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 126455917625396) (lf 1597507) (lf 1597507)) (node (lf 16711999717) (lf 1022407284762116108) (lf 16711999717) (lf 16711999717))) (node (node (lf 7453250302387237781643) (lf 3227993) (lf 7674593220167616217120) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 95668115832878) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 1035945568885194806) (lf 6107553867) (lf 6107553867)) (node (lf 7584210991) (lf 1022420479841370138) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 102265185689658) (lf 7231970450385677025328) (lf 12013723795)) (node (lf 132503030849705) (lf 1144031963700510806) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308436063486623812) (lf 1015884) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121131061) (lf 936845487771353136) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269909) (lf 139647037456438) (lf 1269909) (lf 1269909)) (node (lf 31339772813353) (lf 95663551856686) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451407) (lf 1144039658134208588) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902398014) (lf 7305550241306580729868) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 188423) (lf 3408183) (lf 7010609506107596963860) (lf 188423)) (node (lf 8412526040113556504708) (lf 9060712532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 1144013269855010868) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117019166727536808) (lf 1022405085873045518) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 87420906365067) (lf 3424613) (lf 7305793446681575456800) (lf 87420906365067)) (node (lf 97318390243469) (lf 12483543098) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 12482871354) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040714415) (lf 1022424878290599968) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256632912558071889926) (lf 11543830572) (lf 7674737348549831868472) (lf 10256632912558071889926)) (node (lf 12550840499) (lf 95669054717996) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 16643981396) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 1130525564609478712) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521357615247) (lf 1144016568389681159) (lf 88521357615247) (lf 88521357615247)) (node (lf 136351858360472) (lf 11677679662) (lf 136351858360472) (lf 136351858360472)) (node (lf 2105567) (lf 1026933971449757774) (lf 2105567) (lf 2105567)) (node (lf 141304291852528) (lf 6936768482219049484300) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 598057) (lf 3490115) (lf 6936768487716607623190) (lf 598057)) (node (lf 1035923583082487942) (lf 139647037456474) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217785703672605851654) (lf 688182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 1022413882368851988) (lf 1941731) (lf 1941731))) (node (node (lf 3288473615) (lf 3457393) (lf 1153018272636338212) (lf 3288473615)) (node (lf 34637904994319) (lf 16644292728) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191291231262545068174) (lf 1116994970222952506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107209818288) (lf 1022424878559035428) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214797333) (lf 1116988374160179246) (lf 1153040264479834172) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 113261241024556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 126459138850916) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 140750105632828) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8191075032088930599054) (lf 15301910628) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911211163) (lf 963865983540953134) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153043564894748832) (lf 1117018059967332436) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3326217) (lf 1153002877996924942) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548899) (lf 3277079) (lf 7305793436785970806798) (lf 548899)) (node (lf 2617548835) (lf 9060384844) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 102266661453876) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 1035953266943115364) (lf 1892455) (lf 1892455))) (node (node (lf 1812045835) (lf 3211601) (lf 7674692296060883664922) (lf 1812045835)) (node (lf 3154485291) (lf 94568603926572) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 1026933971449659446) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 1022424877619511318) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 3473789) (lf 8191246172719034187814) (lf 1543675923)) (node (lf 62125695688749) (lf 117658348077140) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 102262903619642) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 1130525563401519142) (lf 2023603) (lf 2023603))) (node (node (lf 10671579283) (lf 8926101558) (lf 1153040265822011472) (lf 10671579283)) (node (lf 31339772796967) (lf 94564040474668) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117012018962432152) (lf 117653516222540) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089211) (lf 140754334302278) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 1153009475469443092) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 1026933973798649934) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 139650057355316) (lf 13356277955) (lf 13356277955)) (node (lf 16711999689) (lf 1022418279878557708) (lf 16711999689) (lf 16711999689))) (node (node (lf 9887797105876965343236) (lf 3391835) (lf 7231916398394055458848) (lf 9887797105876965343236)) (node (lf 1417261) (lf 1116991674238566452) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 126450683035702) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 1022435873004388378) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 113260301967438) (lf 8191201142220318539824) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 10604216410) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587207) (lf 13825163342) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564565) (lf 140749300326448) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805747853) (lf 927843786745823290) (lf 10805747853) (lf 10805747853)) (node (lf 66524279136281) (lf 95665833558062) (lf 66524279136281) (lf 66524279136281)) (node (lf 17114587351) (lf 136347764326476) (lf 17114587351) (lf 17114587351)) (node (lf 141304358756543) (lf 5903624713299868942348) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1237127) (lf 3227961) (lf 1153025968144105492) (lf 1237127)) (node (lf 56628540153895) (lf 1026938371845161046) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681115941660810297348) (lf 1144013269855338548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893027) (lf 1022420479036063758) (lf 893027) (lf 893027))) (node (node (lf 96217938911371) (lf 3408231) (lf 8191246169420499304480) (lf 96217938911371)) (node (lf 103915460010125) (lf 102265185321018) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364581849158054887438) (lf 12482986042) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510795824) (lf 972865487086747680) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118207768879251) (lf 1080958477495304236) (lf 1153035866164822072) (lf 118207768879251)) (node (lf 12550824083) (lf 9371756731943835041836) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 125358687682646) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 855787289937690684) (lf 7986667575) (lf 7986667575))) (node (node (lf 122606352326807) (lf 1105996) (lf 122606352326807) (lf 122606352326807)) (node (lf 34638710399003) (lf 136351119769646) (lf 34638710399003) (lf 34638710399003)) (node (lf 17248805073) (lf 9371972923417646891086) (lf 17248805073) (lf 17248805073)) (node (lf 3260675) (lf 1153018271025725452) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253511) (lf 3260741) (lf 1153022669743390742) (lf 1253511)) (node (lf 3288670247) (lf 1144039658738401380) (lf 3288670247) (lf 3288670247)) (node (lf 118211393167559) (lf 15435874358) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958115) (lf 1022421578950361108) (lf 1958115) (lf 1958115))) (node (node (lf 5435957261) (lf 3424627) (lf 1153024869706203172) (lf 5435957261)) (node (lf 61026049777679) (lf 10603888716) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092016033906830) (lf 8412643141396086767674) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958515) (lf 1022439172210409508) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 12080685108) (lf 1153030369009254462) (lf 5972959257)) (node (lf 101716973740181) (lf 125355869110316) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882073) (lf 139653278580836) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130745) (lf 1022424880303865918) (lf 16712130745) (lf 16712130745))) (node (node (lf 8191210140077751713934) (lf 15436144742) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224218816401005428890) (lf 963865983809404974) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811075) (lf 1117024657037197396) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 6789122473134578204686) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1153030365788028942) (lf 1335429)) (node (lf 11208532131) (lf 125353251864652) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 837768492777685044) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040911015) (lf 1144046255204171888) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3375445) (lf 1153025968546758682) (lf 10403029131)) (node (lf 3959808043) (lf 95668115439662) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 117653516222518) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 1022435872735952918) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 3383707) (lf 1153040263003439142) (lf 1812127763)) (node (lf 62125695672337) (lf 136350046027860) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586627) (lf 13825065036) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 1022418282294476848) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 9060433974) (lf 12550627467) (lf 12550627467)) (node (lf 34638307680295) (lf 8855464070661142249516) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844703002698) (lf 136347495596108) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436586065756220) (lf 140754334384208) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 303109) (lf 3457325) (lf 7010510426915794632724) (lf 303109)) (node (lf 88255274414894044026257412) (lf 1144027564110495822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14161600707) (lf 927840484922605620) (lf 14161600707) (lf 14161600707)) (node (lf 16175112361) (lf 1130511268005314572) (lf 16175112361) (lf 16175112361))) (node (node (lf 11611021453) (lf 3539291) (lf 1153018272367902752) (lf 11611021453)) (node (lf 33538393350157) (lf 10603888694) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386436) (lf 1080989262411497526) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114734831) (lf 1022408385615937568) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182981044251920580612) (lf 125354929872996) (lf 1153030368069730352) (lf 10182981044251920580612)) (node (lf 1080961229026295952) (lf 1144039660281905252) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 136353267253326) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 846777891659677752) (lf 16712114357) (lf 16712114357))) (node (node (lf 1319053) (lf 963872583764852794) (lf 1319053) (lf 1319053)) (node (lf 11511308765289750265880) (lf 7896044228741662457902) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17114587295) (lf 1026933971449708622) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106302) (lf 6493929530858903093260) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 335879) (lf 3391803) (lf 6493974572352735019030) (lf 335879)) (node (lf 88859811084653856798556166) (lf 117656804884566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125357547602052) (lf 102260219002934) (lf 125357547602052) (lf 125357547602052)) (node (lf 1007727) (lf 1022431474152505358) (lf 1007727) (lf 1007727))) (node (node (lf 6420178585566483398790) (lf 3391851) (lf 6789149506826970382372) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 1294412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300559) (lf 136351925076026) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194289) (lf 140748226584608) (lf 16175194289) (lf 16175194289))) (node (node (lf 7895918115861830975622) (lf 95666571755566) (lf 7674701321951836094524) (lf 7895918115861830975622)) (node (lf 31339638579237) (lf 1035922479140749356) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068439) (lf 14362312790) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 891816086956720188) (lf 17114783975) (lf 17114783975))) (node (node (lf 122606218076311) (lf 1089620) (lf 122606218076311) (lf 122606218076311)) (node (lf 32439015923739) (lf 1080959575597350958) (lf 32439015923739) (lf 32439015923739)) (node (lf 2105561) (lf 1080981565829988436) (lf 2105561) (lf 2105561)) (node (lf 3482023) (lf 7674692288364302270476) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253509) (lf 3211591) (lf 1153025968278323222) (lf 1253509)) (node (lf 3825606697) (lf 1144040758250029158) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 17046683702) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859787) (lf 1022435872601735188) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 3252619) (lf 1153035864822644772) (lf 9731956877)) (node (lf 97318524510351) (lf 126454441230412) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 9371873833230728282170) (lf 62127843418129) (lf 62127843418129)) (node (lf 811091) (lf 792724800526483494) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 98961684070407) (lf 1153043563148984382) (lf 12416393367)) (node (lf 101716973625493) (lf 11543740460) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691760790363645214744) (lf 139653412798566) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16712114361) (lf 140750239850558) (lf 16712114361) (lf 16712114361))) (node (node (lf 19327623192) (lf 16644104312) (lf 19327623192) (lf 19327623192)) (node (lf 68723570860085) (lf 95665833852974) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859779) (lf 117656066408534) (lf 1859779) (lf 1859779)) (node (lf 3244303) (lf 7674584203072756809742) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 7305739393590442262542) (lf 155655)) (node (lf 10805829777) (lf 17046683653) (lf 10805829777) (lf 10805829777)) (node (lf 12685107381) (lf 98961147215924) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076771388835266596) (lf 9371981935014948159574) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1646737) (lf 3440973) (lf 1153040261929697302) (lf 1646737)) (node (lf 11879653541) (lf 1144050653854679160) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 125351037075510) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 1022408384944848918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 3473785) (lf 6936804525309719674918) (lf 11879456909)) (node (lf 105015105904783) (lf 963883580558852174) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448521) (lf 8855401027962940342330) (lf 14027448521) (lf 14027448521)) (node (lf 2056437) (lf 1022421580158320678) (lf 2056437) (lf 2056437))) (node (node (lf 14563942553) (lf 1144013269854748679) (lf 1153035866970128452) (lf 14563942553)) (node (lf 6936804533563976614036) (lf 1080958476085723180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384969) (lf 139654620758136) (lf 14564384969) (lf 14564384969)) (node (lf 16711884985) (lf 1022439174357893188) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1597575) (lf 3244321) (lf 1153043559927758862) (lf 1597575)) (node (lf 8338730055520019054755) (lf 9060712524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044446) (lf 117659824472116) (lf 139650796044446) (lf 139650796044446)) (node (lf 135805189808295) (lf 1022398488668962828) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624270987) (lf 3473751) (lf 1153011675298037792) (lf 13624270987)) (node (lf 11611234467) (lf 1035923582410866734) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 139646433132598) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 792718203456716826) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 3539327) (lf 8191183127821809025072) (lf 12013707411)) (node (lf 97318524526761) (lf 1080981568917209174) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972369429) (lf 15435874380) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389599349) (lf 1130512369932877872) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684894363) (lf 136348368306230) (lf 12684894363) (lf 12684894363)) (node (lf 93696104730989123407757334) (lf 927837185984872494) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 125351037190220) (lf 1826911) (lf 1826911)) (node (lf 69826438225983) (lf 140752723886174) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1613957) (lf 3260721) (lf 1153018271562596372) (lf 1613957)) (node (lf 6641602578041397330052) (lf 126452763508820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042021443) (lf 1080962874132299828) (lf 55531042021443) (lf 55531042021443)) (node (lf 1117024664420122824) (lf 140752723214348) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9961593089371192508422) (lf 3514795) (lf 1153024869437767712) (lf 9961593089371192508422)) (node (lf 97318390292621) (lf 136350046027830) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784583) (lf 1144046255204073526) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911023) (lf 846764697520144416) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147957909) (lf 139648581034110) (lf 1153024871048380472) (lf 12147957909)) (node (lf 3959873587) (lf 136350046060664) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 15301640276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 1022431476971077688) (lf 8121147479) (lf 8121147479))) (node (node (lf 1548429) (lf 1116994971095728186) (lf 1548429) (lf 1548429)) (node (lf 136351858458792) (lf 113261375242286) (lf 136351858458792) (lf 136351858458792)) (node (lf 1144036915261587614) (lf 8412679181188222074958) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 17249067257) (lf 7674584201973245181964) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 598033) (lf 3244351) (lf 6936723451720333836310) (lf 598033)) (node (lf 783718705347707014) (lf 136348502523994) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630151012419) (lf 1144016568389681206) (lf 56630151012419) (lf 56630151012419)) (node (lf 614443) (lf 1022407285298987028) (lf 614443) (lf 614443))) (node (node (lf 1187857) (lf 3375473) (lf 6936768495413189017636) (lf 1187857)) (node (lf 26941189349415) (lf 15302115428) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 963872580610654266) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248952529) (lf 1022418281489170468) (lf 17248952529) (lf 17248952529))) (node (node (lf 2214797335) (lf 963865986829303854) (lf 1153030368875036732) (lf 2214797335)) (node (lf 33538661720085) (lf 837764094328520748) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 16643981402) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583256) (lf 1022435875286089788) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 122608365592727) (lf 737285) (lf 122608365592727) (lf 122608365592727)) (node (lf 105016045559987) (lf 8486430111093989425198) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564335777) (lf 136347495645268) (lf 14564335777) (lf 14564335777)) (node (lf 3227913) (lf 1153035863212032012) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 7674692289463813898254) (lf 548875)) (node (lf 1319065) (lf 113258623778892) (lf 1319065) (lf 1319065)) (node (lf 1564735) (lf 1035926877187260468) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 1144040757645852762) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767374980) (lf 3440975) (lf 7674638252865355120666) (lf 7379454317793767374980)) (node (lf 1450153) (lf 11544018988) (lf 1450153) (lf 1450153)) (node (lf 5973286981) (lf 139646433067062) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 1130500273559961622) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 3391869) (lf 1153024869840420902) (lf 14027202705)) (node (lf 8781505959783715651726) (lf 1117005967889727566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948553) (lf 1026922976333479994) (lf 16174948553) (lf 16174948553)) (node (lf 2056439) (lf 1130512369261789222) (lf 2056439) (lf 2056439))) (node (node (lf 50031738707987) (lf 1089590) (lf 1153040265150922822) (lf 50031738707987)) (node (lf 9002857884217955877012) (lf 9150512896649229615148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043033) (lf 1080977167783411788) (lf 136903762043033) (lf 136903762043033)) (node (lf 1040507) (lf 1022439174492110918) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3195173) (lf 6789122476433113088020) (lf 1335443)) (node (lf 29140078370853) (lf 113258758045774) (lf 29140078370853) (lf 29140078370853)) (node (lf 4765294659) (lf 131953475846196) (lf 4765294659) (lf 4765294659)) (node (lf 16712081639) (lf 1022408384273760268) (lf 16712081639) (lf 16712081639))) (node (node (lf 1155085) (lf 3277145) (lf 1153012774809681952) (lf 1155085)) (node (lf 11745452171) (lf 12080889908) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 1080981565829988406) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 1022421579353014298) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 1294469) (lf 7305757426680649449520) (lf 14161207443)) (node (lf 132503030849681) (lf 126454441230426) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544308436063486623764) (lf 17046683724) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566565) (lf 972874283179769904) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684845197) (lf 12483338298) (lf 12684845197) (lf 12684845197)) (node (lf 31339772813337) (lf 1035923578652377134) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825364418639) (lf 126452159529036) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544365527102) (lf 7674485122781442850828) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 319495) (lf 3424567) (lf 7674692292762348781588) (lf 319495)) (node (lf 8412526040113757855876) (lf 139646903238740) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042086981) (lf 9150611980239078457396) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117024664419893416) (lf 1130494775464869902) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 96217938927759) (lf 3457381) (lf 7674728328156437577760) (lf 96217938927759)) (node (lf 130304007577765) (lf 102265185206330) (lf 130304007577765) (lf 130304007577765)) (node (lf 43435743043599) (lf 113262180548666) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 1022425977802244128) (lf 1974385) (lf 1974385))) (node (node (lf 10256777027746147745798) (lf 94566926090284) (lf 8191246182614638837816) (lf 10256777027746147745798)) (node (lf 12148170915) (lf 9150368781461153497132) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1015892) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 140749837197368) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014166282395) (lf 1144016568994218042) (lf 105014166282395) (lf 105014166282395)) (node (lf 1116994424494424216) (lf 125356003328046) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1826977) (lf 113258019897422) (lf 1826977) (lf 1826977)) (node (lf 3162371) (lf 7305703363693911605260) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3178821) (lf 7674638250666331865110) (lf 79791760605869320014184452)) (node (lf 1035923583015338118) (lf 1035953267681312868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 14362001462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 1022418280415428628) (lf 2056429) (lf 2056429))) (node (node (lf 5435957263) (lf 3482023) (lf 1153022670682914852) (lf 5435957263)) (node (lf 25841409253391) (lf 1294460) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781587041621250719886) (lf 102262903504954) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 1130511269615927332) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 95666572329006) (lf 1153043563014766652) (lf 3825410069)) (node (lf 93091568025196665124454420) (lf 11543412780) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106603593) (lf 131956697071716) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988130136120) (lf 140752723607612) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 8191210140627843104918) (lf 15301927012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227824150620029098) (lf 95663552102446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 1080990361923141716) (lf 1859683) (lf 1859683)) (node (lf 3178765) (lf 8191029986742780477454) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 7674728318260832927758) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 117656804573260) (lf 2885984291) (lf 2885984291)) (node (lf 69823216672815) (lf 837768491838160948) (lf 69823216672815) (lf 69823216672815)) (node (lf 13208400242012121219142) (lf 9371981942711529554020) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1812062219) (lf 3244369) (lf 1153024869035114522) (lf 1812062219)) (node (lf 3020251171) (lf 1026915283644481580) (lf 3020251171) (lf 3020251171)) (node (lf 14564270279) (lf 1080977167783411766) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 1022425977131155478) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 3506557) (lf 1153030367398641702) (lf 1812111379)) (node (lf 62125695688745) (lf 10603937876) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839167571) (lf 9371972912422530613306) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 140752723427366) (lf 2056419) (lf 2056419))) (node (node (lf 10671579275) (lf 113258757996598) (lf 1153043564356943952) (lf 10671579275)) (node (lf 34638441930791) (lf 1116987273641623596) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909905947) (lf 6040485964) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056379) (lf 1022435876628267088) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1153011674492731412) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 1117005966346223694) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 98961684267060) (lf 13624713411) (lf 13624713411)) (node (lf 16711999657) (lf 846753702403866636) (lf 16711999657) (lf 16711999657))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 7305703374689027883040) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1294390) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 131948912263222) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 1022439171539320858) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 10604306516) (lf 1153024870511509552) (lf 1220629)) (node (lf 1080961229026328744) (lf 139648580960346) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232775721031) (lf 125358150811726) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 140752723509296) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684894357) (lf 927843786880041018) (lf 12684894357) (lf 12684894357)) (node (lf 66524279119913) (lf 102266258800686) (lf 66524279119913) (lf 66524279119913)) (node (lf 14967038111) (lf 139646433460300) (lf 14967038111) (lf 14967038111)) (node (lf 140204310257855) (lf 6493920523659648335884) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1368199) (lf 3277113) (lf 1153043560330412052) (lf 1368199)) (node (lf 30239724199971) (lf 1035945571099918422) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907571876035) (lf 12482723894) (lf 125907571876035) (lf 125907571876035)) (node (lf 893003) (lf 1022424877082640398) (lf 893003) (lf 893003))) (node (node (lf 113810124955787) (lf 3424615) (lf 8191291205416773091360) (lf 113810124955787)) (node (lf 130303739076749) (lf 1026922980225876026) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 125356808634426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792661942320) (lf 1022435873407041568) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118208171548823) (lf 94566926483500) (lf 1153040264211398712) (lf 118208171548823)) (node (lf 837768498751226002) (lf 11543167020) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 126458199326806) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 1022421581634715708) (lf 17114800375) (lf 17114800375))) (node (node (lf 122606352326799) (lf 13825515598) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064487963) (lf 11677958190) (lf 33539064487963) (lf 33539064487963)) (node (lf 14966988961) (lf 1035941172315209806) (lf 14966988961) (lf 14966988961)) (node (lf 3293443) (lf 7674674273965792755724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384583) (lf 3293509) (lf 7010609507207108591638) (lf 1384583)) (node (lf 3825541159) (lf 1117019160485757030) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 16107044918) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056431) (lf 1022424877485293588) (lf 2056431) (lf 2056431))) (node (node (lf 3288604689) (lf 3473779) (lf 7674701308757696561188) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 117658348077132) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 8855364999165921312826) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 140748495020068) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 12080021511) (lf 1153035866567475262) (lf 5973155865)) (node (lf 99517816152213) (lf 126455380754476) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865737) (lf 131956831289446) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775325369) (lf 936853182742134846) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (node (lf 9224227823600260169882) (lf 8855401021365870575662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811043) (lf 1144046255204073556) (lf 811043) (lf 811043)) (node (lf 3326221) (lf 7674566188674247294990) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 8191291195521168441358) (lf 1597573)) (node (lf 11476967587) (lf 126452763508812) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866527) (lf 9371783757939645825076) (lf 140200551866527) (lf 140200551866527)) (node (lf 16577781959) (lf 1144050653250683000) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3424597) (lf 7305793443383040573466) (lf 11476770955)) (node (lf 3154468875) (lf 927837191353778222) (lf 3154468875) (lf 3154468875)) (node (lf 1646789) (lf 6040485942) (lf 1646789) (lf 1646789)) (node (lf 16175177957) (lf 1022439171270885398) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422773267) (lf 3408255) (lf 1153043561538371622) (lf 3422773267)) (node (lf 11215841098488869093392) (lf 10604216404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 688204) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 846773493613166640) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776339) (lf 125351036895237) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 6862999539014284247086) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 139646433132620) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436586065690684) (lf 1022439175700070488) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 565253) (lf 3359023) (lf 6789194534027151147028) (lf 565253)) (node (lf 99517413499043) (lf 117656804573268) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 7896134304032744914996) (lf 14161633475) (lf 14161633475)) (node (lf 16711983305) (lf 1022425976460066828) (lf 16711983305) (lf 16711983305))) (node (node (lf 774698310208405636) (lf 3162463) (lf 7674674284960909033504) (lf 774698310208405636)) (node (lf 33538124849165) (lf 117658348077110) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386380) (lf 1144039658134208566) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194319) (lf 792721501991600160) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980840614172431630340) (lf 131951999623280) (lf 1153035865627951152) (lf 83418980840614172431630340)) (node (lf 1080961228892078224) (lf 1080990365010231398) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641470487) (lf 13825441870) (lf 52232641470487) (lf 52232641470487)) (node (lf 16443547829) (lf 1022420481854636088) (lf 16443547829) (lf 16443547829))) (node (node (lf 1548449) (lf 963872583899070522) (lf 1548449) (lf 1548449)) (node (lf 11511308765289616048152) (lf 837765194242801710) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699579599) (lf 1080977167783460942) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445881521099733975230) (lf 7010456379322219577356) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 598023) (lf 3440955) (lf 6789122477532624715798) (lf 598023)) (node (lf 88859811120682653817520134) (lf 1144031962157006934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125357748953220) (lf 963872580610506806) (lf 125357748953220) (lf 125357748953220)) (node (lf 909387) (lf 1130525561790906382) (lf 909387) (lf 909387))) (node (node (lf 7600770206283894702214) (lf 3441003) (lf 7010510435711887654948) (lf 7600770206283894702214)) (node (lf 8707709976289488486540) (lf 13825720398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945543) (lf 12483264570) (lf 122609573945543) (lf 122609573945543)) (node (lf 17248952557) (lf 140752723378208) (lf 17248952557) (lf 17248952557))) (node (node (lf 963853893275631750) (lf 837765197262700590) (lf 1153025970828460092) (lf 963853893275631750)) (node (lf 33538661834773) (lf 1080958476085542956) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 139652339056726) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 1022425979681292348) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014032031887) (lf 688135) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665770) (lf 95665833738286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777825) (lf 1117010363385823316) (lf 1777825) (lf 1777825)) (node (lf 3514795) (lf 1153024868095590412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 3227975) (lf 8191246163922941165590) (lf 1384581)) (node (lf 11342766245) (lf 131950321827952) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 113254932774966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 1022439171136667668) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 3375481) (lf 1153043561404153892) (lf 10805715087)) (node (lf 97318524477583) (lf 136350046027852) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 963872580610719802) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 1022413883576811558) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 963869285364187188) (lf 7674737355146901635140) (lf 14563877015)) (node (lf 134702591025317) (lf 139649520484396) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900403601495457816) (lf 136355548954736) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 136905641107641) (lf 140754334236734) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 19327623184) (lf 1015813) (lf 19327623184) (lf 19327623184)) (node (lf 68723570860077) (lf 9371972905825460846638) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859747) (lf 1144031961552732246) (lf 1859747) (lf 1859747)) (node (lf 3260687) (lf 1153011674090078222) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 548871) (lf 3277077) (lf 7674674275065304383502) (lf 548871)) (node (lf 1319071) (lf 17046741118) (lf 1319071) (lf 1319071)) (node (lf 12685107373) (lf 927840484519755828) (lf 12685107373) (lf 12685107373)) (node (lf 15906676933) (lf 1144031961553010774) (lf 15906676933) (lf 15906676933))) (node (node (lf 1384601) (lf 3457357) (lf 7674566195271317061658) (lf 1384601)) (node (lf 12416524453) (lf 139646903238780) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 126450682921014) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 1130494776001740822) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 3187075) (lf 7010591501604692099110) (lf 14026940557)) (node (lf 105015105872015) (lf 113260301598798) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 9150548933142830039098) (lf 16174948559) (lf 16174948559)) (node (lf 2007267) (lf 1130507971215212582) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 1144013270459334708) (lf 1153040265016705092) (lf 14564139161)) (node (lf 9002857885867424759972) (lf 1116987273641558060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885015) (lf 17046683772) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 140752723673156) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1204363) (lf 3277089) (lf 5903633724897170210836) (lf 1204363)) (node (lf 1351717) (lf 139646903238732) (lf 1351717) (lf 1351717)) (node (lf 139650795946142) (lf 12080332852) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870067985174806694) (lf 1022399588180606988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476885643) (lf 3178841) (lf 6494001599448057430048) (lf 11476885643)) (node (lf 12550774955) (lf 1080959578684653614) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 117653784674358) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 1022413882771505178) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161191059) (lf 9060139013) (lf 1153022671488221232) (lf 14161191059)) (node (lf 97318524526737) (lf 1117010365936238678) (lf 97318524526737) (lf 97318524526737)) (node (lf 46734814781461) (lf 16107044940) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131109) (lf 936845486160740400) (lf 8121131109) (lf 8121131109))) (node (node (lf 1319067) (lf 136348502523958) (lf 1319067) (lf 1319067)) (node (lf 93696104730988573316399126) (lf 95663149203502) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909938767) (lf 8322236492) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902529118) (lf 140754334498910) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1105927) (lf 3309873) (lf 7969822183543728963604) (lf 1105927)) (node (lf 8412490009117514285188) (lf 126452897726548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 1116991671688134708) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117024664420122792) (lf 140754333827084) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 81605370723237347941498886) (lf 3375461) (lf 7674701306558673305632) (lf 81605370723237347941498886)) (node (lf 95119232770189) (lf 10604216374) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 136347764326454) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 1022420480244023328) (lf 17114718415) (lf 17114718415))) (node (node (lf 810731505810817156) (lf 810742499852582956) (lf 1153025970560024632) (lf 810731505810817156)) (node (lf 3691405347) (lf 1144050655398183032) (lf 3691405347) (lf 3691405347)) (node (lf 122610110882003) (lf 15435874388) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147447) (lf 1022435875017654328) (lf 8121147447) (lf 8121147447))) (node (node (lf 846764701211852940) (lf 102263507877946) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 136351858458776) (lf 11677630510) (lf 136351858458776) (lf 136351858458776)) (node (lf 1827033) (lf 8486466157483194499150) (lf 1827033) (lf 1827033)) (node (lf 17249067249) (lf 1153011673955860492) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 335897) (lf 3350935) (lf 7305658333195195957270) (lf 335897)) (node (lf 8486285992611741450374) (lf 8926494810) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 622646) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 1022408384810631188) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 3408241) (lf 7231916400593078714404) (lf 1140973581)) (node (lf 34637904994343) (lf 15436333158) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439662223) (lf 102260621803578) (lf 122609439662223) (lf 122609439662223)) (node (lf 17248952497) (lf 846766896543399972) (lf 17248952497) (lf 17248952497))) (node (node (lf 3825410071) (lf 95666572050478) (lf 8191291220809935880252) (lf 3825410071)) (node (lf 64324987297813) (lf 837764094731173932) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 1015898) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264583224) (lf 999902478013808700) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 122608365592719) (lf 1089626) (lf 122608365592719) (lf 122608365592719)) (node (lf 105016045559979) (lf 927837189072076846) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248755873) (lf 8322236500) (lf 17248755873) (lf 17248755873)) (node (lf 3260681) (lf 1153040261258608652) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 1153024868229808142) (lf 286739)) (node (lf 1319057) (lf 113258757996620) (lf 1319057) (lf 1319057)) (node (lf 34638576148527) (lf 1080962874132054068) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369543845) (lf 136347764326490) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3457359) (lf 1153018271965249562) (lf 1138699)) (node (lf 1515689) (lf 94568603811884) (lf 1515689) (lf 1515689)) (node (lf 5973352521) (lf 113255335444534) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 846759199962005526) (lf 7584194605) (lf 7584194605))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 7231979452087373643814) (lf 7674638256168252850316)) (node (lf 8781505959233624260750) (lf 113260301877326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948497) (lf 1080966172667232314) (lf 16174948497) (lf 16174948497)) (node (lf 2023651) (lf 1022431475763118118) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707979) (lf 442375) (lf 1153043563685855302) (lf 50031738707979)) (node (lf 9002857885867424645268) (lf 927836089560449068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885001) (lf 113258019799116) (lf 16711885001) (lf 16711885001)) (node (lf 1007707) (lf 140750776721478) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597587) (lf 3260709) (lf 7674566191972782178324) (lf 1597587)) (node (lf 55528357437477) (lf 963883579015348302) (lf 55528357437477) (lf 55528357437477)) (node (lf 5570601027) (lf 136351522422836) (lf 5570601027) (lf 5570601027)) (node (lf 16175128777) (lf 1022413881831981068) (lf 16175128777) (lf 16175128777))) (node (node (lf 42334217707533) (lf 3342681) (lf 6789194540624220913696) (lf 42334217707533)) (node (lf 12550758563) (lf 927840489888661556) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 1117010363385823286) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 1022424877887946778) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 1294471) (lf 7674692308155511570480) (lf 12013756563)) (node (lf 132503030833321) (lf 131951999451226) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308434414017740820) (lf 13825114190) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566549) (lf 1022435874480783408) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269901) (lf 12483354682) (lf 1269901) (lf 1269901)) (node (lf 66524279136309) (lf 1080959575597170734) (lf 66524279136309) (lf 66524279136309)) (node (lf 1576329145188270158) (lf 1144040757645852748) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 115457101795695841518534718) (lf 8190993956846249820172) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 581639) (lf 3473719) (lf 1153024868632461332) (lf 581639)) (node (lf 1368103) (lf 139647037456468) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 1026919679409291316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1117024664285675688) (lf 1022413881966198798) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 113810124972175) (lf 3506533) (lf 1153029267484344352) (lf 113810124972175)) (node (lf 103915728511117) (lf 927843788423544890) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232104501263) (lf 12482936890) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657386792662171728) (lf 936836690067718176) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 84023517546404981246148614) (lf 94566926155820) (lf 1153030368606601272) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 17046683732) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 140752723574840) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521357582479) (lf 622597) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 126455514972206) (lf 1531963) (lf 1531963)) (node (lf 14967054545) (lf 8486529207877977800782) (lf 14967054545) (lf 14967054545)) (node (lf 3195139) (lf 7674638245168773726220) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1106053) (lf 3195205) (lf 1153018271696814102) (lf 1106053)) (node (lf 1384489) (lf 1117018060974129252) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 737334) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941707) (lf 846758100450377748) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 3359091) (lf 7010609514903689986084) (lf 2214731789)) (node (lf 34637770743823) (lf 17046945918) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297806) (lf 1144016568389828666) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958563) (lf 936838889090973732) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 1144009971924451374) (lf 8191237178713918963774) (lf 5972893717)) (node (lf 103916265447603) (lf 117659287601196) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426882133) (lf 136354743648356) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956299993) (lf 140750105829436) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8191210140627843104910) (lf 15436128358) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029082) (lf 1080959575597416494) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 126452159529044) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 1153003977508569102) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 8191237152325639897102) (lf 1138821)) (node (lf 3422871587) (lf 8926216268) (lf 3422871587) (lf 3422871587)) (node (lf 1432213954964701230) (lf 7600896326860307644468) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 13208400242012121219110) (lf 1144039658134405220) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2885902347) (lf 3260753) (lf 7231979445490303877146) (lf 2885902347)) (node (lf 3959791659) (lf 94568604205100) (lf 3959791659) (lf 3959791659)) (node (lf 1646791) (lf 1117005965339246646) (lf 1646791) (lf 1646791)) (node (lf 8389501005) (lf 1130512368188047382) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 3539325) (lf 8191291208715307974694) (lf 3422724115)) (node (lf 62125695688721) (lf 126454441230420) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107603027) (lf 9372062984415078187066) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 140754334040102) (lf 2056403) (lf 2056403))) (node (node (lf 12550660251) (lf 8926167094) (lf 12550660251) (lf 12550660251)) (node (lf 34638441930775) (lf 963864884297777196) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909840411) (lf 126450682986572) (lf 52232909840411) (lf 52232909840411)) (node (lf 1711436586065756268) (lf 1022439175163199568) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 106501) (lf 3260711) (lf 6494001592850987663380) (lf 106501)) (node (lf 88255274378863047984037892) (lf 113258624155726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161584323) (lf 1116991671688069172) (lf 14161584323) (lf 14161584323)) (node (lf 16712081637) (lf 1022420478901846028) (lf 16712081637) (lf 16712081637))) (node (node (lf 9887797121270329483268) (lf 3473755) (lf 7674638256163890004000) (lf 9887797121270329483268)) (node (lf 33538393350181) (lf 10603823158) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 136347495645238) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 140752723329050) (lf 7449731119) (lf 7449731119))) (node (node (lf 46732801122323) (lf 117658348478550) (lf 1153025970023153712) (lf 46732801122323)) (node (lf 8855234388183685070992) (lf 1035953269224816740) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65427317923927) (lf 126457662455886) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852433461) (lf 140749300523056) (lf 7852433461) (lf 7852433461))) (node (node (lf 1319061) (lf 102260219002885) (lf 1319061) (lf 1319061)) (node (lf 11511025036863824265240) (lf 837765193303277614) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114587343) (lf 963883575726997582) (lf 17114587343) (lf 17114587343)) (node (lf 140203773386943) (lf 7231790286609372577804) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1630343) (lf 3309881) (lf 6493947550754970746902) (lf 1630343)) (node (lf 56628540203047) (lf 1080981567239487574) (lf 56628540203047) (lf 56628540203047)) (node (lf 109964384813188) (lf 102259682132022) (lf 109964384813188) (lf 109964384813188)) (node (lf 892971) (lf 1022425976594284558) (lf 892971) (lf 892971))) (node (node (lf 113811198697611) (lf 3457383) (lf 1153035864554209312) (lf 113811198697611)) (node (lf 6936768500368374268044) (lf 1116994972773449786) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300615) (lf 126456320278586) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657386792527724592) (lf 999887084851019808) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 118208171532435) (lf 94567060701228) (lf 1153043562746331192) (lf 118208171532435)) (node (lf 1482805) (lf 94563100704812) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 131955757547606) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 882808887701962812) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421577519247) (lf 13825531982) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064422427) (lf 139649654702126) (lf 33539064422427) (lf 33539064422427)) (node (lf 17248805025) (lf 9371981930616901648462) (lf 17248805025) (lf 17248805025)) (node (lf 3326211) (lf 1153022669072302092) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646727) (lf 3342661) (lf 7674692293861860409366) (lf 1646727)) (node (lf 3288670245) (lf 126452763689062) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 16643981366) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 1130511268542185492) (lf 1958091) (lf 1958091))) (node (node (lf 5436088337) (lf 3506547) (lf 1153025969217847332) (lf 5436088337)) (node (lf 91277957943850287122169870) (lf 10603937868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 9150512904345811009594) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 140752723410980) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 12080701492) (lf 8191327250706466537534) (lf 10268893333)) (node (lf 103916265447589) (lf 131952938975276) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426865689) (lf 136354877866086) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956283609) (lf 972881979761164350) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 158331889188880) (lf 16107233392) (lf 158331889188880) (lf 158331889188880)) (node (lf 1548349) (lf 963865986091106350) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 139646433460308) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 8191075022739054264334) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3277083) (lf 1153035863346249742) (lf 1138823)) (node (lf 12013838499) (lf 126452897726540) (lf 12013838499) (lf 12013838499)) (node (lf 140200551768223) (lf 12080218164) (lf 140200551768223) (lf 140200551768223)) (node (lf 16577781927) (lf 124805710831654) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3473749) (lf 8191237158922709663770) (lf 13624254603)) (node (lf 3959775267) (lf 95668115505198) (lf 3959775267) (lf 3959775267)) (node (lf 14564335817) (lf 126450682986550) (lf 14564335817) (lf 14564335817)) (node (lf 16175177901) (lf 1130525562327777302) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570256915) (lf 3441023) (lf 6936804530807277813808) (lf 5570256915)) (node (lf 91882494582086001678942224) (lf 139648580960340) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 14362001484) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 1022420481317765168) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776331) (lf 125353251864630) (lf 102815008776331) (lf 102815008776331)) (node (lf 93696104730989123407855654) (lf 98967723868206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844702937114) (lf 117653784674380) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020088513050675347516) (lf 140751984681048) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1155205) (lf 3408175) (lf 6936768486617095995412) (lf 1155205)) (node (lf 125905692565667) (lf 8926216276) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 927840485325258804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711983273) (lf 1022431474018287628) (lf 16711983273) (lf 16711983273))) (node (node (lf 1171471) (lf 3244383) (lf 7969822190140798730272) (lf 1171471)) (node (lf 90673421238059478307651620) (lf 10603937846) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124496039062568972) (lf 1080990361923141686) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194287) (lf 1022413883174158368) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981059645284720644) (lf 136350046150776) (lf 1153040263674527792) (lf 10182981059645284720644)) (node (lf 1466419) (lf 126454441410662) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 139651802185806) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 1022421581366280248) (lf 2023543) (lf 2023543))) (node (node (lf 12684796045) (lf 102263641817146) (lf 12684796045) (lf 12684796045)) (node (lf 136901614280873) (lf 8855274920576303972398) (lf 136901614280873) (lf 136901614280873)) (node (lf 122609976598687) (lf 1117005965339295822) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445881521099197104318) (lf 6493974566855176880140) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 335877) (lf 3473723) (lf 7674566193072293806102) (lf 335877)) (node (lf 88859811120685952419553286) (lf 125353386082394) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 102260621656118) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 140752723230734) (lf 909355) (lf 909355))) (node (node (lf 7600842263877932630150) (lf 3457387) (lf 7305658340891777351716) (lf 7600842263877932630150)) (node (lf 8707709974640019669132) (lf 1294420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967751) (lf 139650460008506) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177937) (lf 140754333990944) (lf 16175177937) (lf 16175177937))) (node (node (lf 963857191877664902) (lf 11678031918) (lf 7674728343549600366652) (lf 963857191877664902)) (node (lf 33538930286629) (lf 1116987273641377836) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 15301640282) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 936852083230507068) (lf 16577781975) (lf 16577781975))) (node (node (lf 122606218076303) (lf 1106004) (lf 122606218076303) (lf 122606218076303)) (node (lf 94905178124558541550665754) (lf 1144009971320061998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2105553) (lf 117656066375764) (lf 2105553) (lf 2105553)) (node (lf 3383707) (lf 1153025967607234572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646725) (lf 3260743) (lf 1153030366324899862) (lf 1646725)) (node (lf 11879653543) (lf 131950456045680) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 5637767222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 140752723279892) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 3408249) (lf 6936768496512700645414) (lf 11879456911)) (node (lf 131403519221927) (lf 10604216396) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553901283135817486237712) (lf 1116994970223018042) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 1022418281623388198) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 1035926879402246196) (lf 8191246189211708604484) (lf 12416393365)) (node (lf 134702591025301) (lf 927836086473424940) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048106303450790821912) (lf 16107143280) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17249018073) (lf 1022425980218163268) (lf 17249018073) (lf 17249018073))) (node (node (lf 158331889188880) (lf 1089660) (lf 158331889188880) (lf 158331889188880)) (node (lf 68723570810925) (lf 1035923580129165358) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1026938371106963542) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 1153012773601722382) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p34472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba432186410cfe19d42c885871b924ab294bc7af252e28e2956c5c71f4d4aae44992a992121fba6e4c5a5255216a42d58a5b1b92023407f84eea55316945348dfb011a16b407f84ef1b994a9e046832d17a94a960c292a1821202325d9c41118f128ce20884131765286e31b86410c8628cc50d92a71ae21e547b892a106624a92953ca3314361a0433a87950dd635c47b892a1020e0b74952ccd507fa2dca950c9eb13da02328e3c10b011929b605d82dc9467286c38c870d0f2a1c1431b8f7114661e1c7a8818107123a041b08c28946718dc6b88637238e0fec66a4a1b8e0a1c34950862d0c82190c3c386370cea4a9c95485d90dd6161c50d867f0cea4a9404691d700a229b45298f9309da119c51952a59f3619fc33a80ff1cc2171c7d384ef09964a946e552a98e0a1c3495085910f0d4a9e31b87931ae54a962d485ab1b893c1e12b87930f2a108c78352a3905a1f8a783c26b1e0d4a863c286410c6e3e8c6a281c31d0214a47c4845d808a11723f3c7e70276238c40351ff80da47fc456529f8fca23ec44a529d8662023250dcf9b008a00fc7c48e47096e286a8f0c6810cea47840468051061d4a6e080808ca533071416d52979242484c93f5295830e0232949c5ab1b914a4619486bf06194a3e8cc872f0caa1e5a946c1972343101c8d052458f261b24922528b8f261d6c36087baa5131e442089258a4e349c43dd48a39206228a445c6a909ee199c44584d090d30434046486190d22182943c84f242723b446b49198f22104490947a9923221643c687a90df20f72942d1b912153e462338f90a42f17c490b52838e921ab43d3528181fe037293fc4670c2949f614583cca483127404648db9166236c920527b83f206444108819920e206293cc82724ef47fc036485391f6214a445c8db121e222a42bc8c110ad49d63ca841b0f7d49ce310864aa4e31c4c1f6526f8d4e1e9a936c8df0ccd49ae35d87b8a4d31afc18452678eba1ee2932c467231d24363978c468fb31f6448652218f1e12a434b9220a4c70aac34252618f2a0aac20d86c90f821c4c1fa525f81b213ba458c91b11611eb63c687aca4bb1acc3d6525b8d761efa92cc74d0f55495e353874d0f4d49563ca841d0f810ce61468332866b0ce404183348acf02fc27745618ace1c442b052538d6a1e343a684150f51494635e8684a49f12bc2568032a49b1e343cb84cd24971e343a486ad0f5149262f88618a48f17e436184790ebe189a3d0c6970e5e1e82922c41b0f75490e2fc85fd04cd236645888d92483166c37d86668fbf1f7c46c8666a47f16d42f5523d8cce0bd446d890f107d48ee3cf88b98cce242c48d88d88fbb1f7445c52398d2e48de2d5878d246a1e5c48587df116224648d752358b5612ac359878d0dda1bc43d391b50b3548ce48788b2a4631e9c8dad1b5116548be46a891ea45b17ec2fe8032a4571d2c2d687a6910f23b444352298da2489e486890f11cd48966e788e4a4331a3c90c86d1107a246c472522389521e34910c91d0fb222cc48c87df12161e5c378859aa43f1a9c90ec78d0f51482e3ca920aa4370364155841906191f6e2fb86a123c51336903891885f317c442d885f0fb21f6c41f88d311be0be430c84cd0ccd235648188d4a4330a4c18982f4878f0f1c333521788ce1862452c8d711da229290ac667116e23b446f5213868a0f72908c29b068a0f8a3d3c78d0f4d483e27a86ce9107166c25e88b11236220a906c1870799482e0cb83f4a41322c4903c91b121521064768840a40b09943628268a40704840a3520180aa099436291c487770eec036885523ff238c3f351fd886611f217fc0550c360bfc13351fb808609f410d8248871f00f40b78529027d0e161c2870b071d47e60b58115027207ec8fbc80323eb242441151f381de07da8f8c127024a1c828f7c34b07d9153e389871f0abd151e2a3854f0e4147b6020817f01194766310849723b1188e2fc86230d0947ae10d8247048a47a639e8388a3cf086c12351e587120e1439d873d0512192a866c27f04fa0b62865d0cb090e121486650cba1a2122c86551e38f2a0a9c34242d5807e0b5405e51d980aa47628f0c055050202328efc4210d9210928eec27b076d47268e4831ca3b7242442151d984d200c423f51d780ae125c04651d5859e0cf28e9c5f90f261d6c39051d187960f0c39d838c86ef0ddc1e151cf8f021b9c1e580890c99473625087810dca19328e5c90f11a54726421882d921220b28e1c0552385471613e91c4a38f0f0431b8c28a38b015410d8268a38709a400d808c90f3241c43c51c18fbe242c3cf51bf8942023242ec85d0f3e242c3ef885911de0f74331870090bb194c32b870107ba23cc481885c91c3222433387dd11c146f636584f2a3771d642c5855ea373246c42c51b78f1a0d143a683e323561ea28dac7d91239456e23a80329fb345647ec84b722b546962f787350d2a46928d9c34b071946c640888fb0ff546be3c686b309561e9c37b859aa35b1cc434c83ff0f3146ae48e91a9921e216a8d3c34307b946961198604a3471e3445888b30fbe1f64485891d0f2e19443d351a1854e0fc28cfc78d0d6a0a4c3d4919d8cce24741e3c90f11b50f161e380870789466e39286970f3146663c791978a2e166a6e7c91b1231191e35286a91b9d1916322808b0c8d) (ReplayFast.packedGroup 6 0x223e476888e942f16a43d34a1187ba21668e08858941b14a472c45498a921c824e3c7910536103c1ee4681807e010c340499b8082010c4a7c34b080a0e324a6c40b21e5251e01f804306520a8c16d48df8cf21baa46cc84110bd20f648d883c91533924036482985f60c041fa480380da392405b4681854e1a023c4c6bb0f751c162e0926a8d03101c16f4211842200fc0218a1b0d02200c37482db0c5a17bc3c987890f2a22a4349870514ce2a1c4e38a7712aa12a414b86ad0cce237c47688b70a0e28dc52485ab232d1c1634985ef0f261e243ca872d0e0a20a2466c8ed119922a65138a1d1362288c4a68a170d5a0a5c348872d07fa141c50685ab0956470446c480390060842414c9b9129e28445268a45147e0ff414b86ad095248ea382c72d0d22010401f8043008a17bc3c487190e0a11343008e3b1cee3bb4465890312221e7c1fb82bd06ca0e344a34803807e01144e88f9b1f1212dc72347f78b7217aa3f2c6ad0c291c5e47d87e500d91c3644c81f910ce20a21ddc501071f4a7c0364211871e1c1438686410c8619d452886eb143637244cd8e4d0c5a17fc3c487190d9a1d847cd8edf0e2e1e143fb808d0b1a05f40c08e8111523e4c2438e8d00723a840258f5102e23e6c07b86750dd6200c1598329077600c410884591e263be413c83631e2f01b495182349e273e247508f511f3647ec1658f171c8e0e6425b8c669d1b1cb434885ef07160e2411383f70c061e64455c8cb12062442401c795100522a6740803901ee1c643ca870508fe00c42198f8909160eec19482470716200e2058b4f1ee10eee750804b1ea205c41338f17073209d41dd47f79ea205c47cd80f7020a03fc7238e610fdf024402480c50fee241c41091f28e2f3e6c382870d1c9a3b7c07b87610f0e3e8c24781730a022254448889311f6241c48488ab0fee1fbc2c185810a621c5c23f84331f1200f422685291d0247b40e080ff1c8e398404880b28e2f3e4c027853b1d4205ec046810501fe391c730809101890e3e382870d0c82190c33a8a510dd6286c6e4899b1c9a18b4366876109823e6c76f80f71e621e1c7d1848f02e60e3c2408e8d1f2603fc027808d23da05ec7408f131d410e3e7cd8fa3091e130438b870d0a62160445588a911f6242444a88030a060e3c746856501fe3d0e0bd808c871f11f48fe802b1f1212dc7238105017a071416581c11ee23be47408365071d3cc67cd8f310b1a023407f8e611d1a132c2a68fa69e6313042408e8d01fe3a7a792c1ff252e1602726d2a51c9a1e1a789c1130a7616040a68f0d914e2036483880c9d3f16440464e87a42622da726c1832541266e33a86910cfe014402b84ed13361e147268e8d1d0d23c648788f10e013a367cd8f93098e3982743c71700a6015c3868565145e3e8c29d8f929c9b014c750499b8cfe014433a805709da014c3c9899b1d4239341cc8f509c9b015478b499b9336265491b89aa94a3286c3208e4d14a12d3e7438b6107f62d3a743c3fd07fe304a528c70d0e0a29443c386e90c5a190c2ff8f391f463a1c04691ed02c20f040c1817b1d023b7c7508039022603d40258e8d1d3e09a48fd80311df2116413b8f89091a14a43f3c7e700d93a7e0258f3901ea1e4c34086750f2a0c2c184842503ce3e9c29c91e11d2f07e494988109d1b1e4c3ca826b08463c5c7be839d05ce2e8a743cfa31e721c5c38686810cea014c028805500ae3a847308f1706163e4c2b282e90a76259272cce59027622a472ec909100539363208a1b1b92294437480e5020e042c0808e4c86471fbc8ed83229cb312342c14e4d8e5a1a442f787891e723e8c76f8e471cc205cc01b809100921e5c48988ed119a180c30082770572123403680b11c934aa43f14a518a1e1e1437486430d0219d42c885cf0a0e161c95d91d700a6014402a830b1c9a29447468e9f1c923a5c17484cf12c529460288e871cb2294472e4e879c9a015433a868100a20c2c7438a511e964afc7984a518a7e2942743c0550cea1a04028830b1e4a4afc7a14a518f2628bc52e85ab14a1393602a805100a639347438f0d1e2614fc2678a2ea57f0e64174895aa3c3044c0a64dc98e1a19d43828dc90dd647842ec8786a57b05f40ac51f5a3ea1fba95dc5912573143c0464a339466361a959cbb31b0d2136481884ca3c31e1433a8dc90dd6190c32092b9256605ec28391e10b923e9a95cc6751b92143c37551e18e2e1c342d2856323c14ade39a88f3920623cc38052b591f622aa957c821255b241c3fb52a783f24a5e455929391f620928f0c7931e0e38446ec85a71c0d3c1e78392931bf53c1e2d485ad1b9937263168643143619043c9870d0f2a1c1437492ad0f0e4abc6e48081030605ec5d98f070652108c7be4f078f2a2ecc1998f071af12ece5d98cdc9e0f3df418085ef0f121c5c386867f0cea478494b8f071ab547863a486ad0aca47842b152978e921ab427784ed23c3169422f87af245e1852783c7490d5a3c1c3d7892111da235c93f8d3c9e0f16942f54dc98c8618b438687050f0e4abc37485ef0f121c5c33f86751e0e0cb48f0808d23ae1034180805314f2159427686ad0e92372494b8a5a9e0f190c31692af0f2a337450192a71af231e42098f06a567280c04652b1a426217a452c74f0a86229430a52ada55a4abe3c98d86a55b)) (q (ReplayFast.packedGroup 6 0xe409e40c38092030a063c049018d031602480c481930124064425b809a096a12ec04d04b909660268258827f00e409f425f809a097a09dc039027511ae027846a88db013c2364469809e11a2238c04f08e111be027846e8f571e343d546178be2185a464c90f11911fa648d87e8918b246c46847d391c61f4a439c8e310e520de4718836905f238c41747f391c61fca422c8e310891ff647187fc912f238c44b487f91c621fa3e8c8fb0fa121c647d8870906b23ec41a481191f62042402c8fb100921f647d887c8863231421848a1918a2282444c8c511112376476926c919723b447548c392062402424c90310912276481889c9183240c465486790ce230a43bc86710ed22be43388ae9133219c44c488190ce2202423c8c1108d20e646088389063230441847cf92121f3a437c90910dd218e48488629037242440d47cd920e1f3245ec907117920ce48388328e0323e4380486b91ee1c023f5c8f50e011fa647787008ccf2374333443190d610c2036c7eb00d91f8e3f4806c8fc31f8c03647d78fc201b200ac7d700291f4e3e980148fab1f5400a47d18fa200523e7c7cf002922ce48e890f1166168a8d6c78d24b90f763c883dc87c71e441f143df8f220f7a3cbc78b0f2d1e763c5879ca3371e2c8cd47af8f1a1eba2cfc78f0b3d168e3c785a28b371e3c2cd459d8f1e16722d0c78f0b41180e2f786028c0b17bc3024e3b80ae38ea508c69f1421469e02992bc90b71e4c42d47898f261e228d0c0512501465e3ca91a0a20f1e5494650e385464a4286ec79324b540ee3c9926a9f8f1b2493a4fa78f26499a17fc27f05fd3e8e13e92009f2701549024f898082480a7bec6cb24353d46359922a9e971e548f74f3184fa479a789c28323b10b5608382d49dff0a3c8e6426580aa0992133c05504cd09a602a826884db0154136447f80ae11fa23ec05708f911ee02b847a8903015c24047bd8f261ef23ddc7930f751efe3c987be8f731e4c3dc47c18f261f02135c05504d5091e021824687eb1e541fa42258bfa089221fc5fb087d037e02880de81c7014407146278bf2189a0adc05302b50576029815c82bf014c0af40e180a2038206dc05101b5037602880dc817b00fc05e41478082051a0acc05302b109160218244849b010c126424980860922125c0430495115e022845688b7011422d4459808a11621f6c79507d90fbe3ca83ee87e31e541f843f38f2a0fca77cc78b235918462fb86109b9301446e44a778f1629da533c78b14cd288e0218a22928f1a7c4a34eed80aa490a76fc2bb056e3f1a3e6c7cd00293a8606d80a31d3f02943424e8d9afe2f541898b7a9d0311fc2fd843b0e4139de39081330155396633e82b1055e1c84726c51d0a3e00ca055c67d015528360b7803d141902ae33d80ab2459392687f911f073241aa21ec43d0962009c2904e478d5a185a6e4c10109b6372271dc4d7087211f26e4c0a501b92a1e0288055061529de3c787911a25299e3c7878d1c2129265248a5180ae1582526c5ef0be2384a508c331142116360aa858d149929263ac85611492158a526c7590ac2158c2498a49887611f2522c58f1d3d28fe0be817b0f0d28de2c68564944701d4011824894231af428586ea90b31e2c42c494d8be21ac43a882570c2d1ea63c587a891af1c242a5878690771cb434887998f161e6230cc2a705b501be4ff878b0c6e084403789470c3227ac4b989490d221cb44c6894f135a0a5c1fe883b10b6281c42c891890b71d543c4483b868a251c4a483fd052e18dc4f5872d0d221e2c2068a108c3301bc4a389ff0c6e010c1ab89eb12920ffc119861912991e7e3aa92448c33186403d835700fa01bc31b89eb128e252411983c3131a01e4021807f21ee43b41ca90e30c5a470a30cc06f083224b217cc8ed107501be4ff878b0c6e010402182f90e0e17e438e806f0c3227ac4af89ad13de25cc348872d071a0e2c4c683f70752103c1a282570ea21e7c1cf884d12211a06255919880df01bc03e82f9248617e403c803f0086257c4f7861912e6236c201898d0666252412b8efd1c5a0ae4770461985f217e44f7895f00de01f4921807b0082010c1ab898d0786095c77f8e6706c63b8217cc9ff0c6e0104021821105f2186434089eb12be26b44b985ef0d6a0a6c209898d0c5a1d341a289ef04ae185c46988d7121e23b442d884f12320e7c1fb83a90709253e20288db8082010c39d91b28c331e2c31b862d0d0227ac4af8a07135a26344f785ef0d221d54935878905361ac43a882570b4a108438285c313c227544f384670956236c8e586188d03010402189730e76253a17cc6370c5a0be43408a22944f1af428384f094471e8c03d835700fa0f0c037801b04ca0104021842312be26b44c689ef0826095c51146818d0227aa511d10720760d8c86e4681931a257c4f7825700de01f400d826500861a044a4823321c50f9e40c819085f3084417c8a070eaa173493542f98c5a27fc31b821107ce281c3c5875524d61e2420684210b8627ac4af89ad131a27bc4ea869107f60a6c26c86b10ea2095c17c479b8f161e6a26cc29b234d0f9e03e807904221a041998a070eaa49ac35d87890dd6005c00e8a2307ce1362511c041007e005c00e81c707d6136634284d90961287635e85070dd5286e28c85a90b391ea63cc92070f51) (ReplayFast.packedGroup 6 0x505627080dea827484c3f554119066096a9ebc0fb27ad503e3078458a81b04bc390540b822604ea9fec11327f90e0e144802d23e20e0ca04c60d0491501e13e8264a80b04e400480b0a7eb4fd411a54038aaa0572a00c78507914ffe08a813aa7fb23dc9fdc80f1cba04ea9fcc47d0c5214429fbc83310554fd6418880884bb0e64109825ca7df02449f753f3a5521fe29d1c13927460532063c091018d4fbe06293ef0ff14fc63058458a7df4aa405953ed813203ec06e53eb8dea1bf49f4d21d235746ac1ee515b9c9a4ef42af815722b54f9e15392c3080e0d2c1a882dd05be4f961428248a7c748a43cb53e1850e091a9efc213047209742ff93dd8c26192a920c04524814f6e307845ca7b32d3c6188b7b07f233729ebc09901794f5621180d908494f4e4618766a7a316a498b4c478e661cd43938c46a79f2de41fe8cdaa79b146428a8de6a797194490e53c98fd223f29e3c34510b94f1608d814aa787025406253c182fe0e329dfd2cd0f354ef67268562a7771d24925922f0fc94ee60998032a76f02041e553b581120f2a8e6c49123994ece461891ea763084c11a53af8596091a9d6c30101fe0cca9d5c72d24994c6e1f9931b07dd4ea615383f0a74f05e40af53a582724e8e72e880ea7430d049a74909883624229cfc2ab26d94e7620d82ab248a1c4c1fa539b8e4a1e6a946c72f25194e663499370a72f1fcc403539581020cea9c9c4a9097d4e463a087aaa71f1a5c3ce538d8252056a9b3c2ab26ce4a829c5c2a7080e0fb29c4c923122a1eb43d586510dda1e5a9c3c67907e94e16251864ea70708cc39a8602a7031be43d7537f87f613629bec72f0f354dee3a188f2a6f30a8c16e537785460c329bac73d0e412e1634b8b8497371a4434c8b9a8b3b145c2ce53738d92106c3e05371889a18129b7c24307194c76202834b263a4daa9b6c4051e954dae202934ca6d30d2c72c8f4a92130aac92289090e264d9e0d883f4a6cb493c34252938e7a4a4a9b1c797099a1eaa9b0ce5907e54d7e3af8720a6171b0c985535d8cc2166a9adc7550f794d6604c8032a6af1a643cb53558eae189a9a9c697251d380e3a887531c052e1634c8b84a6a31d4412b894d250e0e7a9a7c5f10ea223ca9a6c34b07dd473e35b91ce85630ac41f84d8d895612a46c64df38e4a1cbc6f9534b8fd2242a9a4c6fb11b949e693c81f6a68f1c5c3fd534584ae44429a1c9150f354d0634182dca67f146428b8ddaa67b05f40af533b850209aa484c6c90556242299cc6590f4d4cde904859ea66b060c1e553338fba245492d533186960e22961c40725854cbe09a81c6a65b05e40ac532b9cba1f82994c243264f1a8430853258e5e496c9048ea0a64719543cb53218a2a14aa98fc34b0e414c761f9931b8556109a1c7c38f09fd4c663ee89230f554c5e3a0872523454c5648e93138fb21e5a988c6910e5a1e5a987c2a71e954c3628b92fca61711e427453098e424c1e21b8456a60b1d6c36087b8a347468c2cd86550cba1e5c26687a6a6071cdc47952fd8e5e28dc8d1859b123a4bf2980c87d11294bfe6e7859b25fb19743d352fb889a1a4c399851524b94be62b58764a5ef13343cc52f5843e0912979c8a112294bc6219847aa5df1e6494283dea5db221c44f52eb8e4a1d142b7919925ae22d2974c7270a3215bc96952e782b21592972c28304c94b8e1118264a5c348cc2cd52df8e5e496a96ec44f10ee01b296dc90f0eca4b6646288fca5af230c3b252d587520e1a969c44d24054b4605080daa59f04840ac52cd8fb223fa965c17b02b14b2628485eaa58f0a3c32452c58e4e1d9a961c2a707e54b0620283f2a57f0a2c1e152bd8fc620e412c52bb8a3215bc8cc92a38a86228c45a52a185560fb294fd28f0b3d4a5e05080e2908f1f8c4238320a3cf1a4c8f35203a4063a82949c243070d4a4648e92331d414a3e9048798a51b1a643cc528184ea23e251bd2330fb228da93fc7cf0ff149d605080dca4e31b24936c7550f7149ae3648fa6a4cf1b243df525d8c0214ac45088cea4b71a5c3cb52598e4a490e34b9223247748243cb44d5895613548cc522b8d8e3e9a911c519243712a42cd521988be1852908c6c70b6e1ee226ac8b7111e1352903c28d0c914816255859aa40714ac44e88b4a40300bc0ac51fd825205628f7c697249947ae2b0855f0a3e05628f3c44d0c014786146864ca3b71d548ecc6c70f71223644688a30a85475607f80e0a39f0a4c46e44eb8cee13aa8e6c43308fd472e1e388d2a3830bb446e51b78f9a1f5a8d7c56f0ec93a862549198900700dc401488b894e222a441c78f110521763c5885c9c8f0144750458d80e61632452c5f1114928de3c5928e94370c4c90c491b808647aa487c74f24fd24263c99270920f1a2c91149038516473a480c5ab235d23ee20891b691f317c472348d78e22235a414c795105113663c884d891ef012c8f047e58be21f92382c7930e0923d63c68a1a91df1d6451b48ed82f60f0a475c40f2421238e3c6925886ef0a1c1bb48d1820a47521f0c79107c118062f78600827300e409c46158be2185211dc03b047508de01d8236847300ec11c4235807608d2228c03d08a1113e01e844e88a700f422940b5806e02d2058c037016102ce01b80b2816f00dc05b414f8096053a0a6c04b0299052e025814a827b))) (q (q (ReplayFast.packedGroup 6 0x50169549404aaa3012c93c554f886a1162aa6c3710491552e147864a86e7051c1b9837f0e4155262848a44aa8f013c01e9545890a49e29ffc16b27fd027604e809f0d09550e2a8938caa83132c062540f893a503aa54c27d295154fe26380c48fcf00e43f3553d807205bc24787e6a5a3077496840b5812212dc05a54c58d3e53129c6c17d271954ee01f81030119136e26d953989ca1a12915c6c70f810c0e2de922a85f70bec1818684aa6f14ec0a65535822a0d8c09c550584ea5412a99c60d23f554c602687e38fc6215c1db552f82ca046c74b814aaa5b530409d552b8252469aa94c279072e0edaa93c4e708f55496138821304714ff60b193fcaa47028c17d80dea3ef07e48fb813aaa43124427392f0a37f04348df551f89421442a8ec03d091a49daa8dc49908ad546604a80c2aa2f028491655118cfa5442a8acaef1596104455a4e6d9cca3b9479e83651cd9544e0748e5aaa230b7c9f282dcaa1f398c0b78ed4aa1b12dc07980b6aa170d840b68138aa13058ca83c113029554161ca83b6aa070d949d855018dce19129dad3b50c9539ee0b9816b1cf543368668268a9ff010c01f82dea9fb03bca7dc09301614f962fb85fd27c93996a7d8e7106be3992a7dc36106c63ba2980c42d26014f061e293c1079553e601e803b1dd53c5e1098f16a9eb53d43f054f781de03dc71f54059cba5012a7ace5d027d53ce01c803d1ce93c36387871b0abe19cc33d84e91cc63b447668ed529923c3476c54f186f652d2a77c09901bd153624a854ca9db204c0a654eb8dd24b1aa74c1151419539e041808107995396044808b079936de2d58db69e1b131429a8db68af70534786857aa60314d498054e3984630a42268c1ea9c303bca6fc093016247d68fa81f8a9bb121c3f054db8bee17e4147864b01120f32a5ac5f70bfa52d27a2cf451e8212dc71954d982ca0532a6bc87310255356387871b0bf217ec2b2856309ba11f2a69c4a30c95534606784eea99f19942d054cd8bee17f41448248a4bb1a4c226925ca9973e1c2948fa0a9933b2c2948ed4a98f138c9f654c586621baa2a6c5f90bf6153423f54bf8bee17e403b80750c9152ee41987d6a96b0a1c1244f8d9d863ae41b18e629d3b3e347ce853b1d3952be14783c2a88317dc2fc8089010e1922a01c6a70e824872939c49724e5016602580591fdd47fe8ff857aa603123c2628469260213f28eec7e310ae4772730c489085a14a4236857f10fe22b2305c17d280501760be8555092a164a02cce61009e406ca5d80592032182ca5e4059a97e3fac027901b295e155481185311cc201347ff852900b225eca5a85ff23f63ff41b1900b0ef6510202cc5290a62001402c805d06ae530e09e94c1901622bc2bd54bfa976013c80d8e61009a3ffc7c4873b0e7a49ce1419272a97b10cc22c54bb809e125c80d54b9836e17aaa5ac00700b201742bd845310e622b2312c62504d1157631082688ab315642ae87209cc301347ff804f2036398472f94af0ab215743908223296a52de1418268a96b013c80d804d0c423ffaa59c1ff104652c672e8138a95f01347ff804f1e26406aa56c28104d152ae090817702b93e260bb8f88a953086c12254a786a20abc1f654a5a5ca189aa51c2890c2152863938600a93f03f4968549d80a601440f9549b831614642d15499889a51c297ec5170b564bf2a4bc74d2439516ea2d88fca6a74d4c9115495a5ee1e9aa48c5192921243e2f8890ea92748242d054918f2e4824902548f8d8e170c92a548d8f2e522e9668764a91311e4a4085690c4e469c141802d04c94b6e35485f125b5521e0bd815ea90b231448554839226232c367548188f21d7c2af4a178e96285aa3fc6a105b924964308925243951f6078831d01624aa4421547b8eca4b6430a5479a43a197c1ee54779092230c479836b0a4a1da2a3ac767118623a29d9c2090b1217aa984c6bb1f4d4c1e46e87eaa5934ecc90e463d8b6e4c12105c20b25910dde98384570866157a1b7c7590c5618f43c3828f0bee476c5248a3f11da0ddc1b793090c2151ce46688b6a8e3180425d88899112233aa37c289049951b624e845ca8d70d043f454698fba24543ce546786221b4296ac921123e233446186030ece089c96a546584861a8416c48c99192239aa31c8c911fd51866e7921ca8bf0d3c0a18388a8bb232c368545b9b9e1e9aa2cc73107f61e629b4c79526d1515e3978796a5c718d49718626a8ab190c037808ca8a704ac09693bd8ef21dc43904153805a009c0a993bca8a30574a27c12d02561c82a26c4690fff22043ff544b81da02cc3f8887d098e11a2a24c02d039e4cb2a23c529022604f29aac64926aa193a386c0f70e1a13f2a22c351055e0fcaa21c139076e215c404544182f60a041e4543f901a052aa1ec61d0aa611faa1dc0ef006e012c08987e6a873060c07e92408db31b7c36c8684a54f4a9c2bd543786f6051aa1ac23108a550ce34e864aa863176c2ec86eaa85f1cf430844f18a5210b422744eb89d613c2a16c6c10f815046a08882aa857113ca14c8770fe94e560439394a84f052ca12c00f04b1508ea0f813aa31b0a3419d5085a10a4632a10c6c9083e1efa842c53f2109507e43b880aa83b0a1416f53e38d164f8aa0dc08b06755066337868305b14b3e0bb92cea82f05bc089853b029d) (ReplayFast.packedGroup 6 0x444016824906ae0d3ca238801100e203493b837d23ca1884724814a86fb006407291d7005a092424b802f1e3e3c840c183c12162192c07b80e90c3a44bc800955509c2147c23d41ffa07e00bc30d81ff22620df41c1475781e644ba1bec163022200b421685290c3e511c1ab82490bfe114c1be886c8c3f0444400837d901a54da0ffc61b03fe40fc0a4802d1e3e3c8425183b52256189430f8249048e0d3c1be8e4907123e4c39d864f0d3e50c2312c1490042006401680e5011a061c0c2911f1c9242c41cb826501d255aa30fc42d02c6012c0a4803900be00b43eb88790c3e1894134955b1c91189625186130c5611b429885928c3f128c0a48081030e447c724839704d2099489486130c520c1c23590010982131c288912e8c3712141da912a83ff40fc0b1803903fe44c41da912b0c3614fc2e391328c3710b4251804b00be04440108019029e204c43f927708d20394260808d030a42c407b912f2a3e1b9489a437d869e128c0138021003200b43c294b106fa192c726935e876b00bca0741ff805a00bc0ff8383a81e44aa0ffd417101e39740b183b5288e17fc1ab824880bf00b4137806b0eae41ac0ff911f04f2439402f849709461274896913122560e0c81f862506ae0eac12485ff07690e0e0ff911f04f2439413a90ff04de00b478f8f210705017e0ff911f04f2439413a90ff04de00b478f8f2100be0e0ea1a838280bf07fc88f827521fe09bc016805f04d10ed6294842d282e535c229405f805e07fc88f827921ca503c895903f04ea43fc3ab906b00ce184c310912d00be44c4312853b076a398202fc02f03fe447c13c90e5281e44ac13a90ff0c4244b4216802d04de186c124862b0c3e184ca04903f0eae41ac031805f1e3e3c84a608593030a42c4ac787210262561aac7c1ff223e1d5c835806300be04bcac3d08b2a5e0eac8fc54c18eae41ac0358067022214c42368881102e053248dc1852a75186e01781ff223e09e4872940f225640fc13a90ff0eae41ac1378357069e0e248f2891b0e761cf4310861b0c9e44b434f8625286244c21bfc02d05460992129c60f0c9507fe3ab906b04de00bc0ff912d04a60d5c1a7837f207e53041c6940f2256189489881872ab71e141e554c186fe40fc129834f06ae07fc896875720d609bc017837d0e7a116c89586252262061c8e8437f84a60d3c137802d1e3e3c84093837f2ab61c8487f94358c3e09a2312c53b00d6019ca2385292981094e31281ff225a1d5c835806b04de00b40178f1f1e425004898853b286a17fcac3826921fe09c4872940f225610b4ac7903f0a52114c4368879101a11b41299416ab1f05fc8f887730791561e31583c4a86b1d5c835826f005a00bc78f8f210492439413890ff04d2184c30f91f1207e50d4ac35401830e5002a1ac42d00d614ec236887b1cba21bca1a46258ef60f120ffc1ff04a31e0489a41ff84de0944312903f266a07fc858462584de00b478f8f2102fe47c41e4955b0c4a43fa0ffc26f005a07fc953c55d21fd07feac7913103fe14c4035806700c600bc13890e5281e44ac29492a683ff1d5c835806700c609bc10088211046203472e81ff011212441e4912b06ae511a128d591078907fe3ab906b022207fc899853929b107fe017847b09821d5c835806700c609bc088802d2a4e40040a581ff10424ab406482e304a2099487f55918e121c0c78f8f212aaa1cf4872827124e643faac7c26f2b1b061c1e5558b830e557aa1ac06b00ce511c2949434ab0f116c8955533892e11fa3c1c783226952c60c3878526ef128c2c9475784de4ddc88f817b0eae0f0a9bbc121207e4ddc044817d02f244c4ac390b0a6ef09bc016827521fe09a4310912d005e09e48728f1f1e42187ca279533281e44ac21683570c2609941d481210256246c30d903f00d6019c08894b1226214a409e880110f211b4298853502be44cc0f281e326ed52c6017827921ca3c7c790826f005a09d487f82690c3e513ca99940f22561cec251859304de3c7c79085312962447c3ab83c90eb21deca2754b1824240fc035806704de04440168f1f1e4209d413c90ff21ca09a4310861f0c2644b4a27842d2a6611b41ab94b110f51d5e0bd958b025a09bc78f8f212b1a43fc138875721c956360bd958b024204ac1378f1f1e42187cac491d0aad755ac8004757aaaa1d5c1e5558b86ae048481f806b00ce018c13781111e3e3c84ac5944f0e7a1cec32584970942128c24e912d225e44c48958529027a201c43984f1096e3f2c0dd91f72161562e090812b04de1c0c1c4817b0ee60f2aac4c12d005a513caaa9408ab0f05bc0179585022204ec72e882300c60802ac2c5292b07115c8955581805e10ac0ad853108d155fe219849108ad55f607984b7016555ee2eb9134aaf3024c0595577836e40faabac75d0b7a48aaaaec895112621f4954955d2ae7121c234557182ca3a5c0a65507851e02329fdc16327f6541aab7c1bb1f954fbe07384b709964fbaab6c09101ce0312ab5c3072251216e3e1885aaad3208c1005567822647daab2c53f08d1558e9f6841929dd46c614491d6928b46c49e14943928a250c04655618d8e1efaaafc28f0799557600680b2aab709d4138911f06f64392aacc01900420232aabc017003e0232aaac37d06e21c82aa9c487098a13f2aa1c1db2a85)) (q (ReplayFast.packedGroup 6 0x4bc0b5816f216207fc898412f82a60b1c09790e5207e00e402f8021003209440a89131094607fc85882d7011a164c07280fb020e14c4800912f1d2e23dc83581290aaa422c8968095090e4d1ca9f42d7804207fc85884a3058e00e402f8111005a05f40c3906b223e0d8c09c8801100e2024956880d106620bc42b860d2a5244b489482d706fa1894132927705c60c1c80080c908c223da1bec111223e017ca2142d7a1fe39249ef4151a07e0b1c0a9802f08de044402f8151225e54f407b8237837642c20a8c12f02a640fc163802f08de0b5c01380bd022204ec403882f04a2017c2509559046e44aca8e837d05b20a8c0a886110c9e1b940dd90b101d2400450e94ee86fb128435086df0c9d05463858709004e06ec0d790b1026603a40a880db200108de01784590bfe181c11b42d780be044407281072a7a44ba11bd0e500be0acc16c823706fe084c87f4251825e439481f802f04a2135c3b0805f02220e0a128c12f0ec20944088903f0276202442b90e500be447c1b183bc82a740fc1638fcb05ae0df41e4913102de1874088813b100e1c0c02f802f0c26137caac913102de03bc07980e7216244bc800817902a6186c896461d80be044424184a10eae1f9a309c11102de04ec40382c700be00bc07284dfaa3a4fc489543c9858e017c0888021003200bc251877927e244ac26f906b02c604ec400880d0c2602342c980e50a621f9c245912f07925364858461382c6017c0c28e61216244b4242943a89bf128c163805f0222008400c817d011a039426f87e7090a017489644df8252422c0498019094600840be808d00d205ac0b690b1223e0f247c980fd296244bc80085310aaa44b4216944a86fb40fc78f8f2109be058c0b7816d20d644c488f837d289d137e7e582d7207e04440108019005e04ec30980e501de03cc07390b1225e400425083c9011a44c40bc861b225a138426f81528c37187c8354153804e008400c802f09c211ec06e81d502a5184e7e582d7022240fc163805f005e1f9c2418613091a560a309d03f1f960b5c163811100be1f9c241813b1002203401791312b06120c088802f1e3e3c84242848b225a44bca1e83c9289e42c4835860d29b214c4a584449890617fc224860988b244aa26fc61d08f90b5e81f802f05ae135e898846f8a5244ac1dac49d08ad0b5e09790e5207e128c0178f1f1e420b5c835817d28a6164c2ee805d0aae15442ec90b1225a513c899912f02d64fc42628487225612dc38642d780be04440b182d70ec20e0e3c2911f06c60b8609c880910ae0ef216bc163007204442ee90b101de0b5c09c835706c6562c88f42d78096128c02f8111005e2004403880d24ee0b5c730912d090a560a16bc5dd2162164c29894d883ff128c48d418985ae19c4170412fa07e07fc858812f005e503c89585290bba44c2097d03f025e41ac1c182c703fe42c40bc818900be044401080190fce039404684a1225e03ccab743839e3e3c840b7816d2262447cac4837d8aae52c2163c02d076907fe0178383207e04bc835816b0312017c0888027004200640168f1f1e4207fc1be912f094202340be8151226214a41da87e701de03a47e5900105aa036c06e8dc90d961a1416380bc876b013c02692a722590df6097906b207e03dc1da913102fa128c1be43b581ee05ac08883b483ff40fc0b581890222021404080e503fe44bc1be9131076b14a48fb437da07e05ac097906b1e3e3c84a298189025640fc01c805f005a01742c9912d0a62155c2a8804f289e562489987d72812479426288790c2611ba0ffc0e502d6017c0888101200201243f385290bb244c20c4c12f20d600bc241861b225a0ed4895848d091644c4897817d0aaa5564284847a825f40fc02f8111004e0064017814902c607fc8968497076a44ac0c4848d091644c489783c9216247a48eb81871cc2205441c812f2002138423e80df0c26188417190ff1c92097a097c163091a44c400c8111005e122c8978497079242c48f491d71cc2204c3fe880f287a0194013802d1e3e3c843048fcb05aa0df426084d709be4f0c342908b058e04c4097824526ea091a1bec01923ae125c017837c8c13024430451e9891644bc03281630202041c8008fcb012255a4304c06525523974059844702750f260c2810b2ab106260ff912d076a44ac24b903f02c6012c01c805f004200b40178189287a182404080e50fae1c5c40687f107921834858953b021603f47e5912f200202d41598245048e0d3c8f443c9804e008400c802d1e3e3c843c294b11c9a55541e4460982c6012c01c805f003200bc8eb8e611026182493b4e61830a42c40c3860d82220524a6c814b0a623c4c7244609830a42c424b80f701d244bc80084e106fb162423d418983fe44b41da912b207e058c025814900be04440138019005a44c4294837d0c1218341228e6126be475c0c487e703763f2c16e80f301ce0a8c897941520014d7e29481630096017c08880e50fcd39860b1804b00be044473087e69f270204a9d810b1f9612dc8974e61892e006401780e523ae060c85880f701d244bc80084e127f118361be860d207e07fc89683b52256058c025803900be009c00c8357069e090ca238389100e49dc07291d7017a060c7e580ef21610df60ff912d076a44ac24b903f02c6012c0a4803900be) (q (ReplayFast.packedGroup 6 0x44cc11b804f024240fc088805f0fce0df4abd90b082a305440978237024641ac090903f00be04443f3804d050643fa0a8c12f002614c4091906b010e054489780f701da42c480081cf02bd0546017812f0116004c298847b09c24004091906b025e048481f828305120a3c87f90e5223e084c1b1846e802708dc091906b024240fc0978111002644b413e8289051e0544872911f22620d8ca61812f002644b40a89131024641ac090837f207d09f6017812320d6019411b8121207e04a4845812f0106017c088802705060a2414790ff21ca447c1b181512262187c09e88070fe620bc9d8952505661124abc80bd1f950546091906b025604b478f8f21277a0172009c12320d604ac096812f010e022c0178f1f1e42004c2448485226244ac9de93f10b26155ca274013824641ac090903f025e137c87f8281223e09f48728363046e04a4845808b00be00bca9a8801100e21e44178151226617542348013085a182411c45d5809e04bc04180270982133c800861b01b90546091906b024240fc01c805f009e08dc09784df21fe09f48728281223e04a48459535100e49dc041802706fa42c430e81510baa44ba30ec12320d6048481f803900be013c11b880724ee0df485881d3100221e409784df21fe0a0488f827d21ca0d8c0438083004e11a4009846f200203742d8815e89bf187488f8237024641ac090903f0252422c097828921ca54d4097828921ca048c8358121207e187488f836309be40040418027009e186c06e84c1011600bc400880710f220bc2349525085a18262ff86088c3b0a3c097461b846e048c8358121207e00e402f81cf216249e485880f7225e177c89a44df824641ac0978083004e137c0a884cf225e44cc091906b009e08dc090903f0072017c2ea90b101d249e226fc12320d6013c11b8121207e00e402f811109be004c234887b10f239743eb80e901da42c4897813b0c3e179489844df809e08dc091906b024240fc01c8129211604bc02f8289051e439488f836308de49dc403953488df08dc091906b024240fc097808300be044401380e71f9602f409c82b327e908de091906b024240fc097816d051e447a091c12f010e022c78f8f21046e14c4091816302ce05a481f911f226211bc2c94123846e04bc0458531010e048c898859309be1dbc89a44df89be447c11b8531025e022c04381232262164c3b0814900be044478f8f2105060a243bc8e4921ca47c481f8363077250fc42844df846e14c4097808b010e048c89887830b2504c6098940c824704bc147812283ab024430d4123846e14e4899853b225a00bc097808b0a6211ec26e912f091e017c02581d509be422c091903f007249dc40981490222052c1418e4889bf08dc29c91330a7644b4017812f011614c423d84dd225e123ca93900109820754025814900be04449e187fb10221c5c0a5803b21ca0a1c13e8e48846f137c8589577046e44c40b481110c3e04ec400880d0c39187e097837f81160dfa30ec237226205a4088814c8c37039c059423789be42c42f2912f046e058c30d4237846e186e81f84df036e42c2309c42d2ae518362629572846f012c097805f005e1834417823708c244ac1418289051e43fc872911f04260d8c11c85ff08b508de0798fcb09be08da306c81311ed137e08894d9101a20840b281fa89af084c12c4461807a122c93b412f80be0444017812f024241ac02584612162059426f912f0c26400407484d72262186c0838fcb006e1834896861d29b2204c93b84852a3644aa30ec53f0b9e44ca306c461216204bc26f912f09ae44c40c0861d0c264004090906b0222008400c802f0c1a14c42c9954908f51836074957089af187423090b10c26400407484df225e04bc090906b02ca048c845804b00be0444017860d225a546c895803d091a54743eb8813255a135a306c4612162184c80080e909be44bc097812120d60594025805f022254dc244881324ee547401b912b1f96041c306461d88c242c4309900101d2137c897812f024241ac0b2804b00be0444249849f093244b4898912b2a6e5474409461389be44bc09781010c2607047e54613825e0484835846121620594077861303f1186e01080190302127c04646138c1a44ac01e812f024241ac23090b102ca012c02f8825104e1c5ca8e848322620604aac460d89be44bc097849902825562303c4950119157604a953e89bf00bc0978125024e137c23090b101ee048483581650096017c0888f1f1e42181c3eb880d0aba053489685312a6e44c40c084a3277a164a303c02f007a00ec895940f21c9157624b811100be04bc091908b024241ac23090b1005e049409384df0c0e3f2c07b8165004200b4956880d02960534298855d08f6392426091ed278603ec80044df8906121c26f912c8c0f00dc07b81652aa1137e78f8f210916123c895913127e250f439044d7a7860534260853108f511be3ba877d23e111860db812e879347d40594383805e546a1bec0f701d203bc89790011f96078ca6341d586fa124c89780f701e603b48588fcb2002139c0ea93ec86ff00bcac2437d88f61374a93912f01da4002183c82703f10b5e9f68dc92a710b1e89a87770ede513a128c0932af907fe24d845682a7024c07988a92af9054626084c5098e44cc80081e301b904be81f802102a6) (ReplayFast.packedGroup 6 0x12a425e55af81b213aa27ed2ab09f9185e35287430c2d134e25384d2ab5b4abc0fc43c9812603bc1e453a5a74a052aad5c115027152ce08a816b296556a601c803d0a5d569e3a18766ab4b16bc45e8890ab4710748f055a1867e0fd2acfc90f29de1b42acec6a90da155de2f89576ab371694750559989ee1892464c7330d1a23248f355978a5e4e4c09a80ad038d565639988cd23cd564e066810eab231f4c409488991124e4aac7c52b114221aaac5c5f10d5e2372ac4c6af0fbd46be20491c704864dbc949828f093a062405d91ec8ccb1ca48d743e18b4219941f0551b8e52546aab7c7292add55ee354957aab0f113496d5585888204d429755838d9613a28d7c745235d55ee27b86ce917722eca9f55778e9e23ca90cd213243155c68e39537054a55fca52556f8be21d0ca60423d869a08f2aa9c5170d560a6c3c8868d2a7e554c37a86fd117555ae2b7852c91771e4445a88bb11e6218433183e2a8ef1ca4a3b556989561682aa9c4a92aa508f6152823caacf0a8ca9bc5f70d42471ca9b81a0aac7010c01f8188876b0ed4a174437886e0ed20d0c3b5238d04c609881a0a6df1cf49b7555d88324e7aaadc08701020ccaaaac1050179554e90a953eaa9b06a416f55498d362372aa0c28b066510d621a84b0a61f100c98752d984ae4b629dbc083276d15f62f8875104ae15f2a9fc51709521682a9dc68925b6232646486d0aa731fa44635537886a1a12a9ac43508b554b614583caaa531ccc3448517089a12a430094730b41549e35586d08483090401954c3a942530c22b545588325152a91c06d113213f2a8dc7450ade1da2a88c181028d11de02b84770065540e1408266a9df2314472546f851a0cf2112c26328de0892a6bc5170b413836029805103e138167068e050b4e375a8d0c30923420c3aa63d1a70ad1530e24e94a0a5b31d0c352861725b21d9aa60c78f0a2e23c2a5ec3cb071511263948448a94716e406c81eea9431844a518244a4bf1b2c92f5497855610641fa52e1942e14642d492e1123951d634f86eaa8ab0aac7a5544b819e13aa0adc12102b5511ea43815f02ee0e22935c5b324d5510e32f921ca87f1a443968602a87b05240f5533789524cdc98853c1a7820e1a11ec23d044950ee21384232873065ca1bc34b258550d63e287550f7550b6151869f0d0950a624b847aa53f12a494f5415a8ea1b4297bd2f724394ae628692b8a81b5164942937ea8170ebc3a38766a8131904a2a515b8b7e456a9b0c79526c144ce3c6913291f71a2c47d540782ca559a097c0f3025d0dce0bf8372a3ef05ac8fb540182da510a971c71325c54aee3a292ba9cb31e5472c4e8180ae3a02445c68d1115220e2548882924b1d3449253218e5e4c829fdc11b2ae14fe60b281f8a7eb0594a1d53eb8cb24faa901c51724054b4e39992d294371aac50d51f9807247e28c8c3452321462e360918aa7e31a9ca4b4e9782da3a5a59ac49916691e0e0298782a7d305b4a9a455d81da15729efc0ed2a814f6e0b49536816b03b405a53b384e2540a9d8c16b02754ebe147943889e31224278537982d2511a9bac5b52765082e2dc820aa6bf1d0c96244318be610c287fc75b21fd41ae0be906a84a70a24129491b8942246a9a3c0fb2ac54ca6143954ca63f0a3ca0052f184e24ec296dc68929414a9e3359510a52b05fca1b490f8d5e243a063c0e7018d4a0614293aea3eb1d249404b858d162e125cdc68b173523e63a488f891ef058c47b47e58e921f92382c75d0e0923ae3c888ea91a30a2c46851e981fe548a02cc04900b1124624894bca3cb03eca7751e18eb650b28e3c73d265138ee24892f08cdb124c71d42118cda08427d1c21b1f453cc60218f30a37f1b2c06c830e924b10444928918a3230a5c20883dca3171d6ca5251338be2467492548fba62a525a1a7c34f11f544c60b7952ca25f0ca49bc512d90c2245c3cd47778eaa1dda895c20504060232894c5ab0b3d447e8da87ae8caf194432b93e8a1ff1704a1650e585164a52858c2850489422e25086e9051a193a835c55702b915f6478884b073d15e62bc80690af940fe24780f90fad094e24e8252a04303fc06f95231d3d40060358063016e50a422841df8202138c0ef92749f9719bc2774f938b0e1582227c49d27b5001e01e88710e2e001c2274f218cf21a0c2794e9786c604fa730c2e92a313926334867905b12cd60228107011a009422c4845908a209a595c10701792c4614691be814f02a4053868492371ba48f048fb869a00ca46bc031048d22b610d9406886710cca8d48158d2e12a425d478382f2471a3bec75d0f111dde3e1903a8edf1e5498f4757869a0d3c92746e5a586478c0cdc19b033248b2312c4a70975188691386d28c3f15843ac88d70abd18762fd85f90e361c3c2af861b892611f2304cb2b1622169c59a42f78d560bda2eac6c70d921b045f244df8be21a943ef423f847e0892237c7030e260e22224c74f0ade4b6a1bfc68b28b10df614d88fa858f40848c884c7231509f608993fa846f122c21684c52ac905460b1940a825f554c262955c824749dc456858080bf115cabf843509d1004e78f8f21025e022c043812320d6004c298805f22620b1c2c9405f824641ac090903f025e022c01781512b0a017a0a8c48904fa44b202fc12320d6004c0a8912d0a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d2c6d8891112164d7444e88f311620d1cad4866129ae063c0c6823b0faa06f42f98a090f9658f23eac5f31ed6178c2ef8ec51ebe07ec41088bd0f9a16bc51484f7150108ee2f983e30e5236c4488884d0e8e1d841a283fb07fa0f4cb3a87d5106208ec3e58d7318662df41218ef49daf3b5c2ef85af09ee3b3a4e3c345138d36c63cb925b0d1636c2a21c3e31b0d4e8e1eb9306a6e31a7ca1682a3128e0ca454386eb2cc25062984c5b326114cae08993a28e0317ac3ae8561092657da1f1c4110e8e0f8c90e86512c86500c380834528861ca4ad7932b2ce60fecb288b711796358c61382a30d3e0ca469082d928ca496c11393711abd56be208874707c64874359964324964a24a0185a51ace35fc6bc8bd51a7a16a42838aed1ab611e4ad75463a8c659baa21c41107c6492ca0194430e4a1c9c6bf967b9af253063148d70a88710443a383451a9a3474a218d4287c70f8c392891d0fb210443a383452352510cb288d1ca353496c69043e39ace0d143a38411123e2134b3a891d23521e8c3b089fd1a9a1ca49f594c11af22bb42f786630be617d41038d7107c6063c0c687cd104207ec76d86290f9559e635e84ecacef1a9c36753cb91fe23f43ec8dcf2795211642281f6a6cb1af49b2457b82d215eab3ac04d00960e9aa33d46728c9570e34b95c2a8871a5c9b1925b28c216544858dcf2372510ab39c3fd265556463c886b505362372a05c5bf29010e7e395940a84ab1d1c1cf83a10ed209540b49590ace31e4414b868f11b94a4694887aea25b599c2d5912cacdf1c9c3498602acc71b2cb31566d85461afc1948308acd7117c3f247018e020fdc6a6932b8e8e59aa09ed32b027959ae3928656a823084ca088238acc70364185470187ee1ca4b3184110e8e0d1438085171acd59a62d68d50accf1acc2d587aeacc71d1c32b52f78d6616b43d749198d6a598a32bc3450822195c3cc891925ed5996151830a859b0b0c1668684acc71acc5f35443a8860f8a81fc6d10d9e40fc3b2566185124ae2b2fc5f128262532b2ed2131299563e2f7844d2b1d0df635a837cacb7062ca515659832a034c0f756578326055c0f643478bea0d1c3f4547f854e51fab2ac7d926460f543cd5653854e0cca96dc8c30e5217bc96d52f78cae4bdab28c51728c12466485865f2372246296dd2db11e5593e2669310ac8f0084b23562f904207ea42cc85907b95186b1786530cb251843cb564d90920da2ab5c7292ad5592e9ae96498d161e5ab23c073028d4d2e2f7934b2621591623a843e83d3014c02881e8a5f715bc97d5643882a57f29e4c7292791590615e9392a57712ac95d563f8be617d40feced30fa607f29aec911121623cc458935cac7b1f4c76d81fd904e07ee0fd806103f957b62f895ecac770e443b352b191d64ac44a65313a62623fa47dc6a711f558e614d9622ac6f0a8ca3254cfa99e0f8a96dc72925b54a3614b83fd251a4a141ee5549894e5522b1ac72923cd58ce141826aac63095c30b562f8f1623c4479891d12224f2ab16c74124dd58ae8da8a16ac531a9c50b56018f1e1e9c48f9601123957b639485152bd9589e2fc8644ac4b23cc45a859aac471adc25387deab8312acae056218cf20b72b0fc911113a14b29e5d3cb0f2d587697c9480ac371a7c16e55898be25622991d2330fb24c8ca6b5619a4761a028eec27b23b9585e7c481c6a51b0ff494644d987f6136295dc467257558561a1934b28b14bae25592ea9cc303ac73056138eba1c82120c3b50481584624c84e8ac1f010c020838c82b705dc0ad54a588f21d7c36194a4ac1b1ab4899560b87ea1c4c3e056098fb2496ab03c75f26c148f62f886b104ae48f2918d2311d4156163509584ac0b16a4974482b8f9a20ac11a4e4984863922b01c5ab0d015806479923326b91c063c68700abff16a498653198b524c6447a55fd8d6a4872afdc6a727c55186a30890aaadf1f643cd512da36a4812380d12d0e0223cc430891f28f14fae925956f123944b633193ea814307c40f680a101bd136689684d8a4c71afc93155f9a2d64584294904ea85b1afca1655f78ac6158428e847ca8370214a0d55f58b4a4c12a3bd477122145562b79154abe71d742e09254a76f4edcaa04455893211720d0d1c7034211541bb55f183d21ecc0f553a58226058c9d255ef883e170c915559bab364782a35c74728d557b63a293c9a7921992470c49b08b918964708624ab2356440a655e38eba1b242e095e29177145c45d43b5808a010c308424184820ed2af5c41d2bb957a63ae855eabcf107488355e58d92578e20f87c0a5a7145c969556b8a2a55aa9b8c8ab26e15786283925ea6f717c49bd5585848650bcac2936eabbf065c213527d82f649f28d7c6e7235d49ee08a809301de49eaaeec19726d556f61a2872f2b79576e3ac873b0696396496055d988124a4aaebc17329c15756397878b2aef1454abb55bd8a2a56f2ae9c5910b0e0572ae8c73929414b061a592c0ab9f11343124123891a048aae6c41907e1572e1a59496ab931064a5155c782da14b2acbc44d2b2d57162d38680ab87129c46e55c18d6e2372adfc4c50c2956f63a9885ca5b71d9429192daab77015402b8626906f096441b8812ab731a94368423d849e08f2adbc747278d56d6488879aab671d742d99372aad3145cab455b18d2e) (ReplayFast.packedGroup 6 0x1eb451b891c8e031d743e2858723b21c02760c7290d164c4c3324e318eaa1f02444c2711e2d21964088835284d146e04880c2882f44fc822852922710e8e20395cc86d70d4c1fa413d82de045409e43698aa613aa14cd1e7089a2222120d1cb129908a612b8d7a815f361c6b494552822337c577824104522f5c9998c3306823b6c3b083c51a5a13043928a09140a1d1c2d285a71aba081c0578b7d080e4a4c88387130e3e0d4c206829902920e84b04884a8533081c0cb81eb0ac64d1c2c4822d828e071a057c4a70d2e1c943c583ff1df2244c4888887239e21244618f3b1d820dac1b49571038a07ec0b5822d1c622094057871684534ccc61983411db634b434b82410e4a1e2ca088cdf0e8e0b8cb1e83f7080e1e645be89112bbe21244268d7306d208b41148aef032e106414c85a5040e07b40a483a10746105c4328d4f106a145c9bd825a85331a5c3cc890b1226129c3c58a09140a4a7c9ae811f0df6146cb2182992a9256243548d7b0c523602b21c7d3103e0642b1ed41119be2bbcae6c2ab032e5732a2acd4f266630cc1a08d2d0e4a1e2c3a3851726ba496a999cd2d0482504466f84052c7a4ccca2a8aeea6670d2c20284a70d2e1c943c58bd725262df48e785ef0be21bec6b98d7b0e7a4ccc5058a07240a16842d3818b2c0e3572b1ecd2d0e4a244c92d56278d524f8aaefcef907fe08ccb268910a5274e2caef92c284831c94a088cdf0e8e34b492d89131222242c46688c3116209046c0963d080a0d2cb2183a91a9e561c6b9929316fa589c5eb8d69055654fc0c592c0ac871c943b3563d8e4a1d1c76d876684831c94696925b1222230c48988cd1a7e504466f8747073e1d943b38c330ad60ea4202834b1a9e19948f38d5d1ae616c4283873d071252e434e87251a5a496c48588b11222230c48988cd1ad2090434192c1031654fc6a742419a5a10145058d691a7e141c1a586bd0b96353c27484ef0cca479ca9f8d5d1ae6062c23a873d2636517c06a8240ac4f1c94af6c6ab06264f8aadbc5190b4e4812ad7d43f11564c42ab8c7250ed6559e246848f102954c645494fca8c7169c9a9544382261f9aa08c3e3002a353a9e4c2a306521024a3253bf81b234fa9d7c4a911b94e661fd8c32a70709c4a08535f8bee589a931c79524c54bde3a592f6a6531ccc9cc51e78e66479a984c69527054bb602893aea5af087c99452d5a3ae023402884ea86df1ce41b7528d8e4e4b528efc03b2a6143fea31935ea07f028407f81f09e9b1afcab34ef58b765082333d34f0ccd10d605284349db70ebc6194ed78a2e4d743cc86530caa23cc45a91989d9f17c498346618f72477c3de41fd8112198200ac1fd0a2a145c00a8d5089b31f1c6bf41fd8e5207f43a38791068a005426c891124b61e5c68f86532791136639484d90e8e4b5a26cc7290e8e1e441a281fd269600542b78ed70be213646a986291aa9136639481fd068a1d1c00a8ecf0ade3b5c32987971226232c32c85f10f224d2c3c987611aae354c6aa86c10eb63b6c5b784d9078a30941d783fb2b6e10348f085cb1e99136620484d89db70d149468ae1081a16ec8f04ed78f2223cc488925b1a3d3b4e3e38d5683fb07f476980151ab61d1c1a2879127913b4e2f785f12cf507f63948ecf1dae1e441a287471afe3b4caf68d79140227f46958d6715da081c2dd930523c207f420f8bd49daf15bc769c0151ab512fe97684be9d9f0f8c6968d8707c600546ae8db18e52496c48888c30cc922f628b85151bf907f634684a90a2e0d143c8840f0536554c355818f031a4c1c2f985f50bb607f2433c07d0086010403d83cb07091f5606c91bc8c4b129c31246618102144211dd285138d005611d82550029148e9889485129900563308513047600546b187290e8e16cc6b38db11226244444392131186148c6b086a50c2a1d9422f856b2bd1148e11d80150e8e1a2c39487650a2615ac29194811a6656646904661847600546b1875d0f261ca43a383450f2216cc6b3934b0d16357c6d889131222232c479934f0cb2358436091e1081a4a34adb8b7107ee0fec61384d9a8ce0a8cab84015802a09563e39308802b1ca43a385170f220d1445e8db11222242c9ae88f311621984a6b818f031a1e441a287290e8e4d2c6d88911269e1e4c1e785b3002a2b9457386c123c21034210928d2b6e2a341fd82a32a6e2ab200ac7290e8e1e441a2934b1b62242c1a38911269e23cc461884d113a244c465875d040e578c26c80150faa14b48fc8edb0bb63b4a00ad5e30b6619642f986530e5256a43a38791068a4d2c29883e30aea15dc12a90ff260a1034adb967507f600543e6887710ce208440085df0b5e07ec09c8ecf0a5e13dc22842558e8e0d145e789f1081e1f3412a83b1207d13663c983451ada2f446ba840f09b21b049468c2d2ae22dda6d8c79724b61a2c6934a8197860c4c5b44a29875e2e7a45ec5b30e8e1ca428b853107c60d143c889fd140235fc57682072bc62f54207829b0d5634ac254868d11764c1c0c7818d0be217cc2fa80150f9e35e44338823260a07ec76b47d58e8e0ebc1fd93bf0ed108ee1f1823b1ad2145c39483e30e8e0d143c8944326961f542f88d730c5235ea3eac7290e8e145c3c8834507c623cc488925b1a5908ee1f18d690a2e14c439483e30e8e1d841a287912886)) (q (ReplayFast.packedGroup 6 0x359c2d48d5b1ace477c1cd83e3191648c42d58c990e76145c2d283d10fca2314661439bad1a0e6c5ee8d132aba2fea5eec39b2d1a32145fb955d17b92fdeb46839b190a48c42d58bf72aba2f9a5fbcbf70e7633e4b46839b190a145c91885a507a21f94aae8bfe97ef5a341cd8c85246216a45fb4cf9ad1a0e6c64292310b5233e45fbd55d17ed33e639d8517118a34aa676c7412c76492a462c3d123be1cec91885a50e461c2438188c4990b477c39d92310b5216ac28b85a507a21c8c384870319f2342467687e519ae2316b1a925d118e15ac462966b0abd1f963918709290215ac92e439b8e7648c42d291df0e821e341e887232bc25a3c28b85ab0b524d2c988891111860e6c66b8ccd190a33421cdd1df07a24c4448888c31226484c46686910e7648c42d287410e461c24381924d2c6a1f9447c876508be0e6c2b5855f19015a3e66995e1aaba5a345e583d10d221cec391931112262444443889d2bc232e40c58207080a2cdaaf0cbc323be0f4439d93111216373c45889111186244c46587410e461e3428b934b246216ac34885a50e16525c0c594d71972129432e921d2bc21b443b3831107223df463455e19a4e578468d5587ab0e22ac96f568da3be5a3439d83d12d1e4c4448988cd2c6a319ab47d1df2d1a0f4435a84150e795a369188d670b5616a469e8d5b18f248c42d291df0e82494c490891f2426230c4a68c851af1593e20a8c548e7b1d0439e54c79b9e494a39ed64f24391cee6a6873b178e0f44b27925318d51cee8ef873b07c631aa39dcccf2aba2b7a327c6cb0e7a1cec38487032b76520423c85850b12189ca6382830032556432792b901a213aab42cb150b522c4ab02c45f266f1af427452ff91624bfa918d23118f2477c9188741266e4c34637533798d648c68ef83e32462333cb0292312d0a0f443858d1d1a864cdc910818b24a6525c5e356059a9a48c6b4291df0e820f4438487032d1a34ac6b392d32c0a48c42b58d5b0d5a1acc2da855f1af211e469e568da3be0f443918741261a1a441f19363081a1054669939f17955a2e1f18c9aad131a548e75685ad0a2bb2b43c18b26395a1656f91df0e824c34571568388ea13a2b40c5b119090c6e18d83190fc552ee35386b517dd097ea5d825eacff494c63b465787fa195ab3ec293078d4e268cc87dd271118962268624ab830a6cae0567ba51e1a02b37c7c70b7640eab2dc4a9260d595628b844d0a5d58762dc84eaa70316ac8d6485f8f1a1acc25388dd10be24849c083dcabff3a84aca88b6a98f1c2438194c70abd57a63a68c76ab7f1d2caff55978e9a44b2a44c6a70f595216149831305ed4c8ea0d810d0a214baeaca8912a577479c4558798a3bf0f4439d8d4b1b064c4448995951a5147764899310a3b356fc3674b838b86476259bc5172b2d0f4639d873d07a235ba584c74d0cad0f461e8873d1a890f465c1890b1b9e2c241e8873d166e2f32642c7230e1258725c1cb8323be4b7c39e8c849707477c96f873d170650dc0cb8af897071c8c39e91df25be4d5c5c14b098e7a477c8ee8d5f1612062c65c8d2296131c2ca4b8ae495ab062c65c499dacb632e21e8d67b07a22c2439e86c10e06267456a52a1892e0a243274b09acf616dc2dd85b30b4a477c39e8d5f16124bac59152198d16515a8eec73d15a935b63619488997354fc435d20925bd1126370868487a30f44224873d10d6242c6e78b37a4a631c2224c4492cf52a563a196512496595448e444987a2477c39e87230e1235ac3a186b1152a1aec3638d6d1a6a11246a985b3166e57a42b59660966f1a2c22f94850c292a563a187230e121c0c6af8b370f8e2a546b6856b0ade1a2c6a987970b66157c90c8912966f1ee490885a50b6634d495d8d52952b1f1cb308d6c933b495457243d18e7a2f3454a83d10e7a26749cf91dc933b477c39e87030d921eec3e38d6b133a35b254ac3d10e7a2a5456ad66f19a92a5620d8d7287a30f44206873d1ad6492c48e87d910d7477c96f873d1a450f46b3e83d110d61cf46af486b8e82477c39e87232ca221ac00a9655123a492c65c486ba3be1cf4391886b166e2b54926930f0d322a52435d1df0e7a1c8c385886b2496493448e86972646062ca4b8ce890d74e7c66b43d18e7a35acb3e873d1abe477c39e87230e160f4415592a107ea0fdc0c5879b121622c443543d18e7a33543a091df0a2e17c43c5873d0e460f44488890b26f622c41ec886baa7e348a1e8c5170f161e5c3cd865507a20f4c43587dd29ad59f639e8bccacf71cf46b95673802a335ab37c01518e159863a1868b291959363458617290b52143cb563d81fa036a3d3c6b30b561e9a88fc5a9223e23d2a13c4ab284d562620e85bb0f79477e39e8d70990b33a400a8c84a3bb32f400a8d1497d31aa43558be8933b1a2c3918797290a1d0c352861508be185c39e868b0be21e2c39187090e061e5c9f189131222242c46688cb11861b3c3b386650eca03e4243856b0aee26741c992db0fd2172c28b855f1bf12676139804d0e7a0d5c8ef943f133a4772a39cea128e64ca2ab8c6c709d148ee24a847e94db1a5c37b86ed2476486a098c69f14d9029e0538130aa0f042419e54558942541aa13c6b325c14d762e191daa6671d2c93753138b4e490a94fc5a92485472e3a087a69e2f0d0439b88f09db7) (q (ReplayFast.packedGroup 6 0x19ec24b84e90c8d38060e183869baf17dc2fc8c8b810a020c32448e98bf217ec64546478e3617dc2fc85cb237623a470a8e171ba6191c700868b2b3d23a64748e191bae1cb4b1348e98d121a9436888e911ce23543ec93111bb2243c70355b3834e0fca6f4cbd706262df26f0cde11b86169c6f442c98bee17f4164958f850a091aa98cecb1c723abc077816b2a6154eea2f80b9245954a63c384a3240d545e0949516aa47155427454c78e1e17dc2fc87070c8a0a0c3c394bd89461922a45c4a119854da610a960f26d151e62d987bca6eb061c0c185b526ea51e40f884e10ac151e60449478a8f712a42558d1aa8f3061cafb529b893e4a6aa1fc68b246d50a65e5831316e14f4689e90fb05723f929b9c0cf2896042c0f84fcb8cd23f2a4edc9db13fe32e44e85321893a017a981c37907854bae28c93d0a5b71a5c392948324b549fe32086430119491680f84cf2311463e3929660a04b46548c784c72049472e35991caa4631b043ad95baa42f125424f84e8a3631a64b3e4fd5808646c27e4c4950c161554017847a85033f247ea828104c9477e1219206a3bb49fc06251c993b6277c046460780ae181a8e0c7332b1d46ae0ec952aa3473a1c47242f58d620bd2899c6ad052e1a6c899512f8e62490a47cd24b245e23e2894d595124123963a788e4a0771d243d74ed38a2e4c0a279c4af01aa13ca682c5ef0d2222e441d4ced8df61bbc37a86fd10b9330e2fc85f70c953006a63890a8f534b7c45593288de7244c46693088ddb1ea437686f323551bb690e86ed0f512fde20893f097eb1a2c3cc4bdb8e9a51e246cc627087250a217ac40f138e095c46c82f495a30854456826505020e1a50dc289048d0abe1a882af07e9280610a838d07120a1c99a48e58d5e485a41ec5190b521d2c8d1482b895644a2179c2f32381026e04d80328cbf1bfc378865f0ca221623f2c215008601041c5473b832e4b02391c21528be050c9f091b28b33085403e8043008201eca5e45239596005455a44459572005456743d195a2005455e4391a542189a1a4d67318e5085639183d123be08542cc87450ade0e441a4439b8f8e40ea1a4caed0692477c10a87450b3215bc1e887230723522c98843498e06477c1cd8599072216ec10a856f0e460d2415a86c124a90e46a4782b4869335e46768d3c853b00546664215842a16648ef82b5042a2f6c1cd82550b32477c1e88ad32b0e1f941e891df0b3208545ed839b04aa2b4cac38c66842b0e6c5ed8255042a0f4414e834918ea148c6ba86c12be62ba21a4c29d0e460f448ef85990d224c4448988cd089608541ab86ab2b0e57b49f1943f062e0d2439d8d24869300ecb2696610aee344a14ec39b17b6095410a859923be0f441ab87231afe280463c89fd0d121aac3a38d670f1e145c5fa953b0da2505422288e911ca0ec446092db107a0d1c301834907260e4417a8a1b053a20aa5facd7f05c63a34a1b818b0b320f44a948d2a97b72b841cd95eb0b32193c8ef4ad395a631d2327c64f19a1085610a8bdb179209541cd4bdb8736085412a8c6d0e06477c1cd859917ee491400a8cd0842b2fdc10a85990736477c3818bdb17ea32b492280151a092f6e1cd859907a249ac6008bdd17b52fde10a85990736477c3e38ed318ea2f44ad98ad3802a3362327c01518d913e65698015157d08562cc839b23be08545ea82b52b66356a15accdd002a31e210ac21507a2477c2cc95870b320e6c8ef83d118ce330c00a8d512b66334a10ad1df07a21a242cc85ef06ae1c8c28b93111226244446688cb0c06085415a889d11861db4352964d009a2fda15ac39b09f216648ef8703056a00546348ba318da31ccaf7864e89f316cc2db8d30856b0e6c2ea8703056a33e492a8bb4856b0e6c38182b526e6334466b864f19990ad63848703179e2f146b68bc8842b232c3c586a909564f8c36788dd056a09dc27c91c90429344e026888899872f245e182552b0e2f42225c44b0c0123ae67895b719f916662cc83d11a9a1a443c58cc30bde333c6a188eb178e57048ee48eb8e0623ac1cd45999a86330c6678d4d0736477c1e887230e0634bc90887c70b3223ae67c8ade8b332f1c348878b0bde352463586ab0e8e4c441a2829b1226244448588dd11e646e42cc88ea9a134a1441d4cf98b765792676c74508ce1abca3d4cc3873657ac56f4c9987fa2df2645c49708f932162f7968899071a7c8974bff8f2258e210ac277056a085411a4bf78d221b4436780f9287e09dc300844b00762f74a91476d8aee571c3b6439ba3be0e6c057c0af18f52a5600a8c668e77347439d91df18ce1f9600a8cca8e7734ac1cd8d2d07a2347469087e523c21694988890b11621cec2ce47e5883a2b6a39dc18b26d50f66209964e87370e6c571839b23be0f441ec86b5156a105439e8aec87b30e6c55a91df0e7648c42d485ab0a2e0e6c2d287410f1a0f443918aed15322b7457093110c9e4d2c488890b15ce230c6e78cec87370f648ef839b07c631ba1eccbf723be1f941cd83e3246216ac63491df0e821cec1e893111222230c391878d0a2e4d2c1f19681152a0f6465c8c66952b0f8c54a8c7297ef477c3f2839b07c61cec91883d117ee15bc2d48c8317f7113496f92f326412fde8ef87e507a20e6c1f1873b19022f7697592de918b16a45e547e5a462) (ReplayFast.packedGroup 6 0x10bc66f83ad17ae19f4335840b2532361c2fb8d730d2208a41bf8c32837f361c2fb8d730d2208a43728c33085e337c1d6808f081a2f5c1bc8f3d081606fc1bfc311065236041bf92270c0510be047840d0cfa1c7490543ad98f6023c206867d0e3a103c5778cdf1416281c1d6422998f6023c20683790cfa1c743f28229081e2bbc66f8a0b075b23a41fa422997ae023c20686730cfa17dc2fc8229238a0c24188968106520eb43e592070c8e3602114c3790e3a1c1c700838a811f023c63d411f8dce387a047c45b04522f5c08f808f1416180421785f71ae6361c348831107ee20ec48988cb0c061b9c6c046038bf256e46bd46018bf235ec3a885f71ae6361c39686910f16047c188808f07ee17b466f83451076244c488890b119623cc8dc865f07ba0a5c5be83290da23602217c3ad0cd601bc15096970e1e1c1c1bc87870e361c7438a9409147e06040cd8829038a39da1d6c3790bee17e432283818e1e17dc2fc87072a510a862fc85fd04fe09a208fce910ce619f408f87a90615047e0478e91075a1c741bc811f070230cc15081bf084a19f43398a870bfa17ec069814300650eb608f808f080a30ca1c0c7e513050a861bc871d0e0e0e2c115c67d0ce62a1c38d871d0bf217f42fd91c507020c2c184842501a607840ee93b8823f361c04783f70bee047c203822a823f047c66f422b9ae62df4379883a837f19cc33e87a90611047e1e78357011e102c3c883411d220fdc2f685f70bf2381c22d87c9037e0eac1d68d87140a35ec6b98a091b021cc43a8869110761a9497789131222242c4669213119623cc8dc86030c02185436786d1023e0f74115842f090a03e415091b6837f19f43398a8706f219ac79f8425299a1ea416d830b007e07840df4e0788b60de438785f70e0e1e1c2b585871c0d3d5614b88589e0b161c0af4e9184522f5a732c1e10265387e6eb946e8f5317e42fe94b6811f08a43d4808f1ea9261e619959f1ae505deab391fe811f0de479e89870e3a1c1c70f8e9102ee1f941c492cf024207440f0922d1d8e394c047817101d256b4061417782ee30ca70fc3791e7a17e42fe83991c3d05de2fc85fd02ee387ea5b8f0282ef0de479e83ad06ae17dc2fe83991d223c1470f808702ee09247324f0586ae0de479e8121299a399270fc15903b207440f08eab1d8e394c07495ad2a31261e02980552d311ea61bc85f70f52387c01080731446261c0a38e6c9c3f1ea4372c6e51b0d1ea61bc871d0e0e353c2fb8d73070e089c6c387a91a59341638e87e50e0e54ea114c5f90bfa0b8c1368d05084608a47824d0585c617e411485f90bfa0b8c1368f05084e5a6c1fb871d252617e46bd86b10bee35cc17185fd04da387c5be82931b0e34146b484a91a595a6e33e871d0bfa17ec1f9819f033a282c5038032ad333a441cc8f02ad27022404583caad2316d496756358112022c1e14de99bd23602981c17f2605583e2fc85fd2959571e23e8f7ea99338e472085291c494ed6a648e6291d306740cf922c88b702bc6c2422984522f5a1bcc5f70bf20a3c9da878111d252fca2092c71bae490425083c306f2116c1bd81c10cfa19ac16f833d1f323e1c7228f35096e2e2295dc73325750de647494bf1bae0a3ca209241276a0f0c1bc87810f0a58d2a75d5c71e5d386673f94e91d6d29eea748ea6935719f438e960e91d34ed43c0878511d253ac4d5870f0ce619ec38d85f900a6014402b8a7b09da159451d8f9114b926ae9da87810bf217f414782691e2a26ac70c845b8bee4ed43c087850bf6116cb1acf491a9d386647493b50c820a3c8f6832d17ad26ae2fc8229845231ea474d3b50c821e043c285f90bfa0a3c13486730bee19ac2fd86eb143a143c22c88e91c3226ac8f696352d265a6412b9690ad3317dc2fd93b50c821e043398459051e19ac375850f0bf217f41348785143a23a470c89ab23da3d246f856938bee17ec9da86410f0219cc22c828f0cd61bac28785f90bfa09a43c28a1d11d238644d591ed2d2558d67888f092c6a399a4d5c5f900a626ac53d896f29aa095c52e8f111d0a14ec7854e19a76a1e04339828f0cd61bac33e8a871c32281c95c4e198bf64ed432087810ce61c6c147866b0dd6143c33e8a8723da17e42fe826906120c2c50e88e90e1e1c74383807b078228fc47794cd2d323864b4d842503ba034c9dc569b8cfa1c7420c927507e53866339867d0612102c20c85c91c315a6633e8673150e19ac0df82d8ad2f19cc33e866b065a0c2c08086eaa9d717dc2fc84a129d555660bd955925955a5666f840f18f55a4e7a48bf0ad233d2465253b58bf20a3c2fb93b4ad1f128cb44568d851e522ab44c28d19855a062fb85fd2b1d38ae7788e2b096e3baab3ed39919bd59ce71b8f59096e3d82a65c5f70bf6116a95dc69125753d26a658e7e9de739f47a483631de506fe38d867d0e3a19ac2fe85fb05b606fc05c81ad277159ae98496619182244477c46e59866281c339867b0e3a19ac9cc83ff19be1b945be564f84f209ec771529d8bee17f40218285253a091ab1dc5f90bf6155423f563983360fd2b1ac5291a9d589e9b3840aac1f066c1f955ef8076578613c9278a6ab128c9aa55c79cd614a4791559f84662df279acef71e6a0ae47224e198c123e92703cd731b0e353c6ae8bfb1a59191e2e585df0ce6)))) (q (q (ReplayFast.packedGroup 6 0x6e47918273009a037401c8e39059e54c208fc1b91e46583c7848039009a06d413980c71d9605ac7c080dd05c23dcc19082e91caa0b8c08f8717112a077494b84c10a010c8608f80dd108d0b86139804d05ce211c08fc8551f0d031e0dc8f23018e06d495486e5059e53ec08f42cf8bee17f415982b927c23baa0dcc0c7105a583c78481b525520c8472a81b91c7202441678ecb01620accb4082e11dd50b3e1908e55037238e404880c72c1e3c240da804d01ba4aa401c816b0c023bac138927883730c8472a828b2c1e3c240da804d01ba00e42fb85fd25020414775827106fe0b3c0d683331d5e0b8c04a81b91d9605ac38b87fb01850dfe2fe85f725023bac0638e5d1eb20d940d781bb1d5e3b2c08a86028643031c0da8e5d00a20dfc77583211d9605ac217803f013248b408881c51eb20d9409c442f8072583c78481b506fe3bac13880dd009a0c84765816b0e2e20948f98e3886ff014414580c7255217dc2fe8043296a091c9408357056638e4a0294fb02c63abca8b8e928643031c416960f1e123bac0dd8e3905c306f47ac82bd276506d67c080f301ee38e40dd8eca81bb120c06e40c7ac1e031a08fc1a71d5d031e09a80391e1201340638e9302c6191c08f87e1036a3e0407983211c7106d60638e93022606d4407849f09260b847c143218e3a17dc2fe80f901ee3c8c765828b250206e40c191d0836b031c749880f02261c3c38e87150bf21c1c0da8f8329aa3a04170d3db1efd06d60638e93101e23dc12c85cf1f09047e24180dd023e0a3c3c2948a823f120c387871d0e2a17e43838f830912535421740dd8bee17e41908f80818f1fe40bd81b51ee6047c06e8f23018e0b8471c837f1caa078418080db004e0562170c7f9036a3dcc08f80dd1e460b8403f80c7051605eca968053026a1c742fb85fd2502474493f88d086ff1fe408f831f81ce146a170c0c7051605ec0299559011a07440f0803f1d96395471c82e10a35031e2fc85fb010a03fc08681051caa3e0471c80c70982131cae340dd836a3dcc0bd8f09009a00e4339867d0bf217ec188827306fe0c2c0f0815f02b2009c3d980dd010a034407e810108fa3b2c7c08f7f02d6537206ec17b036a3dcc33e867306220dfc18581e102be056401387b31e1209cc08f804d108600e42fb85f901ba3b2c0b587e109060c7caa540dd82f606d47b9867d0ce60c441bf830b03c2056401380dd02be1ecc7848273009a00e438785b110a23e0c8f5816f09c21f842478f8090a316c4339867b0bca548a3d9c70f01ca03e407a80dd1f023b2c27184e10bca47aa1bfc1b51ee60dfc07280f101ea03ac71c8ecb1caa02640e880da86ff3c24139811f036a3dcc0bd804d108600e41bf87b3063e1f840b5816f1d963e0c0e88f04863f0c440bd80530bee17e4241828f258e1e0404686cd008600fc79a831e8f6706d47b98f09009a00e42fb85f90f661f84241954a8f6719f40b5816f1d963e0c0e8952b08424b041e2437f82f6020c1e587811f0d047e0da8f7302f63c2402680390bee17e4171811f1e4609cc1748e5503c2056401380db010a039407e81011d963e040b587e10643123c7c187852a95047e0da8f73051623b41ab811f06421ecc7c343218e1e19cc2fc89030f71047e1718427023e07647658eaf05c252ca0dac17b1e1210340da82e306fe0b9c72a8f2301fe0c84047828b05c61034aa083c3261e0f62190c28b2a5a216c19d41b59e12210c0da8f2304e621447c080f91f0e0c8442ac5f70bf21b343c0864490a33e1c422c5f91dfd191e13981b51e45096629885f90bf614e429f8f8324763dfa0dac5f70bf23e1c3c09500823f07440e78f7306fe3952000c10900020b8c1468f870dce0cea000cf87023e1c3c38d85f70bf2540414683b90dce1dfc32494411bae3e0c250849702ea00041cc83951d263dcc09092cf02ba07942af40019f020ea438e85f70bfa1c1c0da8357000203dc0798ecb1c724a040dc8386823f0ea438785f70bf21c1c32f825907323a4c08f84830c8e5a2490387870dd258ec7c084871efd047e08f8f8685c303a40778e551c720784180809901ca036a08fc2e11d960ea432f8259072a3dcc73a8eeb06c61c74383838b02da53cc0268b9f0602395407488890566047a323c5f70bf2120c3234829ac763dfa170c3a90cbe096473a8eeb06c605b413a86f302220ee4170465f8e3a1c1c164838927c9096673a816d04ea3bac109836304b220cc42883b6836b09d49f28eeb0426096441988510cbe3b2c0da88291cea05b41db4829a7ca197c0db8eca8cbf3e0407b81711dd6084ca7c8275009a17dc2fc825910661f5c241865e836b0d5c9f28eeb06c606d21dcc7610bee17e4a808f8680033e0413a804d0772214442a883304b2000410992771dd6121c021828523ae3dfa379c399072a3a4c7b9817903a205620dac35f1cea06d47ac46e5837638e232fcf870c8f0a3437386488c0705ac09c4601ad020acc058442f9d023dfa1d6c2bd25e10dfe2fc85fd05c60bc41368f08863b05c407a884506390de607480f51c9d08a64f59309129106fe74581211cd5023e57783ad0452023c20686730cfa2f5c1bc81bf00a2015418743798ce619f42fc91c527ca0c220dfc2290dca31ec047867d0bee19ac2fc85fd037e0e541bc8ee91e0643344c343798452) (ReplayFast.packedGroup 6 0xfc40c58850908f1f1c42348558d221a644a848478e5e169442385b713aa58644f3485193b6279a423c043008a1a1c3088b9a908b470c18448438806236a41bc6991ea9146e04880e7023e146a3d9c73324b915ee345924c8acb015402886830cee0c3a27ec9330b5624e2270c1d5098e13f21bcc10106f10ee60ce8353292d0de624984e10a2106fe3a8965e835b1a4ca4c40c7818e460c263917e818f133c265917c81371d0439793cb0ecd019603281c100ca06bc032800f0e361c74099809b018e392c07680eb1da2096475f40c78376019204dc03f0bfa17ec0634065813601942ec80f3001e3b442f38f9880cb026c079800f0e1e1c6c03285650ac616c440481ad1da1019600780650bc2177c76e4065837e026c07380f3001e19cc33d8ed11d32396c7ca82070b9a3e5c274806501ca0de493a8eb0837f17e42fd95328137026c71e81bf001e38a41dc85e71c890ee6387871b0bf217ec2b1953286f314e400085f7023615ec591844d15e906fe00785cd1c51026e713809b037e14fc7128113000210b40078e2908820de42628e3f0bca53249fe41bf801e38a42e68e428137003c0db8e28801f026c007825929ed003e04d80f70bee17f401f92810f660ee40e28ef101323d840d78eb1037e003c73c836523f106fe3d983b900a200fc04c81bf245920a629c814c86f301840328378901317e42fd861a8f67096404d41bf8e361c740df4259894209621bcc3790299175e41b814a86f3204c43f8468813703d407b871b0e3a0de42eb8f2900a2026401f922d013605240d781bf838204ca04dc051007e026491681bf1d16026c75387b327fe397441181fa8f67014401f8099245a06fc09a800108821764a75471581de4ffc9cb95788de704548fb46e5890e49da06ec0ff01b9191eb07844a8c071b3419e4601851e4902007c053001d17b61388efc8baf03d40778e2e890705cc0b28e9a8897013c0268f0a885f05c47a343b981ee544a1bfc28f23d90bf633985f70cd617e432296890dd50b860b1932a85a7058ca2142598bee17e437492068003532c000423587fa1e620dac399133106b62eb8f98827f3a7409f85350a723a5209fcf8b0a7e3a6a04dc0530252026a08fd3f301610016406962e8003000473a81b71d9600140b98f830bb63e1a002c0011cea06dc76581c11c7206ac75781c3000a3d6208cc0ef27f5045e387871b00a6015c2b240c780a24d62002c0ef000a537a007c1212459001615982bd05763bacb408f22800300040638f41026a09ec13c8f230cbe3baa000c117018e3d040b680011d26044c0078e39023204e40da80048233031c7a085f70bfa0d5c1b183611dd63d64169824a801f00047498113022e3e040638f4102da03cc002813906ae04fa002c11300963e040638f4102da00e42fc85fb1002201c40692770906121c7bf847f0a62053c1cc87a91e11000608b8f81018e3d040b6803900a604640d688070002001472a80490fc220b408f8eeb06c64fa409c8eaf0222003c11a809b1c720af4170409b8bfa17ec01f809a823f031c7a0816d035a201c09a871d0e0e53341ab8389027204540d88eae800b06b44038053018e3d040b680051dd6010ca8b8eaf022a04e41ab94cc800b06b4403811f1e46045c7c080010232014c0638f4102da00e41b193e902723abc002800f2a2e1f8401f882d1c720ae411a411f80a6031c7a0816d026a197c775836327d204e47578111023e545a000c0c71e82039407c80ed01e603dc7918e551c723b2c0008099039e3c2417e80da835b045c0da81ac845709fc17e8eec835b00e408b8f810232031c7a0816d24ee013478480c71e8217dc0d691fb1dd60d8c4ba41ad826a1c742fc8707238a0e2a08cc483091e121c4148f82822f031c7a0816d026a1c742fc8707022e3abc08a81ad06ae0e2c09c865f10023c8c95681191caa47147308f088233040408b8eaf022a031c7a0816d035a0d5c09c880910ae04d438e87070716197c1c487e5023219f42fc9401238a3c24a8283991ee63a4c0f082591d961bcc9d3802701b617a4960926b0455096608b8eaf022a031c7a081ad06ae04d438e8707071605b409c8e5d1046197c1dc41ad822e3abc08a80c71e8205b40d681391cba208c12c8ecb06fe0ee679183b781ea07da1bfc0c7022e3abc08a8f4102da06b409c880910ae04641dc83bc84b317a47c341df812603c405841ad818e3d0409fc363299a3baa08bc117034e3b2a08bc0c71e8205b409a811701ea03bc0748f231c72395432f803f035a01440ef95171cda3e1474982592655045e0638f4102da045c0fb41198bee17e4137827b1e461ba42508648822f031c7a08e230bda0dfc77594cd06ae031c7a081350bda388c1bf8eeb0cbe3c8c13d882510a6208c72e816d007204e409f83bd076e001408c81170e8e1ca438b88f10aea23fc3b2437f904a214c411882d1cba05b401c827906c63a5c09c83bd076e00140078119022e1d1c3948717046a08e43f48695118e112a063c0c71f0d0c863499470818f211406342e183623d62167c091016106e616d840a823f01ec0eb815881bb0c0496840c7826a00e438d871d0bfa17ec06e960f1e1201340da81b91e4609cc0638ecb02d60b847b9832105c60ba472a8051023e0b3c01f80fb013200cc73280da859f047c063960f1e12)) (q (ReplayFast.packedGroup 6 0x271c942919a803b00744ff83fd00fe27fc1fe893313fe005c10a89eb13f21a7439289f50f321aac18983b5122501fe03c89eb0d3a18ac4cd89f4803b27fc00b8043008a1a1ca1788548037006400d801d00fe462c4cf930480f324a400b406f92261e7201fc7c52b11005e4e8835f13aa24cc177806f002e13dc4fa401780f201bc00c807d018e0cdc03f835f0a22005c06f8973007e0bc418986dd05720a047d642f18d360a4c03c806f003201f406383370d6e129c03f835f0a2225cc02080431e56410c8748f2706ce0d941e3954911ce244c369879914f90bbe063806f12a6149c4aa42818032010401f801b00863ee47e28fcf06c60ba414040c7932e25cc037861914fa1cc41778851081a0bc406385b314ae4c4c53140c780f201fc037835f0a22265c00b801901be00fc00e804523c211f406384b71f5e13147d542f1881a265c1af806f0032006c00e807d00fe132c26382f1127a16ec8f0826708fa444a428c61900de29f434b8973281a270c03c801900de01f419d894685df01bc30c897300f201fc1af8511002e006406f807b008201f436e82ef1fd20d8c1e1900685df18640378a7d0d2e25cc398878b00f201fc1af8511127a214417582ef1206588c4858796920701bc00c807900fa0cec793485180de29f434b899712e65034af389c28dbb01bc53e869712e61cc43c586b700f201fc1af8511132e005c00c80df00863bbc7fd893d24b6244c48595c317fe0bbc4e1841d21e918664ff85278d1a25cc398879709ee1a3435b948286bf2114503892d13fe00642e185270dba1b1c4b9868b0c32214420689f90eaa0d7c4af868b0f8226b2428c0191c6225a44d287c113891866037807d00fe186492a452793fe00644af86dd0a4e0c44189868b12e61cac01f8043129206241fb87991222230c1cf898c8f871a2c3e0c40f28191b7603789f48a4f01bc4fa89ff12e6149c36e89330eaa1a2c206940d135a523c49646e78fb2515a36ec9ff12e600644fc895f0d161cc4355898d075e1d1ca0a452780de01f403f85270c331d6c3aa864c8a4f55d44b989ff0e621e2c037922b0b4a27d44f089e7131a14641a087532c950f3639592d886bf1b1c00c85c324aa2564a06898884531d543e2921080df25cc4228a0700fa01ec03783cd003201e400d807f13fe1e2c398895f13f208a44f586292392099c4f7898d0e8601040228341075e597c12b91090a4e40e2114c9f900fa01fc2ff864b0f8226b41af86e70dba08a401f80430c310d7e1af898d10764b341cf47c18eb61a4400c895f0e62503435d840d0f8224b42d285c10b86240c4ea406f93fe2114503863713d627443e1806f0d3e01ec03c807d00fe253c8e4422992925984114435f86be21424d1d1351fa60af4875499b8032257c4a483131335267e2e0847a933700644af89ef135a263417ac29b05e9265e4228a068da3095c47240c7818e405480b84c520250ed646583b50d0e1b42468c21523650d7e020804306be0d8481a48518082010c87683652091211642889fe896b2114a0142c187fe1a5c2f782332cc2469477c891305f2237425a82c08ddb0ff4376485191a221424c9c72f0b5659ea468c8d11319253e4218948926700644af48d191a21d34397801912be279c4b984151265251e203956292670d04b284929842a266a468c8d1042a1d3439780190082010c4af89ad082a57f48d9891d07ee55ba468c34508221d34397965113cd22ae1a08932908f1cbc34b928f1d4121162669648908711343f2431b8a2e44b200cc019108a0c6c421894710a2211c4c689f5135a27fc5fb84cd25be274218dc019108a21444238949131a22ac4ff831b0caf1d3432b48ab8e5e27fa433c6a70da121164288019108e01ec03c8043008a01f403f89730e6e219c45589eb0c6e1ce4308862b13fe27d419e86690ce227bc2bd840d108922ae4ff8949046617bc428884707fe20ec48989111216233442491a5131a0db639b878d0e9a0d043f4852706d9219e00c88ab13d6219c4e848ab80860114468486793fe2f7442847e59df222ac8d245998e5a4d4a18dc94f13590b4e02582d28033214400c89ff06362f744c9431b908e27e41f18b2313fe27e44238741003217bc3c68b9b12e600d677c83ff075e0d04a3b401990ce244446189ff13f21c9442387410ece28144b988671222230c48988cb13fe2e6c34c884713f21c943a08043008a01f403f83570b32267ca17869d0c9a1d9c3b283a90ad61f94389871f006a26e44e189b10ade1a9c36789bb09ee00644d9403582ea00d41f189971252268c2ba86a706361b424cfca43133e00544e0486793fe2e6c34c89f90e4a1e641fb886713fe2e6c77c8972973725244a389f50546211c4ff89f90e4a00fc02186a70d162e6c16d94ff06220fdc9148bf4973721444ff89f90d4227acac389d0964716644d64a05875e26324edd149096e454a4c3c5a926a5260e25492e08b330d2c2cc401980f6006423c940b25cd25d6359949492a31a7430849338bde4ada481c9e12922279a474c68b0f39236e25b81d4908f211c503892d0eaa33e2468c739264d22260b8904690af036479091be908f27e44238851135a00544c64847908e214603f807b00fa01e48e4484793fe281c42881b1273a0aac364841b2c160fd43858407108d2146503841b0556) (q (ReplayFast.packedGroup 6 0x2a062c4cf018900465068529001200447184437886e1c8276fcfe7096e461a76bd003098e44ea769d0250996131480d49ef9f62131c7f140078916001a4d1c9a31dbe27ba765ccd704ae265a757c519254656da753c587247d3a762db95609d37060c08585268ddb0a5c3764bdba372373c1a2841117b5249614b83fd1249005e02880169d33121cab24e9582de05cc0ba902c89db19ec33984ec9d272b8457785a915c51576263855d0ffe11aa46bc60f11ae503a17fc10d0dd2547a166c21b05fe12743078f312a9e0b32748c11329b13a2e3c596149c7b22b41418e3c9cf316a47504223844609a2608c343068a304273bc74d0e921d2c6554e75a12e426425b8fbc9ccb512c5c14e6181fe023272dce5b1f7203dc7d94e5b81e603bc8174e5988263962727c055050602320dfc341037d0d561aa94c308ae393a248c4912c22117210fc21f04950ade15b8e5a97cb1aac35486a517c91426284850501193146399873718a12d962d58b0496b32d642088b6496a70d945a94e5ba1e20ae47ed4e5988222e9a72ad0cf1f864fbc7fc4e4f843e18421aac02f00620d5260acc5706823052632cc1b0682317a60ecc6506823072182c3051b921a12584c73107f62c22726d0ef22860d8c8254c4d869a091a46ac27b24f114ce04083c287df1d1446a88c326f618542998764833b0d4c0ce83ee8ffb1ff437542038e5a490a0f9c1ef03e6080c0ae4c47ab7629d2152cc47189a1cdc6f5423f854a08fa725c093032138fe1458287031138f61c3834d04c9222e2f88467111538e632e86592c490f661ec8ba308222ed2718d57d096e50aa432cd2706262f0a2ebc5f70e721c82005c27310ca1fec06180090016175a717c55103a6056a414c11b1051032626580c89c4f07b49ea81ea8dff0a141c343df8dfe0f7a302c6ad20750d762f7836506ba54e430247e382ea1f8a712c4a92926496a08fd56d0122047a285c50b29a1027604e80bc9c47100ca1b82a706964dbc35082432a99387e189952693fb1e3c9d749e5873254ba4e7c9fd13ca273c44f89d89c0f1d543c34c018e5e300497996489c03126428844bf806e00f4254868d097e3002508c7c914222fa26f2d2c323c60d4c4fc4d6d921e48bc7a84d138d5a119c2d688a49a1310349bf4d05a3e25442186c4150619300628b95a8913f1cbc28b95a9113e221c01b803d0d2e4e4a4c4c2eb13112ffe1cc93a4915303c413988a903bd22369d98365105e201c00c44d18e9e119c35785a70956146444684d0802f005c94d419b802e066a4d5c01713552fa600b927e9737005c8954607802e181a5c1c01725a92c8e00b93649623005cb034a7d802e576a23bc01708ed298e00b92b88f07005c3c14757802e1d5a1a7c017069d295e00b90e4948b005c5884a43802e456a503c01726c1281600b8e588157005c05549ff802e29124fcc017249d27d600b922c8067005c019408d802e02324d9c6b513650c3612b830c856f0aec15b8fc493df3f7415c90f293d702a4258492d873e24b447e49e78f26584a4f0c0170e320d4c1a882a726c90c36472922f25ed082635e85070b6a055c92f80d90d060c341878a2706560cb423991c3041205540f849d5a6ae2da2133c6c90d82099a434c017093e21a24e8c78b1dad1b9602786e4938f1e3c76942c18f160b024e2c34b26d1270e2048d0493831e2c8d849bb8076344a4dcc6932b9d1c8e016872293671d2c88f47018b661c024d8c78f2b8126b639895de934b1cbcb0c499f8e5e59ea4a7c72d129d055e2df8156846b1a6411a48d98cee23624cdc7332ca90a663498298932f1c94b26401982c600624c6c1152a15007624a801c89af09c426b403f8eaa00fa4c4c0e92a3125ce3ae947892d31474b22495f8d4e2fa24acc21526611dbe10a876e92ab0854a2f4387842a0e1a1c6c21507190e2610a83888397072ca4f436f8f260dba4a9c2152519253e3c5934a92931cbcb284225855208924a3c215288d24f63af8d6c92671e2cae1492d8e5651aa494c68d2b31243600b84a3051a4a92059d5ad27bd00660898138800f12dc00387f10166000c00680188dcb03dc3724281896e0a02062c163022614fc06294ec92072bb447fcacb07fa2a3242acc0124b5214600b867d2c7121163af95ba8ffb19a433784ec8fab41f426390808f77015c02890d51fee131c86946f387fa2bb236ed41115d50e2e10a838a8c33154499e455b82f605640af855b289d15a615d81de8a4f005ca2a44698a7e4fea1dac0e90de503163fe887f018a00342344367885a1214229435f891600f407b81710fc10cde07780f71fc9055e00b86cb0ebe11e431387d509e6098c9278e4d02ae15a2178c7250e5e3792177c7250e62243215fc5ad16410a06077957880fb230c1cf407b8d1e0a4c18982be80f305a40a64045802e0a340464043802e014c7a1404181da131c064401d8aaa182c017847e80371cbc94794d6803300f425b848b25b9005e03c80170032257c4d6801d003601ec03e83ca803701e44228019008a281c4af898d0eaa0d14207804107524d444f786c10f021eec2108b8300350106022801912be005c00ec98d13fe00740208043070a0fdc68489c6808b01e44d6401d80f226b400b8045003a471c4f5401d802e010c022801d285e27aa00ec01d1291031eb0488fe80ff) (ReplayFast.packedGroup 6 0x3cfc1ab81cd07160d34136826503f22094429882110f23ea436683351e4606e40ff842b01ba449489080c520d1099636683351e4640aa0e6cf3f0d9a0cd42278fa31f523f0c0dcc1f91046397441386cd066a3c8c7de91f90032415a0d2d06d222903761de827904ea438486f9063018b131474c400d8d9a171c2ed935b24e249b43348679001a03140e681a5201a4e5495f8f3f066a4c148ed901703620b7c22782b301ba17647a0818b0372080441192a904c90f9e254801a84cb0b3c769906715e22c1c65c8b0e839b1b342ed85c723b617649ad800d018a0374806926d0cf219a4938841d039a4e5419a8f41257e0acc79f81b105be113c0dc820110464aa4132435599ae333466884d119a509963e182ce8373435c72a90d8834b042419d8335034a5072062c1b90b8e176c9ad800d201a49b433c8669260a476c80b927103620b7406292970f0a128c7ed85910bb2043c727821a818b49b433c86690f264d6c8ed92710ce606c416e87790f0a128c3aa86cd083a07741aa85910bb23d1c0878e4f04363a345a78f230189086e89a9045224e0d8413241b9834e00363bc800c81c705ac0b89048816f024ca7081f9056620841f3840a801b171c2ed930523b6405c9ad92710d9a17740e385d9001a02dc19a8045267a101c072878520ee1b3419a82b3081a3cfc0718ed31fce07e4825882281c72bc454e8aaf159e3f34587400d8f0a17742ec8f470bb6171c98285910b1e071c93686730cf219a48ed927126b61d543c986cd19164cf40dc800d0436038c727904c84373d1c93686790cd20b6c144821b2099003679f8f470bb6171c98289cf0b22163c936866923b6405c93886cd001a038c7278fdb1f6d003633c866905660b6c144821b001a2a620dcc437089e0f940dc4c8b8bb61d542ee85d91e8e171c2c881c724da19cc33c866923b649c43c9803f28a2102c16d828904361f0c82640b78b2249c464580ff008900367d48f3f1f8607e4410882310f220349548f5529c202c4a8680b7001a427482c909f09ee3a627aacf55062a3eac7f04c8ba4da19cc3aa879328a207aa071c10f1916038c01495d0808b16442c78044818b458c062848522bd422684191190732454a840cd6725a635c283ec0e901de3ec2836c39920fd2ffe8609061073242b21f3c3cf07cd0996881906f17fe449a110c22104c940ae82d90af214e2ffc81549d18e5e27427e2d08d220242dc89189e520d93ede7db91029f87433c7e190bb21123f140a94aa58d4a1aac552400ba27a44648a99083203e03ac0b3800a808b011403a833a8f6f1edc342507786024752838c1050089419e58184f715e53ede0268fb71fa644e4893908f04ea054a1aad46d06aa10da82ec28925e9413686b9083214644644f29152a0974aa41674fb58d0613a27aacf551f69411e5ba95d516dd410e6098c2318060054617500d83b24e32626d1c504460e2a158cc4d07110676a53819d056131366268384856b0ad46a64f219e422baa230c71d0e3611827e8c34f07110d261a48d469e432b7c5708ec115d91f0e7e887c31e410316806916722c641dc062904ca08339b4a71503d9b06352c6948bdd1add11fe363921708fd40e60459038810b02140408592a077128c3269039810e164a133c17d1dfd086e10d82668a9b0a347304285850a3982276c54d09d940de335867d05bd40d616282d10d0940be8e29418a05b19ac33e82dca05319bc9a050278cd258827c1c41d03e13cfe79f8f82a02f12542404e9f9d3e2de280ac4f71a51404e1ff8b689ff7300c1ff8b549fef41c48a1839d22093fd65e2831316d53fa66b58d531a6a13446af4fe7a1aa3fd426790d09fc71a2ca41873117e93ede01c803d006e3eda7a3cf471fc53e0e7c1902702ce40b223fc47f2ae13d1e07a8f469fc73d1c07c80f11f813f6e54c831315193eee27584951f751f0e7e884f718d234f461087c319993f465e18d2b18ce332c3e18c1e9f9f42048a890a113ca445a7e6c68d28193f1613d82732151118609989f4860f03dc025816508c20c1a782c0fb01323c149f64fbda08240f481b827508c13eee3638fb989de3ece27584ad08fd3eae01e80f71f553ea60258fa89f5f133c8a54fada126458c83b846922cd3cfe0b58f3e9f57122c93c4fa9809e01348334f8b81e6039c80f4f87807253d2444ce9511113e1604893de9f0705b40b5816320b90b3e7f282cf203d3e06a8680b101224062730c0511cc10a068478fd3050244e27bfd55701793dce02a808c9eb30a1414583849eab3eec7e88fcd0a7e3a427a3cf4701de03dc7e74f479f7e03cc85b4f4393f246f27a0cf411e8603cc0768fa89e873f040738ff49e8303bc07b80e91f593cfe0b8816520513cd620f81f09e63091c1c54f2b80a203ec04641078932041a36bc20d041e023236ac6d70ca21b52794ce770f5d2cae80190bb208a0ed48474107820e2caa432c86516d13a7e1898bd292972584189894a855b0ab474f830a9e473c8c793cb6909ee2daa791c6cd06262194790c4f717893c2e326923101193c2669595af1a453c16af280de9657555c5954eff825205721afce5d06bd3bf61ec8bd682a7122c0a94eef857622a21bac21506ea1c82776c2cb2aa93baea0f83669c6305c4af742b1856200ca506cab7082a2a6a1d9c3b3074205a43b4400b85d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17bc312504b8e9616a49484e9985523a625c1c21517053bfe0f88eff03dd411e6c9801519012a5654a8d1c892354d4248503b8652599431492728ecb1c943b250358e5e195a5c1cbff0f0d215e0678b828c2f1cbc3928cfe849f1d0c35286170c2a093c22f8856a0674ad42c0502b8e961d3c6bd5025882231ba42fcced10bd0c8622686bf0d3e0ca437584f506410ad615a8d82a03b1c9442a500d8e8257f27f3c25723453f86b458ddc8c4f1b1413186269fb71cbc3988c229b771cb46dd43e1887227aa1efc3df07c13f46b1894ef0e450fbead3839307dd3f3ea7786ce9f9b1c4c3c34fc589564854adb4fc3a2d641e429c916c9f831454a094e8b8e623a2a7dfc2ab2ca5245e35f832928e92186430891711d13ef647681ea8ceb19d433f84e89f6f19d433f84ee9f5b41f40738ff89f570a1c1224e3d9c7a35327d4ca8d15da0ffc5564fa384f651f2022c28900893d5631d86390119087610e958e8ad3024c04a8fb086470aec19185689e830f64577477b893a393a3b9c77b0ee61c82793c16f02713c8677682cb005242c204ec105206a0272632caad15da0fec5654b6796ce3192782d2af27853bf608d93da87a32c4c1e88b269ddf39dc3d54ed38e5e1cb43988c4095f71a6457d4e9984c60c2a087c0bb021d098615482609cab1d04a2d87668b471a9cb1585a296d32db45b9844d16d138f65b683fd199d387e1ed88f297ff0f045ff4b478d6a260a56cc6b30e5a5252564cb4715b22b2400a8b1e9a1b1a7c9284b518cde19dc3754ad395a635f236ecab50dba2b2a1b4c36305722d4217ac36905e92b4e5698d4884c309841854cd198d20ebc6104c498e561ca46244c8b8a9a005c37547ada71228dc32e891d0f593076028805709d50fa61a983e91645306e254913286570cac196808c98230cbc198808c9817104463a483b90761a444d8891297ff0efc0464901a46a1e6c48588b11b9e24025b3c3450686302a59bcce716ce34344218c1a95f3211c5788af90d22267a587c83b099a181257dc69116e52b3e38582152c4d2abe345922911d11886345862111d11576243855c953b0f64b4a8efc9537025405949e1885a121423649cf93f2560a4b4d033218241848528bff06c64e924a5c11b29b1235e38e89e0911303a40fc400781e6001a059c0f701650ef624383bc86ab05ac1aa412da67604b20dcc5bb0371219e0b5888890cb304460e450b8d7a142a064c0ed019120a60b988288e471a3c70f42bf8b560afa12ec27104b913b62028722856f13b415b48518512235a3f7c71d10a11f0e25689688edb1a4c59b45d78d5651722a4c17b26e91386394876c827b00e409e44378d7e4dc21dec0f309c10d5607787ee869b1a9496d432789d60bd427780570ead0c962e08fa680bf126c02f4281a0aa0a048ab42f589d6152415bc67b0ce613ba142c5bf09d50a061b190fc84cb487c9128866848719a43388308839b0c9c192808c832b03dc074901c825b22b4136834d070d0116158824c801b176c2e3800d23b60112006c00d0b8e176c022d3050485004e24f81cc801b171c2ed86cd002601142ed85c7025a004c00686cd0329086e5478ab715362bec5668aff07fa0bd20cad26d038619e43349271066a0b7c936927128360cd433987550f26070c0d58679260a1f0c8ef8d04802700340e0812d0b8e176c93686790cd200340e182dd001a171c2ed81c3035649b433987930eaa19e49388fdb00264b0433040139a0a5444385801307e6240a096c5c70bb649b433c866924e200340c086cd295604b419a941b0356070c0e081b705be0a140f5412d801a176c2e394ab26b61074936867324e21d5498290170f2615ac36681ab038607040db90270bb23d1c3c287791a0a273c71e812d032a3a34a148f2306aa086c7d68fcf07fa2dac2d38b6e84373ea486590871f8242f482f90c32156059c77741959e8e3f140ca81fb10464aa41404195a0b63efc85990b5217214fc25b812e825b171c2ed926d0ce600343aa879303861b343c292710ef2341471e81b70bb206aca5581c1204e4c142208437089e0cfc0968e8d285221947918815056e22148238b6c825b3d1c1328fc4801b176c2e39305077a0034ab0933d03c2086a006c5db0b8e1b34982903b0bb6171c00683bd0eaa05f40ae8793025604b42eb894b0bb24c1480b856b23ca06524a5d4212679065642981951a3501160828044877b252c1de8f20929717642ed85c723b600343aa8f05260a405c1de91db15ba214e76992452049011693880448f871c2c1f9866089a303b407c9002877b176c2e39421001a4c1436683bd23ca4d7481d43bd877a1342005d089001513462e3800d087f06bc0f543bd83760032182c3051c8d03c607880f3227909964d18f26801b176c2e39305001a090e366903a816f52cc1ab80b6843717647dd41cd820214420dcc41d2b121efc3899386832b34f469a8d2f17f634c2006c7850019037626f8cd6801b171c2ed926d0cee4c148ed9017001a03741c4871f0eaa08541c284a30d9a0a24324860f087e090c7d1895926b619cc0dc927108420cd410381c7032a3f444a5821a81bb1d542e385db24da19cc006821501ba06e63c9817d28a103763c2800d037a10240d889cf0bb21b342ed85c724e20cd47a3800d260a476c80b926d0ec20374b19904c81bb) (ReplayFast.packedGroup 6 0x48ec645929d182241c41c380d713564f62324c1051efd112e9ec8f6c877f00442ed83bf02a600443c280010cfa1c742fb866b0bfa06ac1f981c105ba286c1c393d91dd23c7c71b82b916d10efe00885d902a60044000871d0bee1e141c483bf2081054e0e180110bb208ac008877f077e06c40a943bf8ce617dc33585f90cbe0a2437594bc86bf089c0008edd1f323bdc73f8eb71e9e09e41af93e882a7054c008877f094616442e3854d038a0cea1dec71d071600042fb94e320ce3bca19dc0011f323e9472f93ef1c89054e11580110efe19cc33586eb090608aca6380110bf217ec2c3923b08960714000803d1dba3e6473f8eb71c8a05ac0a9422b8f0a0042113ce570456112a09eced51cc63a8c756897b0279066e000803d1eca3aac7338e371dd23c7c781848d05720134454413f800239f47ce8eb51c8614a438a4123800253eca868eb0822f003c76880f91d7d004608b80110e0e1c3c1134117824606ac08b4123822e00442fb866b0bf217240d785df0362128412c828f258e287428788090c3a010c09f8123000217dc50a8a3d089a294a091c5fd0bee40b450d819b1cb63db208bc0110e1e1c1c11380110bbe0044091817f0bee19ac2fc84a104b20a3c9638a1d0a1e298c40480430b92014408b813f03d624da091c0110e1e1c1c09182278bbe1e1a091c0110ce619f42fb85f902460f041df92c10b92177c93684a11ce609649638a8714c5048e73d800100221d8401e85f70cd617e42fe94b50b92177c2508259051e4b1c50e850f1012010c3238065027e52b453d81231f41004600881ab1d09035e00084412ce63d8471b8e53077a3d72008c7070e1e38643c387c5011e1f24a5f8dd72882004438d867d0e3a17dc33585f90bfa3a147728387044e286c1448fd50c92270c16e8311067625544fa80ab0b96035c06991bb259e04fc6aa86ad1aae354c78488c921493b967428011299a3b9481b8eba9dcb0704742c0110e3a386400085f7071253348204e199c3206ac3c08e849d7719f438e83f31f124f640b48ec29d0b3aec70c94f10bf217f42f594ad1d7205a47428e6b00ca3c44128c001007a1f8493c92a91da23a8c1288e289d8700042208ec72ce638dc1e48eaa9d77070470c4eb9ad2252aa741ceb904e23aea735cef704e23c52733cec702e63d9270cce190f023de272dc71d071a19f433582d927b138660d787610f02000470c8fa094f700047708f2f14f639aa3d4cebb04ea3b0a241ce832c9e09dc7724011838600420b4c48302d110be78d842f1da900460e280111e1e3e547888e5b1cf61ea4733804d21663c44000803d24f10046788876100023b5476880111cc5395e02780491cad42ce13a82711dc93e562fb85fd299a102450d4f118002122c2468f949ce7023c21183d91ce53c3e3c090b29cf739eca874e5b8ec200040078e5b1daa3b44008c0111c51399e3b080011c5a3c4478780111ccd42ce0e181c51ef300047d0848d0ec200047d08f991cfe00447224ead800211049da4e738ec200047bc8e7329d23ab2858c289070d3c6e0ba81731d853a0eb278f1a82d33b540b48e829d0b01340258e849de33c3c1388ef08677375c19d4ee184ee09cc77050298ce619ac81450af80ee01d46615029ad1a1baa3edc6bb033d1ede314819e89e34de4a0f84f0871f131c1c7429d853a34ea224c6db08910fae3ca83eb0f6d0926813818920521f6c12450ad8d3a528284ccaad15d60ebc55a4221850608820cfd4330dd506760ce819f00651da63a092c90ed1090e1219262a0eb42ac22d5065a132307a826c415178d0c6e22d906321260c6c8434ff79b0630c41d78c78872b0e547fb90750732442a46fc67111bd0e5e35e8fcb0dd50e567fb8397072a41922b1c563209a1c7c50350ab8e8257a2818c7410e9a40c2854c27704f609cc86d4e4da2b23934a714e9f9d3e35f2826c7030e12158a453c8a72099429e26593c2a14b34bc68e8d4f1a8648e46a6447d805611f2514cba314522f4a818c749198109b613690629d2b31e46338c6b17ba31c2433c155078509b684985ab08b509ae4338e952061020e136826b0052020c06f50a3999a34eca088c68a06342fc0b68171206142866108c330b56309a84fcc7918de31a44808c7aa0db41b45be4bbf851209125d7cbbf17de00545d7509d99b60ebc62a50999a520ebc6335097891e47fa849ccd11a75413624785808a67020c2994c43a09a580a606cc4319ae0054606462186261882846d05b1b0d0f361e68bca871f121c1c74a6da852358a483c90714da49ba2d1c5190b45422628c85171a81421e6118d4b075e31aa83bcd3309ee34827e8cfd1178541b65aa8415169541a61898bc6a0cf419c2d585a91a61419eb348d32879b418c6138d6318de35941e68d609fa334b420a8c6689b3136463c8d791b062dec7e88bd48d6317c435889fca0c7309c63783af1ac937f60c58e2497e737f45f99253194d418635491d8a0bf539ca72828700851bde20a829309561e3c82f86f70df64674b33505f89561e3c902912d116e1bd48e7505b97aa105463c50598e4a592282bc6a72095193e6a0864f1ab13f9e6378d43002a359262dc313179123ae67e8cf11772316c7f388eaa0ab1d3c23385a72b6e3abc45b856f24262f043688c62a09b1f7449191ca970f2e1c1f18b568c4b)) (q (ReplayFast.packedGroup 6 0x1a121f5cc971b7e33dc81a8b8c857f0afc58342418be20a6c120400180020faa121c00104851b6600086d888930004224409d800202723b9c0010ee50dd600083748fc7000468643e980020fa2182c00106091ea60009450855b000415642cd80020b323bfc0011bc91dbe0008d048ab700042ad476d8002279a053c001014d10de00084368e87000459147218002498a38ec00128591c6e00090208e2b00043b744db8002136a17dc00105f50b5e00082d686e700041b9455980021562387c001289d1c1e00094528def00049de46ed8002391a2a3c0010a8d1b1600091e28d0b000434246a580021c8233ec68b2ced19ee3ac8b828ce71a6434b8b888cd716a45b245f98e86418227cc5ab18850e4e27c8b30809b230c345872f0d4a56e44cb918f2b4e4dec139804d0aea1b3c1c985f88cbf34c469b8d3918d20c8c69d465b96262c6c58c8abb06462c5a323c29d18d118766a58c6b0646351a2fec615236a17f230acd4d2c0634f22fecd3d18f21d343d345fb9a9634ec85592fc8bf303e43f144cd899a52222fbcd5f161e35821b6cb0315222aec54f86b30d321bda119cdcb187e32445c585ef04660db43f245ed885a11b22d1c72f262916662d292588abf244cb24449fab4a1402241c6791f69118636391e12c164734341957088972f2c20a8c6e885f000434f91e311b24b94018802909610fbe5548aa324b22a821dfcae115ca2b8c2cc8ada877b0fec95d43b587b2492c5d643b39a4648e469a43819b0631e4a088cdc86bf0f641af436f97aa42348cf43699fa22f2c91c8bc4833b529c0ce435fa49657f45e7435d8c0a3ca435a8bf885b7463c29a82da863b1c94b2489111186244c465868b231e265c1a695b92b4e013413984fb06390cee254868b0f165924712934912250c8e39296491222230c3c586a507de265a16dc74305b50c760ba909685fb23a44858dcf24de4ccc3a68c81120e329a16dc6a50c290b26ab58ae0856f2bf457a956b15e50a8662d8b6e84b334b46c38d3f271e244c465957b1b0109461418c4c84972b5c2088ac4845713dc7f142278e163f3210ecd15257634020cdcb0103362c7a100ce772439066e59d92bb1691003e245800e82d316a42d1415b983a273a08fc0ad1f59039e073811e82a71a7c46b41438d8a3a6209fc725189104f6161821c82471ccc3b641178b0e0dba06bc7470765034e39a835c806b1e2c01a40abac02196c71c408f84f60c72032c5a71d5d004634c86ec801f12dc079957d2556140a000c011215e0002003c10d093e295a000c00704b20002003c6730002177c38785c90f72023c2ec80110cfa1c743358007027e143450e902919861874144800f03560b641c383f320ce4f647b4400f8386001e00085df0b921764008866b027e143450e90291986187414486730e1e1ee41de808e8003000400380112d1d001e000866b0ce650c409f40018e3a00042f181bd036e06ec10689ab0456001c1c492a70895001e008952c8003000400381ab056e3c4400885f70bf25404b4485eb092e089c09e842f1d72019415082510f52094405580110bf217dc32286cd0bfa0804007882314364aa41598122815738cc13a8e2c8003001c0e182b70cfa19ac16e89ab035617f42fd8ebb028600cc055867d0cd60b7408b8f110022000438786730e361c742fb85f90bfa191450d86cd0dd60e1c2e5954b092e157c32380d701a6540c0cd815b02d23b4476a8ed91c52054c7664169800200f493c81731e5e3acc1918e4082b73b842f68ee281af19f433582dd02b605a44818ec2800f0adc00389ab01ae0004220871d04960e2432f92a727b239b47b296731ce214a461a424b856e001c4d5813d01ad04fe008935e827b0044b49968881af19f433582dd0e3a17dc2fe80d70cfa19ac16e80110e3a17dc2fe8a1b071a536a007c0010882003c1258e2b1c623d12003c13d03620adc00885f70bf2540400382c900220bf424b835e800f0b2473d8006827b06c415b822b0b960b6c09f81171cf63c44008871d0bee17e43228f950f8e0e2c241808f08161fbc206813d0676013c9dd89f0827b1c741c58f8d027904fe11580110002110438786730cf61c6c2fb85f90c8a552c24b87c70abe13a4786808f20ce3e5c72184b7027d0b6e33e866b0812533416d42b7838a07040d783810e3a17dc2fe9281071a26ac15b93d727b20da21c0c1c5038206bc4d585f70bfa0e049eb83691436396a1c0c67d0e3a19ac05c82d908c20e041c494cc870300440bd828707950da60008ec71eca39c47558e530a520ed219dc001007a003c93c42b78e3a17dc2fe9281071a004400080b908c249f48204007ac1e00042208f49000d092e1258e830402209c44b85031de1092e000803d00da49e444c85031da1001e0008f991c8a39ac003422b802219cc2fb866b0bf21bac322402187fa20da008c0110bc200442ee802081af0e2412593d901ad054e25b930081af1c741c492a70002110478f8e711dd238dcb3983691e79008600885e3002206dc0dd8f78802300442ed8153077e17dc2fe822b0e3a00841c3928104b2035c00880510b8e0cea010c0d700220084a8883bf27ca08ac0a98e6d01ae0efc12c801100a20adc4bc85f912fe015c2c38f9112f9035e1df822b051a096400884a30702054c33586730e3a17e42fd85870b22) (q (ReplayFast.packedGroup 6 0x1cbcadf964912220da4ae684190772525cae595c907ee0abc23bd65914ce308484f8d312742153c23b8d3686d31cbcadf8517032e592448589110d16299c1b48c6709521384639862b1d290da6b24890b1b9e23ec929840d06d22f2415781ef0eb203545214567a87e065c2b395c91a5d159e3538197178e31ac68e885513063f6c53e8d4084b31a2c3e581971a5a12a46a785170ace5734ae483f704b1159e3978bd70d56159c20691071bd24f8a2b3d2df12262104345826b18661cbc63d92df12224e846bd82f792262334543426b97ae1aac63d81970e7650dc14886790d0637a491e82f70ace28520fec1fd04d6146e6c08d4918ea14463a68cd9068a10444a444e58a0a19ea135c1fd05920f3c0cb8d810a2235f46f9851b2b9a572cae483f7038607141e2890104d63344272451b8a36349a288c1970cb65734a4b83a32b9657241fb8227170a363429996350a2217ac75385a5267e51a42cd465b832e0c8c2bccd270e5e146e5e8885518e90c8e6508d9917de52ec4c188551bb61cc453e8c4483fb0b2419181fd0a36116ca1f85790e5e59244858dcf12f241d48518cb9243e16e406c818b081a07ba2bcc5790cb5146e1e781972b9a572cae481c3038a0f1413584e508b650fc84944e5a09242447eb927b218107f619182c903fa139428d872f2c92242c6e789e710cf319c5fb8cca8a373474a1f86a7120e260c2d285eb18d6333c6978d410822082c282875911f62e0c7ed44e585920c8c0fe8a671a9e34b499285a50bd613d439796491226221c40a844d1222145c63d8cdf1ae60d149a78a7a8457145c423888309aa0ff428d41fd832e573420c94972b9657241fb8227051e52bc2999635008607f40f68ea70b4a0bf4345822b108e267c6c8422b9b3a370c62586a904550c8e19184e48af331ac1f18d4a89cb116c272872f1529139668e8c6b136e1c946a543238d16299c16484e50846257c1ec90c906461cbc4fa96490b4a244c2f588cb10cd0c8e1ec842322f205cca1f86a70ec234741918983041615e48c692b5226e20941db495f9a9e34b463d84a9154a2f5c4af868b1a7e337c27b829b0c4a35cc31582411af52a9639784230d1616e410585eb0a0a2f5c54e8cdf068a0a6c3e0955310b230cc0c583f7170619ec5ff81ed0f3f1c4ca55838889cb0b243cf872f09ca2a564f38c671fa223ea4f3c72f2c92244c465868b120e169445cc5eb10cf13d4b3b44e59a5a1394164879f14ce22e45eb93250b4a17ac9918a67264a16944af81970d1634fc61984f70b4e35743ac89e7080e4a4c2b18227051e219a45cc95f0952065c345873b286e0a4419a8de925be3ccc45c4a159a7e35ec27b86250c5635ca272c2c90f3e16e410585eb142a31ec2dc85eb09ea082c8c6872f0a2e065c3458a6717ae1aac61989e72526089c0df828f1f7a35ec1bc84e525c5279e2548de916fa0a4c77c89e71226070c44389fd102a3cb42948e68942b14141a5840517fe0e241c38145051214223cfcd4f214a16e410585eb0a0a347435389830f3e31ac7ed89b790aa2f1a3cfc67b1a811bb62f88fc48cb734044db8cff19c6196c3538983063a198667e815719ad196e680943f19e10c8e4af868b1b8633c46478be11cb22fdc47d829b12421bbc4fe42c995c60b2457642e588f24c2c8f584eb0cde020437642c995d20b9419182c90eba1f1456f872f2c9224444618aeb15b62ad400a87471596285430dd0990ecd0b2657487c515be1cbcb248911113a230c57582c9156a2b8400a951b026a2b2c1d490990b3310144ac432385ca2ba430d86610b322b7c4bc872f07a2490c2d2930515d60d241918ab48b33166456d868b19724c9496f818b0b4a244c9ce93050bd6232c552920e869b35641a68d548b332bcc589865b16361664982461d8c3a3502330c79f15be2b6c3aa8aa10cc11e7e114868b15be1e7c57a8af111cb169c4d2479f952a1e7c114880995ce202456e8ae111ca3a1cae2461b8b661d7418193050bd607f4249d1eb0926186c90095f695533394670905519ad2a862d29324952b57d499248eb91d6335a529c40928cd265e6cf8bdd1bf115d648e87d909f65922172c2e515c513ee3978d4285cb2bbc1728aed15b62b7c57492df1216373c5658bf715690b965768aef14a6299c3e58adf15b62ba496f890b122232e40c5869709521cbc28b84e125be244c46689110e5e4c741728ac30c56479c56044e19b9e17c43a4924b09be23cc20682912b410b963a68aad11564e84572862b15cd085e92d89111186227448988cb12161a5c4cb918f26f6569c1a684df2b72138410b82750aea13ec17292bc950f18ac8f38d72942b101450a46218d56188253dc62b1af5295e35a8eda94a72b6c5778a5315da16942f5869709ea2b7c96f8913119659dc5744a5395da2bbc9928d4d120e2c6251ecad52639285610a834b0e2a281c2898dfc93eb1a9c76d49f1882a4a424f3cef907fe244c78e88dc9117169c44547f78a0e1fda4e7c1191fa5270e356904a92f325e466549ab99c6366ca088c7e92ff2e1c5b1497da43e57f45e8497b97a659fc6c24979952a34a24aad0471b4123a66028015186d23665668ab7002a2bf246bc5b70bd523262d285ab0bd6141c58148a98646335a41bcb0d0b4e2c9a404cae7156a095c54c47ef98de095c5e547e58522) (ReplayFast.packedGroup 6 0x579c26c81b8822f35fc2dd87c524da1a8c9828229007e1e3c6958cdd18f22f54a3d8d790d1a090206bc5bb01ae578c77a841f19f21f148f0871326ce2b4c32789790c3a32e4992818b0b4e528c32f40d781ae045c6f98ad30b761074af395eb23c22e143cb89110f1e31d46a48d75185a145c9d041178b761f14114803f260a49b46c686a3021f349c34b878f19b231d46a48bd11aea0d1428b872f04c1035e2dd810f01ae347428b872f12f21a2c3e28229260a2f943c78c6719962f0c692947b05ed035e2dd820b022e12a43ae85310d161e3c06b85170e5e227c0bb86ab042e478420692df197257b44898887046a0a6ca06818f031a175c4fe959520860c5418b85f30bea068400a898f2c7e1f34ab385770fad06866b781a116f108d696f89110eba336c62a8b612b0e01f466a81a12085085e355872f0d1608d414d8217068a005412c8d76842f1cbc63b8c73131e085a11accdb1d9631520bbc3a11769035e3458d4b199e27746358bc713b21c941a286ab081e0a6cb24833b122624440c7818d110e175c4fe884d11860c5418b963f01ae05da08bc5bb0f8a08a498285eb26461c0427a81490f8a4d6c206926d0cf219a4982822917ca12a4345878f069a145c397837706fa0a6ca06823d0c4a0e946398c0318e2137c08b9465121608d45aa43a5868a008442c83f704b22dd46158e491ad50df6397851709521e3c5d18bcf068a17c43a888bb274621721bbc7c5176a315466b82570ea206fc60982151c0e0ea41d2928712990d366978ccf18d62f1c6a383450536095c3a8958b109e0e9a105c20b12f21a2c3e28229260a2f9468f878f19962f0c6928d1b05361bb2105c68b0f1e12a4105834d113e0ddc8f0840d25be32e432789131222242c426837d031e06341d086ab05361f7c2eb86f50dfa0c5418b83b52cea263a1dac5f50be658fc3e6856d0ae21f5a1d0cba3002a2f4a1becec119b50dde254872f0a2e1a2c3c7864f06ee3b045e98c771aee1aac14d83450ea63b3a1bbccdb115231521a6cd410a3212a4345878f13b2333c4ee8c6b178e352c1a287530d560a6c39296491c4a4c1c489818f031a17cc2fa963f110e175c3e795670ae60c5418b87e084171a2c3e28229260a17ac5f284f50416520c96f42f7868a098614d82598be2199a11ec78f1a6e31a42f88751068a596a105c8eb1a821e3c5e38d471a5e0a6c445410f8d1616ec0cb803f083a579caf581b903de07b48f093d705de177c7c49649038e244c1fb92131196082c08795f32aea1a8c5578f230d9d082e6338bc31a4a58c4694410f85de592448588b1122610748f0868b0c3a043c32f84f72b8a0d32087c4a9083a0abc8f0878f0d8e523c230960b0e060a44338959509be52846b54101821e359c0878d7f04c2043c1c0810f1a560ddc28b82c9021e098417b8d8717660bf466e825902ae03642dc87590d1a1a9c5d98a6718f235e43a683450be204042ef8bf71836497cb0e8921123e2dec257845f2426271c5219249047a30c2080cc79068a16e425485171d4e082c27a8c310e6e3c5c4e388bb109622140c584bb1c4e11340aa8d710e720402105cea7041613921bbc10f1a99040675387590b6a1e1c1d4852707420404a1e42f784c2043c1c0810f1a56043c1308d871a9a145c5d982f705fb31e4acb8d3c85ef043c13082c91b0e353412c8bb320ae1d842118cdd05ee177c5ea8c7920ae1a34254874d068a2fdc1be8921123e06340c79591109a1bbc2f985f51eee3b247ba9675097e1f340b988a685ef1d642da8761219245e4753820b02e614148c68377226e45c407a84471e4909665d9825884c3043c6b3810f1afe0b240cb810f1b0e0984ae485fc84c3043c69582c9021e299c6c38d4d032e09842da8bd50d1a145c63c874d24a6248448f88cb05ee1f2c45c42f794fa30c439b93a1115635e43158d7084c3423412cd0571ab5043e0878d63021e0b2412c8d6909f659244858dcf19a62fdc63742599ad2350c690872f0d4e065c96f89131216223c6e782010b6a096420c9497294607bc2a780bf08be34cc83b84d284b3112c47d8c6e84031a9c0cb82012b9a1064a5183f720ce0bf2100c44b17e61d2c90e41fd8b4a16e43408d90821f0b240fe85cb0bbe096428d82c903fa172c2ef825914ce0bdc270872f2c92242c6e787cb076a159c62a8867076a159ca1f8c691972062c1da85670e5e59244858dcf12261a9c34586cb01b2497ca518e272c3a1a0c257840d243e15ec00886f50e7e27f41eb820102ae05542398a4316b60734b318261021e3dca100c72f2c92242c6e795bf0d4e080431592bb1951159e39796491216373ca1f88fb17ee1034433899d19990ed63979649121646e46e788b1122656fc28b943f0d160f6421189f511f6487c37a86f918aa533c0c5859703da07bcac883b517522e94319863502aa215a270c4e118d61a9c3458ccf17ee2494208892116da23ec46582a30e5a3f6c5298d4489c30f6468e8c6b09521a9c34589b727e21bc43778921123a237491987d90b421e741eb8cce86d3055c64f42f7859207f42e585df04b2299c3e58d2d1a9e145c39792df19be31ec4888345269e35ec17b92de84b3065c3e582591b020c8c2bc95cd074657241fb8b85132634e2191c1971b320c8c91c95c91b7909663e5819714ce0964a1f85670a2e)))) (q (q (ReplayFast.packedGroup 6 0x333c1ef818b038e3e245248db706290d36316847c8037045c35f87c90fee006c316834d081a09842f5850f0a1a18dc5c18bff0e262fa4374814504a20e2c18482a914350d363e4862d0e5e145c3fb82610bd6143c2868637170619ec57d873f225a56fc9268dc680371cbc5a7840b0036211c480834c80371cbc2d5834d09521a5c3d086370036244c488890b0316221c44e91b902462dcc6799191192508f611982411ad2045c3e487f71a860ddc31683b5085217ac287850d0cf608f469983d70b5a340a214c3b50b4a08f21dad02519a508f6397823c86ef350c08b863707ae2cda16fc2330482045c2118429076a353c08b82410466108c21483b50ce61f243fb8a6705be17ac27a863706ed07f62d2884703f90ed63e487f707b2111c68e862d08fa17ac287850d0c6e0ed223ec5a50b6a0c52239cc6b1fb6195a223c3d90f921fdc223862d04c217ac287850d0cf60df2130c5a50b6a0982223c3d9169e102c8ae44299ad2350c39782f707af1cbc637865716e10d365bf8ce10cae31f211accf117c2323c3e08c3a8467045c3e482410fee065c11a8233220e1a7c1d1943b2586103419f82270c5a18dc14793e71da623b48f281eb0b4a16d46b4835d1cee24743ec834d132e1454a30436d98de0d465e5894d1ac10d3692d8d94846708d408b8241032e1f243fb8a67062e35a431b834d08325734ae5949707ee3b4c38982270f3218b429994af1222242c1e685491092169473b8d4312ea08ca1a6c19708960d346908b71179634cc6af84a710863214613892114fa4bdc6a8434d88960c5c6ca8c9d172636e45f6874d094e2154377919e846b045c12081970f921fdc1088a67069a441c34f82a7080e0e8ca1d92c3081a0cfc113862d0c6e0ea414793e71da64b5c47691e505b207ac22485a50b6a129411a9389062a2f6463f8d891b260c346cb423586da145c1a8823486db32945f893511be10d3608b82410f921fdc1b6842909ea1724287850d079a18dc1da8517069a18dc1da8517032e1a5c223906707ae220c423840d015a0fdcaee8461ac2e07b2223c7590cf6111c2d590a116d6210c69a44478d2e145c4418847015a0fdcb0b8562879b065c1e643b5876a19ec6a28d1d16da34bc5e38c230d66082a214c36d022e09043e487f714ce17ac75386370b4a0ed4397947b08524664ae687dd07ee4d0a214d47b233222dc3ee891507ae103483695dd1df230845cf8c8518510f5e316837c876b350441e94271b750db608b8241032e1f243fb8a671a9e0db42e4850f0c6e0ed41e6c4192b9a525c0f68acf0e2628fc5f443b589ea19cc1bb43a78e5e145c5b98b91089a26e42d38885110e2e64460889d122619ec994852f16a61e821bbcd2d16fa2f5c69f8d7305261adc312436d8f920cee2f585a50c6e0cea120c24115c50bde6738c5f10aa2ef2120c241022e1f2410882f706da17ac2838425076a0e9c31b837715be23fc57c43a78a1a143c28387c9074e182431b867b169e066a1dac71d1b92438a1d3c637074d0db608b82f704821f242d285c9122e18dc1d38adf0e5e23fc423836c874f19cc6a78d2d042f085c423436d956e2a3c32b8acc85ef090408b87c908520bdc2f585071e820e9c1b688c922f50e9e3e484290bd6141c2868f410a1e45ec30486370cf631940cd42f78b4a3d041d382f715bd0e9e2d28d4f074334b431b862d06a33a84aff88b71c2a2ff4b2e8cbc85ef0bdc2d284a927110b7e2d282de846b08d45ef42c19a422dc461388431abd090657181170f9209042f5850d0a0e0b04316835086770cec696435185560e841a8840d074b0e9473b83a70a2e44b4adf8b0486fb39dc28b912d1a6e34c44e1837c874f5a1418a8d1c86a30aac35f821126ce0d44a5b86e90dbe0ab48d043a59a9e182416f43a184221d64afb849302f6187c33686d885bf4c9469642c18f92109c160863705bd0b063e485eb0a0e2bbc160836d86da0dde2d58adc86db109c9928a0d22f50d367e8837c85831f2446482c084830904571423d847a0c5e34c8697170108f69b1924d0479090608b862d022e1f2412086bf0b4a084418b836d1a5a0ddc2e2834d081a1eb21becc672b2e346a1bbc5a50b6209821b6caa1062d0cee4238697042f3a8445b888716fa085c6b94317822e1f2412086bf0b4a084418b85c5069a103468e833b1a9d0d36155939f26ce1c2c38f8351044e156ca5b9635295e23bc23e91a086771a5c91b922111c6323a18bc1170f9216942d88317081a347418a8d4e862f0aac35f821126ce0d4c1a889f9296e11241844315a4423bba120c1170c5a109c2d281170f92090431b82df05824c946968a0d05ef295c5e142df8d3e0a9c20392932752089c96b81af05bd0b061b68d4e848316942d88241264a2c04130ce77261909061208d1c82a7054c9494241953e353c5a38d40847b1d346594235991a36bc0df8c38842f1134b20947284170a4c16041178592040406bc0d71ace035c08b8ef5083e33e43e2871326ce063e7f38cd2822f035c2dd81171fce063cad18cd28343378c6878d7d002a32d20c7c3cd1fce57ac66941178b761f14114803f260a1e2c6908d631a86334c5e58d331ac21a5c397829b094e562c2af40d781ae045c77a841f19f21f1438993670569045e06b85bb022e06343ad86c124aa0ad20c6c2b5032e) (ReplayFast.packedGroup 6 0x56a119c74112920d040fecadb147a2ab20abcadb10aa2a620aacac50e9a252457e834119725a1c5594123806a028400d812302aa055c05e90a482af4134635415582aa4bac3a0840d2bba0bbc0cb82af220e145c27c930d0b4a07bc9eb846107ee4e6c489891102ae0ee405e8477292d055e98687a50a2e299c836869902ae07f210bc69d0fc907f65338ba3213e319c63682930952529446e85f118e5055e20a8bc9173e2f14a5293a1179d05566a5840d2bba0bbc883819721564c342d281ef27ae11841fb879b1216373c4bd80bd0bf5048e0508197006a006c09187410e4a4f2c0aa8157017a572c18d876682af31ac3928bc710aa34720aac7250e82065c4a4833f2586525c0aa8ba3201a24743ec935724b62d5a0aac1970e82252419f92c30e4a4bac1a08155201a215448e87d913a905560cb94970e4a2f0c5e48b9f0d2e0854202924d16222f3a091d0ab1a961cbc0cb8949067e525c63b8d2910aa2f4a01acae3003602841788d650e8200d4206844b273e418c8d493d3122100d601a83a32352242c6e7900d179500d63a083170f2e242c6e7900d243a19643598123006a2fb405e8db882472eac05e8c90806b065c01a80bd179500d65c58be3006a572c61f40bd832e5722050c01b022e063c0fe80a10dba02f420683d921c603644bc9239214502f639292eb024626ac92d890b1b9e08f410b80bc82471c949758741261a4bf44a485a5067e055ca0883430246141c35e815505460ca406c925f0616587433f845f207649cc9dd8f4d181905564a486fd261a16944bc84a90d2e496c65c924d1226062cac881548247145c4bc8c0724b632e420489131222062c443889d0246561464941578e824bf439292eb0466316462e8c570d2e496c926890b19ae373c0ab900d174108ce11985070d7a1fdc11a80d92c3a117c81d93bb19ad08d63a08949067e08d45db8c150d6a46bc39e8ce8846b1c9442a817684671d0497e90a28143352c050824b15ae098c56240a1814210341ec90e301b217ea050cd4b0142098c63b40a18a2e1cbc0508c6319d656fc42a86971782493412041fd822e006c0fe86dc82b7147c0ad41fd831e08cc0fe8d4b25d61c9411a890b1b9e08f42068a9d0412350211ed24b201a08f4a088fe106d22e9a11ec661177108ce0c7823325d608f4128840d153a0824a518ad51a3d0946283872f046a242c6e788b10a2e4c5c2d292eb0e82492c4a4900d243a1bf419f86510cba535c0c58e2704d25044745815501b2497cb0e867f04a2303465582150ab105567138423175a2ea40f7924702aa18bc0678e4e84d340349258cd702ee09460ab864e847b13e485142338e5e08cc11e85070b72036492f84a52b7e08d448588b11b9e535c0c581ef081a492c120825104c71d34130c345129109466608157195d090666b81571a0d08f64bc923907d508ce39783d9046608d44858dcf2bfa494c37c8b5f0042318a11ad35724b625fa119cb4d1782195c5d8421d8a3e098c0ad40a1814233da0fec0bd042e328c20881fc842f0f8c63f9239191d07f65ca8dbf1b361a641fe82970b56217a05ecce3247233c2050d59718c5006e0fe8d4f03fa02f408b8241003608cc3e487f70422028448b871d0c6e1904321862d0b92143c53182350b1a103410b840917062ffc0a2846e842f1cbc28b88652cfa085c702821d10ba40ac3a88cb0843b087467740a184662a7408b82410466108c0fe80bd0f921fdc11e85eb09ea143c28680a10c6e09441fb967d0cf62e0c5ff879e84a309446778d9117be36ac676883a84a31a5c3d08913110e20542268d1517fa374c67689b0847b16941d0421790ca59f44e888472056368a0fec0bd022e090400d87c90fee08440fe89170e3a18dc32086430c5a1724287808d0b1a08d42068217062a347211ad6592cda12c40188268842f145c73b912d2b7e362c5ee8dc483fb02f408b824104661f243fb83d903fa347434b8377247208d20fec233022e090400d8423017a1f243fb82170bd6143c28680a103fa2e0c5ff84090cf61e7a0fec7c90fee108c2f5850f01420f6431b84551f1207f42d58ccd1a6a1a44850940d1789085e3168260817b35a408b8241003608cc3e48211042e18dc204862d017a320c21b81c10782089c1c440bd9a86357c1da84232c6634846b080bd089a1fbc22a910e842f08cc08b801b1a861cbc3e48211042e1c7431b84a51abe0c846904217876a0bdc31b82170d2e1a446d242179796503461341fda2ee45bc2949050817b0ed43e485eb1d4e245c31685a506ba2484637921306a1006e00d8d4f003608f408b82df04661f2412087f7017a0cec3e4862d0d7e0844287850d0c6e2e0c5ff871317d21b7c374814504a20e2c1568a1b00620aa425886d8817b1cbc33987c90fee2d3c20588650f32244c4858887116207f42f584f50a1e143431b8217081a596405e8461031654fcab48d90842f1cbc339821719de00845c442178e5e12a410b84bb074e11340108d14803708f416f82330482045c00d8d1d069a0ddc667841118d50dde3e4862d0fee11f42f5850f0a1a19ec18ad06706290d36120823305be08f400d834d16b211cc667434d88162d3c00d8d1d0d2e12a408b87c90fee0d342f584f50a1a18dc76987991226221c25e80ad0c5a1a5c5a78ed30f32242c8dc88b1130e)) (q (ReplayFast.packedGroup 6 0xfdc02240cd96a21ddc0668243014d033620683a515c5029e56e8a99156a2b9c570830d15dd019623380648063006c2e385910b1e161c2ec87c900620cac608877708460c4410886370c861b6c3bc87850ee21534a3686e10c921ea40f880a71e8223fc10d8fd91cea45ec0e1856922ea43248088f3f016500c600d85c70eee16442c385d90f9208445a886370c861de43c2877117d21ea401680311422142c47f80459d260efa018c8df019a49a40188a9d026251b409381ed035601141588b4f1c99049e55a8903072900c61fb81b103da0efc0cd8127057d00b6a5b8223006200b429086f6819b10942119593019a10fa093c66b0c1102766b992bb1a5901fe03f8d68811735146118d471a3a2db45e386ad041501fe4238d2c8037045c00d82550f8e048c01a800100fe4c1431685c9056a1d6c045407f800200d408b801b02461f1c12a807f0b9214343bb8481013a379c6ef8dc11bde169c932409d82aa027203fc001006a045c00d87c704aa17ac2dd8b1d00fe027615a8909080a04b45638b29167e2d14555856f031901fe2d2863716662bfcaff8b38800300d408b801b02461f1c12a80010eb64c14b3785c900fe2b7a045c09d0e2901fe98285a50c5a4a2c03f834b0842245c0c7897911fe211a03fc2150c524a2c8e9809d0842245c03f843b0a4211ec016812701165a4c798407fa5164c143ad807e813b1d6c31486bb121210bc119407f8c6216943148421122e189c50d839300fe0fdc57c407f842a4f02000c035022e006c09187c704aa000427a85c90a1a1ddc1cd90dd09021c4c04e815b162a06fc03f415b883a350c327815b0b4e34ba0adcd4b24b225e204ec09d03fa056c050824083fb063c202894703fa2c84598856f2109027677a841d031e027420e864f083a169c323409d831e02742048235031e027428b872f28f625e48cc88b7116a221c44e88152b0a11346b7856f1fd1027604e8235a64a2554554409da8f625e40bb9199108e22dc04e9213053a1b44112c3491aed000608b801b0f8e17ac2dd800115bd01fe58d8af324b22c4a000c117003609543e38123006a17ac2dd807f000208f204ec09d264a2d5a04ec3fd18a900062d286bb15ba1a0445a889d0482242411287b50e2a10f411a8909044a1ed438a84050b4a1aec3c982330d3a1bac000809d038e04d499282b684834c9446c423d8b4a07f211ac69f0d8908ce1a5840509da1484018823311be286c96081ab11a108ceaad958f2a5a0e1a112c405261e4dac9b681ab11be4edc4ac41fd87262cc45968af716422afc48484050ade0fbc096818d84ae446a03fc01b022e1f1c2f585bb0b4a00d410a81230d76095431b8e0707822fa4a628adf15c62be40ad88fe806b045c00d87c704aa00d403f818d0eb659bc6a68629260a16940fe8aff16522d149748b3883fb369c7078dfb25f638220c6c7c715da055677a818c80ff00d408b801b0eaa59bc5764035822e006c01a807e82471f1c28388d680ff0554091807f15bd06fe58185a716250556091807f05de1f1c12a81fd260a17ac1cd90dd0a0e143c39f8155037e2adc55e9463157106fe0ad81be82ab1aec3c9815b044a02840aa422588420fdc5a7869f06521c74182902f2cc907f62d2932515b5056e484880882ab27444238345182901fe17787c704aa16ecb378ef50fee4c1486e873f081a10740aa807f18fe326c64781bf28c501fe0aa88eb05de0d140ad885d0a3237745f5807f1b25056e844815a82ab0bbc28b8155037e07f442e834311d2301ca318c0883fb2aa462e8c590b4e211a0dfd04307f631520aac51705de056c0aa81bf0f42244c90993c719ae30645ce86d1182d06fe4748aa882b70bbc821878b06820fec5da909d0afa335a0aac5170f160d0442e8aa919ae1e849d089108247350c0919063078a1f1c12a8b2122aa2cc2091c7c70b76437420e818e814320dc1e885a7088900d608b801b0f8e09543aa87770c6e59bc2e48ed315be2b6c01a8aa10eed00d6637885b006a2424316878b16422ac45968aa30a2a06fa01ac40d08422d9c48b8b4f166e56f40108b968037006c6c3801b1a9a006c576801b18f2006c08b80a10246055401a85070d7a16e41c081972872101439d834b0d0613bc28584e927ae125c0e3814506fe3f541c3415793f25a0c0194035842a145c3a68381032e50e4202873b06965774ae58291081a44b45f38b8f1b1e00d434d84a91e0e58345888dd482ab048c050801b022e0e040aa80bd0bf905562fe81531862416c3a683411a56360c5bd84a927d61a6c1b78d790bde5302091c0a10a2e1d3400d81170f921fdc091819702aa5774ae58a7d081a2464783912d2522363a0aac117003602843e487f70246065c10885170e9a299c0aa86bf08320e8c1559497055e18dc316833f044e52b45268533061e0c241e686e105f61694252859b116a23cc4e38733189d055682d851705f9048e28b8bb305f9028600d8d66806b1d3435a89f08037006c22d801b14ce028401a812302aa2b7c5758ab50a2e4c5c2d284f90e5e103456e8e9302ae07f456d936706824b7c38f891129024dec573415582462b7c091803501421e5400d81170e5e145c0aa874125d613e498b89490b4a0cfc1198abd15722adc28386bd0d2e32e4926818b15864c74961875f0c5211e4a4082e5044a) (q (ReplayFast.packedGroup 6 0x2c2120d04502260aa485d80f71e6e3ccc135913f0b8e450412093f9296620849fd84692a5e47dc956853d0a8244ec1a08737092a1fa444d852b060e09bc1d59127030e3cac14e426b855242ec27a856b0bd609042b59045022603dc9fc882127f647dc95685310a76105c135913a855317840d3908f023617342ee9141227e14e403c880f2552206c0db9045055206ec7e942a9823603c404994fb03220b841fc81bd22690a76853900284d7548471d900309a213049e1426989ba38ea131c37b1345092689a835706ca09247d590ea84a312dc2279138849705940b5906f04874b3c8224241835e423a11acf8b059e3e2c7c04233846640248a884c7229908ce1199005098a401a119c4cb1f5d08ae3ea8fec83333e2c401410186a60664961402d955a00060168c33000230c41038977007e04046178c1f0ad60902016cc31040e25dc01f85bb000230b46188fdb18461e2c4b88c2f045647846138c2b0a2e5924489891111960132000c00118661f1c11940019862081c4bb802d185e000411a42418e8208f634b80a6800330c410389770bb6000211ac7410f4630c46118207183e1a5c613930d21421fdc2b580a6846716ec10f90dd0457107482142238d563f3cb18421f8eaa59ba10dcdf70c0a37ba0f8c64103e2190c36b81f10b0e006a105ca5f14c22904894860483e318dc2c381470b4a07c2100ca71149629a4aff8a2483fb28ac5278a6b2bfe29ca0f8c9ed13d2277caff89d2839b02540c8414b82360e740a541bf9ffe0e647f7419b975e35f20c6c70f234d05de181800d003505a62c3800c82b7118c9dd415589960d520a3c05314a104c621383f0824f254ca01410f8f8a16ec9ad40e18be21d3c7e0890e81bb062c0b440cd82ee2f1a053c7252919029666983fd16e1028664c8cde813b05f49bb402b807e000404e800d15d2171c98290392b1a02142ec933d0d760e6c045871301423f1c199802b0d3e4b0c3628fbb03560f842cc909910a6455c839914f0a7e2c12050d039260a022c86e8adf08420e4c46c89170602240c7dd80a1108d027601f8001207256342e3809d014a070c0d5818126364c740928146814b166484c8e9322ad027656f83d1159256fc1c9402b81c2036c01580a508fd022e25187da807f00b408b85910b0e171c04e803f001a022c0538d4f005a045c2c3809d007e003404585c70b22029c6ae802d022e15ac2c3809d007e003404585c70b1e164405385d9019a31ec45e879501ba1c1cae940dd9a5a12a43a981970f1607b40f58419017e2f5c35580dd1a7e033c046810f18660d048e0863f1ae5043e0cb81ed08322f5c355840d03d634b4345878b080a50e41a5826b17fe51145be93d71bd20cd441f8ad113823d1c7528ebd1e323bec4f28e8881bb169c27b84d4819b00346b440a78d4e029c066818d0e9a1cbc98695bf11f6103420a8eff20ce03645e440cd8aea0802053c6a702621cbcb24890b1b9e0804b148c6c811700b408b8587007e0034577808b15c656fc570403f813a00b408b80a7007e03346f183231be9033601681170b0e355c0168117013a029c01f8d812b7e358a053c5870b8e176c2b58c75014e08a498280cc813b00b408b85870b8e176c04e80dd0eaa08a467c930524da00343518d631b1a043a06ec09d005a045c2c385c7024e05540ad8d4f0b0e056c6b4868b0b22163c2b5878b0e5e22f40cd89cb19de342c4e484a90ea64c4cb248cb917f633ec488890b03163454713889d068e574c29581110886590c315809701b9066e0cd8d5d068a1cbc345878b0ea634b45eb84a923821aac14d8d7304b229ea0cdc68b05c6066c2068eff1aba34b406c8d3f0d52169c27b822a833735741a2872f00421e2c3a995bd1a5a2df41fb93992382073415194651ae5056e353815b1a86063668e89831a81056e397815b11f6159c1da415b8e5e23ec2088415177a56fc5dd415598f6161c35381310e5e59244858dcf18da1d2cadf83b5243d04c663f8c9d1306326a093c5870ad636040938d490a22358a093ccc518c232846568c89196a1cbc2d4898725a6480c1fd83fd1976110460791c716b9027601681170b0e171c2ed856b013a08a4982800d18ea03367018b2f164a2c2c0328b3c813b00b408b8587014e2bbc045872f013a23ec2088aca814f2d0c6a48b2f2b7e2c9204ecabf2b7e2af2045d68515e6241c58a400f8122003a016c62d005901160c5932e80631af47dc402d8036171c3bb85910b1e161c2ec8031005a0cac60880450c6e02740cb85910b0e022c206903f1dfe574c8f4836a8117065c2c8858715f6029c0f595d32956009c27695551da6022a053cafb032e47a48f280ff0e76037c7698027028e022e0e383f70f322444053808b00fe353a045c5f706fa022a053ced30f16419c8508e051bc231ec45e93a0808b011404ec6bd0a9a3ee2022c777014d00b6018801b0b8e1ddc2c8858f0b0e17643e4821111be2d4431b86430ef21dc45f487a9005a065c39d850b03da07ac3b78ed308323cac0e383f707ca101c37b8afb0a261e64489890b242622c41b6947b0b36419c04e8de0805b006c2ec87c90ef208442c885870ee2190c016863728da2fa43c28b510062171c3bb858f019a28441cb933727ae0344740834b043e1dbc02281b1024e268c8364127884e3ea47264045838e) (ReplayFast.packedGroup 6 0x247fc81bb00123fe40db8fb11fd60164012807708b23fac0298fef00aa3ffc083860f1ff901660298fef00aa3ffc7d881071ffa00247fc8057203601c4011807520321214216805906ae0064086880705660aec4398247000a17fc228833d096e18a431b891b203d01660298fef00aa3ffc0838ffd00b2288a086c0572036406424280531fde058c7d8804300322004403880b10f21fcc43988af046a1794811853b0a5213c42bf85ed21fe0d9a083c2bd1119016680c80531fde058c08980091ff2015c80d85ff00b214a42ee902280b33bac09d400980ae406c02a8fff004601d40fa810d020e3ff41228a23056617fc1098fb120fa591c7f581bf203210b402c9001096e407c004826280b3015c80d9019090a0acc0298fef02ca016440193f5096e14a4131901e842704340838ffd00ea008c12280551ffe0b2c002827301ea084c0298fef02ca015c80d8059007206fcaa29018837f009403b8456820f014c7f7816500ae406c02a8fff00e601d401d8271037e406413581c11fd6223412882b3100e041c372901e84d701547ff810d00a63fbc7d882bd111a591c7f541bf80aa3ffc138803b00a63fbc0b280572036016424281bf1f6241f415e87e1111a4aa47f594fd03563fc20dfc1bf042707047f541bf80aa3ffc0298fef00e601c403a807704d5043602a8fff00a63fbc039807100ea01dc0868feb037e41f407a800504263ff4135c88d05663dfa109c01f1dd906fe1ab80531fde04347f58019100e21cc3f98e5d007205940fa83f70086402c02b901b00e601c4012807500ee01640df8ffd06e2084c3f0940f203210b414e85ff26de0d9c228826b203e3dfc25b8fb0853b01547ff8273000a010c80580572036008c03a824725020acc7d882350012422c3c290228427015c80d8025090a503c80c41bf86ae014c7f7810d1fd60064403882f0072059402b901b00aa3ffc039807500b209c410983ad04721b9493b8fb10bfe407c2428b35203104361ab80531fde0594021900b00ae406c02a8fff004a01dc1bd8ffd021a07047d882bd1376121422b9018821b070483e404380aa014c0df8990801312841378489001209cc138900b000a3ff408680431fde14ec14e8529089e406214ec4a1021a010c7f78113226100262448ff902d6047c01b805904ea1f8441680090a5240642278ffd06c654942ff946c8013016408f8ff902d600dc3f0886f255249dc4038e970fce3e1c7fe800906ae0a2405882b310a2093480c85ff06cd09ae29482638bb2408a128c3650031092e1bd94a8849304849654243a89a4f0a0aac113276104d61578a9c81e30e640b293c48177152c1b940b98982419c6b485a71ab902de0748f05111102ce2508e4e800b001485d85e10bba069c10381bb036e06f489f8fd3208a03c40b7908f022a44d47e980b3100a56ac4c6835706ca449c63290eb050e511412440b38fe22074a7d86f31c95001605980b7211e07d4002906f23fa014c0be801a816f02cc12581f5000a41bc0298f39016e53847e981c1208a04d405d80b902aa400c9f680db0546090c0be81170a0e2d443f142438166092c05b94e11fa6055480181c1208a04d405d80b901b6071489a81f5000a41bc0298f39086e0b242ec913d01ee52cc1b08365224e43ac14381cd89463caa0aac0b3049602dca708fd30382411409a80bb038a44d40fa800520de014c07494b306c20d9489390eb02f60a1c04694870b0a006a09acfd315222a4c54b8a8f27ae4b7c99290031226090444395b0816f02cc002906f04860acc09a80b3049602dca59413581de03a47e993d7200502de08a82b303f2208440c80b71fa607149eb913520060fe40e640b783f2208440c811506ae04d4159818b03ea02b40498263038d02ce002906f0166075c8478155208a05ac08a8251038a3f4c07780b684c706441e7840a84a30554822800520de02cc0f0913703ae423c0fa8053226a071c1e981fb27ae47e441182b306ae0d841b288630802449c875803f20bd0556002906f0166078489b81d7211e07d40298f371e6604d40e181c102423e2489a934d1fa60f4c0fd80ef0126334c66e8ccf19962084411851725be1cbc01f88192552244466d819129f6227408e89a30a5a23cc94a8763224d02ce0fa800520de014c8018155211e0a74059826b227902ce0e08fd3000a41bc7c481c3012a09442e391410166132c0b880e704c6449a128cfd3227e05ccaeb83c904a2268a14ed00302aa423c07481f5208a2cac0b581f910424ab49e1829d227a132c76b91412afe171c20b429d800a41bc029826b8bb2006a0aac0e9000a41bc0ed81af035606c40cb91411fa6411489a809106aa05ac0aa81f7099e44f4411913b0bb24aa4abf80b1082e0acc71e424182d62a6a002c2a9048244f42ec913f0b92450429c90bb04d641140028e9084d706ac0e089cf211d090612081c11fa6090415490bb01ee05940fc882110462034954829d2afa44e4abf913b055a4504234826a855b06ac2e3908f1dfa44fa14ec09304d706ac8474241855242ec07b81651e6e3ccc822811304823f4c0fc91f71042208c41392ad101a4aa472e889729b2542400c85150ea60d0478b87370fd21fac473889b04d6400c028801b0ad614ac24584b72a1a1c34281868f2b3909ae0ea831f2ada024425984b9239e))))) (q (q (q (ReplayFast.packedGroup 6 0x493453a414781da13fc4488893255a4aa49e181d5213606a47ef403b804a01dc51190f7007611648b8403b80aa4444138803b00ae45cc028800900a641ec023842d028e591c829414f896e07047ef4147890e03b40b182d300da0e3c397888123de11aa060c5652cf2275a00fc00b01ba24bc02b805110a616ec028800900ae007c10381e9032e26bc50584111321007e8ba84c722e5003e03880751f7e088c199400b81ba015c028800b0b4a13ac429800f0b4a1ddc51d81f1145e16a4518400f80a2015c2d284eb10a628e4516800f04aa051c51d85a500a2014c2ee8a0f146213f456a81ea801f015c028885309d628b451a8073004a01dc51785930ade17ac5078457232606ec76f400b829e275c005801f15160374007894124621c1452d80c11351003e06e81990016007c5459231001e245c53c896d04ae26a2007c01f0c6e2894039807100ee01d47bf802508b2008c12380dd0016007c54586cd001e4614538844d12ae01c403a93d10666107c49a400f80a2002402b84c713de003c8c0401f925e007c316814f01ba069420f89d7033227cc4c8825712c106960058a0a83330144004805700aa44542639118803f002c50580dd003e1c14497401f81ba053c00f40c180a20024039805700aa014c03a83cb0182069423389f2803f01d403b92310fb61aec3c9878b00e2007c01284b1033229645178d1f14aa1c94253869724b6244cac582910d0a1a7c199841f126d0666028805702b6283c42985bb1261056e00f80250962014402b815b1462214c2dd823a82b71aec918879324b2490c9118a3514ea1bbc39688b70d5e24cc10b8a6e829f002c60e8a03029e056c2de81958b8608ec4f1415b80e601c403a8077150a28ac535925914ba16fc4a1414f801618dc0fe80dd0c6e280c60e85bd26ba24c449b8939040624ea005c201001630740a785b91281053e20686bd029e10349c889d3244227a20a7ca651442488494187ab0e7e311a005c20101ba0144004840d00aa014c4eb91ad123e2474461800b02b6053c0ca8199098e420c88c83991351066602b805500a606944d441958e821acc3c680dd00a2002402b805500a601d403b81950c961d9435c8845036a131c2478f8f222a069413a89a1124e1a440cc41b580ae015402991892106446429d81b483330144004805700aa011c02980ed098e130c83f9115034a0f1c0b382ed04bd065603a807727b9056e20691ad123e230c35989fb0e82056c3928e5482b74b14538400b940618a44f98201001627ea0a7c20113f5002e20691ad123a1f6448f88c31242484c10080dd00a2002403880750e4a002c0ad814f05c60ccc00282e911f1056e3598e54829f03748fa840d02b61d2431485ff00a200240298d6d27761d9447c84c708ca05d484181950732066487d8253230a053c436836725be11420a7c80d106650940a74199aa4a4fdc26b400b881a46b448f88c300162482060d153098e453a005c0dd122e056c39287490be2484c35980510012014c3b393bb0eca23e41d491f502ea131c841839912b6065415980dd00a2002402a804700a60304176800b137624cc87d819905963f92100c62d081a18dc100820b143e286450986ad1db5082e1059221264a4a0c523423b927e24c492c8938845729ac4df841312cd088e02a80510d7e0c3a0cac39f132103762e580dd00e601c403a87c700ee1f1478540dd81ba278c2ed814681bb27a406e82231416169c255805100a656fc7a8891d126a48cc103949b03d5037611184ab00a2014c54585ab1496145c0ca8a5b04761f244a08a7f040e03740f5419580a2015c02985ab045612ac29881471f26179c54187bb239606549fd88b28477296c525807300ae014403b8a830b2615bc163422380a2015c110c4eb13ad084e3b9955e81a31d7c36192472b760a0c251858901a214240468a2709d203fc337943081a3128c92382830ebe1b0cadd85870b124e142848e65011a13a427593210cde034449e88ad0e1218420eec3351bd20012091c5c3009a048c3e395608247013420f85c307361d6c3d8812282671b3402641238d8e170c3df875d0e221c4c381879302660c0c02685c3260a1ddc0ee82070245077681c94d28267141c60e869d143a18ec31c9633173600c400d81dd03c215349d68181047e04cc3a189f905864cdcabf895083ef08ec3cd404d809a07dc1148ad281af081c06b4177842a0d3c352404d84520132053c29707fa21841ee404d809a170c10380a700a6014491889f3140627ec60e8f350d1613d41118960814f081c0bb85db0425013605387910d8e1e4c63c898b18ee1a2c39282632bc655d45d1840d18de50346018c6b0a2e592448989111196013463992472bda08845aa95371d29098e4c8800d0425094674f8235866a0012053c229046a07dc66d8c550e8e26bc3458207014e15ac00d423583ee3372109c207022d07deaf585c3083a55840cb949d040e00d62ed8034837f309463683af1ab106e639b9576833b0004632418d832e06e208fcd6f18520ebc638410d81b216fc20c83b9294e067423a8f42820f06342ab933c81771a5c1f3405982524cb2021c12102ba41ac05d40098012403c0de80591f62002480780432016014c7f7807300ea3fe408f816503ee208c1e193031cba0d5c00c8fea80b300240e2900e8013) (ReplayFast.packedGroup 6 0x5b6246816c82eb17d42f78363047105b62f985ef0a52114a0b3c0f703f1041e3e78093037638d2046c0f701ea3d7c78e827f013501a6139808d1e3901860308ec502ca3a3c0b58e6f02e23cec0b98f6302c23884021406180c201647478163034639ba02cc1c900b1018603080690be63aa40838f3b02ea05b40b38f631cde3a3c71792cf29563d9c0e785310aaa39447ad84cf0485041e0db8e6f02c63a3c0b78f631c42084c10a8207020d084e0db8e6f02de4c7c7b141ad8d4e1aa469f41378b0e045a069c2070035016e6968d4f04261cd425481ad00b6145c3d995ff0f1e0a64079848f23ce231c458953f119e22844cd82171b0e113434488432b0e4aeca7d80d30fe214dc81940b18b620344a40405b9a9e34b410991e7119e22844cd81370532231c458953f0126113428b8735042e230448895ff0f6612a40d6848f01e600dc34985ef0f1e016c1118ef9151202c41dd881f0441088e8f388cf1142266c09b8299118e22c4a9f80930a2e1cd410b87b3095206b424780f3006e53ec3f887ed0e2e206454483bd0321016e10991e7119e22844cd81370532231c458953f0126113428b95ff0f6612a439a81ad091e03cc01b86930bde1e3c02d80b1103e088ca7d87f10fea226428084c9098a06443ef8431053e1f42111c78f0bde145c254844d0d260a64aff82130e6a06b48f388c7119e1ecc24788a1116254fc049899b026e016c058881f046209bc46089110b4a03cc2ff82b31df2093411082230fbe1a8c1148e1b04561f2487c422b891e38742b7849e845312446ec4223aa7e0a5c0c84221916254fc254878f044502c60798037112e1fcc28080b1099213143ef8431052a1f4a109c5ff0bde1e3c61c89851302312c254844d0d26314428b82130532479c3d981ad01e6231c467856b091e22c4450953f1336085c04981152b5620044038819112e1fcc93b80b104de0acc117824d04421404111c4c903220a5c3ef4221856609bc3668319022e541ca3690e6842f145c226899b02de14aa109cc4b1d421f7448a931118a5082e3668335000a08268348b6c84071ca43958727188108063e38176836b17341004089836a022403b42018b8e006a0fec59d0b3e12a468e41e998d6333ca088d4a81a316c423c80d082ef178c2ed8116801300240bb4035801200d2086c0090219055e004815683ab00247aa41178012045a00dc009003500fe004803e82a700240a9402b801200aa003c009000d06d60048b82834b002474d419f8012158a0ccc00917fd065600483e882b70024195414f801230420a3c0090dad04e6004850881c300243bf40dd80121802060c0090411026e0048868811b0024486407780122fa203ac009173501ce004874280e30024531405780121d5a02ac0091489014e00489c480a3002492040478012281a01dc009140900ce00489fe804b00244fc401f801200ca005c08d0013002c4f180090b6a24ba007c6b31db50026004805700a617642b0400b801e007c00580090bc2014402981eb140624d4adf8938803f007c2d2818b001624bc0cb89af13d200ec3ee8923004900ee47a882b13c616fc4eb4025a512264200fc1a7125e38340c5840d0016002402b805313d217642b089e30e964c62005ca0b0016002402880530ba617a400f8f35125d007e005801f0012014c2f4923100a224bcaf8818b13e626bc4c892b112c1007e005800900a2014c2e985e91f0624ba005ca0b00160634497400ba462280c3c589f3135e264400f834513be00544fd82290016275c07089e2804744341cc9144801f1724004c009001e27dc5058a0300ae01444e989e9120e48e42d28220803f1cbc4ef400f801248c403a80770c9a27dc005800d01ae24ba005c05700a616cc7c9400981ba015c028800b003e280c00489d300461df442d90dd001e03042d28195132a258c20789b4801f1e24389807510b648c403b86bb033e4e2c007402380ae01444eb86bd2cf21ff42b28023125e01c403a91070665008e028805713ae59e42b2822b004627344ae86b512560a144c189bc8047014402b89d72cf2159460e85a500e601c403a8077004600944a18a85050a496452e402388262582004c0dd0016007c501802300761e2438887130f261b34039805700aa011c0288053001241ec8ba911122e603b4243814709fe414c44a80390226058c4028717027209d41ab8213228d00ee86e803b0b6e28c201dc85b2462015404d822300761c9453a896b268a269a04dc85b21ba16943be805700a21a0cb3c815b145d00ee86e85a50efa48c411180552222490c4cc896504ae2952011ca030f16007c00580dd00ae01540288023147659e451584a50aca1a5c4b78025150a1c9492d80091ef644441798912804b28ec60e85a50c6e07f2011c01f00161b3406e8057004a014403b800922ea45cc243802320a6051c0a7845722e1008e0118357001603748ba805722e6121c028800901da014c83d801f0d9a006440388970a01008e00580dd22ea015c8b9848700a2002407680552222014c83d8a03003e1b34023802300ea00ec314964720a600e40b1809b09fe0e3c449827304e24aa400290f703aa09141658fde8137015c8b9848700a2002407686cd0076026c44a850081371a5c029907b02c600e402a9111008e201438b801902a209d4398809b0c6e)) (q (ReplayFast.packedGroup 6 0x5ac83c8249209d004e9eb869f06f24594020800501320b54879827701f64fb4700801300aa4582024d3d705460b8c02080fb1ee20b6416b84db0092014202ad16b040e431407a81732a8d0146020800527ae0acc250828900ea3cac862816101ea023c0fc91451046061c0bf817b1cba413cafc815520f1012624c8e010e3a183caa74041a7ae3dc416282d109b60bfa00bd1451ee209d413d910d059a44d2003c1a72129000e0208f63002e000c74780491cde044c0038f5700f2205cabf805109123d6a00bc531002e001c7ab80031d1e14e429d8f6704d23d6a00bcf5f00aa3b1407b80071eae000c74780610be6005c7b381f9104221e406281c8802f005c2e38f6280ab001c7ab80171ec6126c7af80031d1e012c03085f50be606140d38ea9023606ec71a803701e6024c3e780551ca203f4005826f01b61f8202ac0031d1e046c02c401780aa005c762405981da001c7ab80031d1e012c03085f50be61f3c02c880f0982131c0a68f5b0a6238ea02cc5f50be64772028c0071eae000c747888100a101567af80f7091e001c7ab80031d1e01840fc882110f201460e485f30be214ec236400780823d8c003816d1cde00f60db801a800f001c2458f5f091a17647b1400780a23b14436880d00063a3c02a8f6300c639bc0c0803d01ea03dc04680591e3a3d7c7808ea9000e03c479d403d80c639bc01e887700aa3d8c0018e8f00960184036826f00d23c7413d82771e763b9c3c2837b241901a60018e8f0096018443b803d00da09bc02a8f6300c639bc0c0809b1ebe01a472884a31cc101a602a8f6300c639bc0c088710fe221b443c803d00d23d6c059810511b638d2034c5f30be20242031c0511d8a01547b1886f1046018c0344091898e11aa031c0511d8a21dc40588751062000c747806301ea03bc07b8f1d1c6a3d7c00380191e760d5c0ba8f211dcd01a600193f91d1d01560288ec510ee202c0018e8f00aa39bc08985292761016607781a91c69015601e886d00a23b1402a81ab1d51015640680031d1e012c03085f50be6252c08d88290a6214ec3e68f671eb602540498e511c6a139c9f681e71ea6052c7898f0080a321b401e805500b23d8c29480511cdd016643a883900b221c43f8887710da00f40018e8f009601842fa85f30bca3d7c06180e5021203f4081806d1e3a394471a806904f609dc05a80911e023cec77382b30f9a092c0898e6e818717947af818510ea20e402c886d10f200f40018e8f01663d6c11b85d11ecd02ce43b80031d1e012c03084950c0e09bc03680ed01f239442a68f1c80b3000c74785f1091a122c2428f631ebe3d6c0c2810b016606947ea8f011e760974773405590ee202c0018e8f00aa0544737405590da00f4028c0031d1e012c2fa85f30366068c71a8ea90126046c3e64003800639bc024c1b700a1000e02880591d52000c7ab803d0bea17cc08a8055039e394402480950f9a21b40b685dd1ec5015602880591d5204540018f5700c217c49d3853100aa21ec4f08f5b0aaa3d8c294942302d9015602880591d5204540018f57007a17d42f9886f02da3d8c2aa8f5b009e041a028c01b0083176c7b540038006005e2f18f6a8007014478e80611d8a000c41383b68007000c00b8f5f0be621fc020933d0c3214c42aa8f670c1a3d6a020c87f00064b3c7378ec50072005c7af80511e3a01842f985f11ec6123cabf8f5b01ba11b479d8531290d000e0288f1d002e3d7c07c8061000601640eb81d903b63b147288f531ece0bacad680c88007014478e80171ebe03e40308ea900063d9c0e981e303ca3b147288f532b5a2622001cea90392005c7af80031ec6123c0288f1d01f217cc2628535048639440e7801a8007014478e80171ebe03e4710817d00aa3b140208ea9000639bc09094ab1f12182c835854b00860dd47ad8f3b1dce013c2438e308083005c7af80511e3a17ccaa181292356099c0eb8f670c163d4c2988e511eb60bac30687ff0081000e01c80551d8a126c0be80511e3a005c7af80f900c2030c00180950126394471a8f2b04de49e406dc4870391030e08a80551d8a00e400b8f5f00c217d42f9816710421f3402781c880ab005c7af80511e3a17d42f985f100b207440e981cf1d523d4c7b38e510aba0bac02480951eb6032430587f9022204843e780391cdd005e0288f1d093201547b180171d8a1e0c02c826f1d52084c0e881cf1ea6394417580eb012a030c3fd883501b60a0c780401780aa3d8c00b82138706469a00bc4331eb6014478e80f500aa3d8c0be806103f2208443c88330b9e3d9c00b838302b9005e0be85f30be214c4236847100d6133c06d8e511e020a0c00b41c9aafe3d6a06ec0f5009e122446a40558ad6015400d40db8bea17c412d82e705d23d4c0f08e5080ab12640288f1d02f21e0c0858055265a4b3c06d80dd1e75036e73780270be217bc14480b31dce3c041b1938305c60ba406d8e5080ab0164754826f02f2014478e85f50be207440e78f531ca203ac17595190ff620d412d877b1e01014602881c91d8a05e402a41c980a2084c0e48f62842705f402a41f58ad6006a0e4c56b039101460fa801b1ebe38840be849b051a15340288e51020a38d4109815d0e0e164a109c5f30a6215442aa8f671eb63e143ff860c83eb04240bc849d051a002a0e4c1f50035) (q (ReplayFast.packedGroup 6 0x12a456f94d71d42062c2d292610a4500860018adb09522bb456f8021011a4b7c48588b129ae3a840c585a524c102365468adb15be2bb496f8a9900062b6c576869715be244c48588cb0d6222c45738ea10eb616941cd872315d100865468aed15be1cbc5658021068a2ad2001c00315322bbc56f8aed0e5e2b6c42a8ab480072bbc56f8aed0e5e023c001808d120631949e4963715d20c44afd4003811e2bbc56d84a915da2b7c55a874d00060254a6b960303162b74a22931d0d963ea435080e0812b2b7c56d886b15d9000e28b872f0f1602ec3d0800303162444479833f2635023e5778adb15be145c576872f0f160fdc3d08911118602342028aad156a1d349d08ae70c56186c575408d95be2bb45778adb0d2e1e8448889130e5e02ec25485170f162b2c0468ae70c561b72046c5f10d5a1d2470f88dc80f34e8455a402b811e023401585910bba04040cb9439045900ae153961b02ee51fc047808d005601e4046808f0b0e3a4a048c5dd007d00ae2b585870bba00ac6a690811a55023e153947f0312024496b83f3034e023a048c2a72c36045c153961b02ee023415382272b65023e153961b022d023603c82a7011a1c4c1f6808f2872103439f82dd0d0e586ca3f8aef15ca2ba40938aea811f0624a3f91fb054e023438983f32c36409c14492a126aa069c00d408d83120a9cb0d902728fe023ca1b81ab054e586ca3f8189204e02344ac808fa3f60e44322408d9c7e563499a801a80f301e4153875b0eaa586ca3f864480f3409c10087b880eb56341c2405b80b636aa037c01b0306083c03b406d8bde17c46d440318bba00fc2e387770ad601bc0188e111bee36d496986371c2d00c60f887c90ad616442c785c70bb2177401f806f00ea00c431b807880631ddc2b593cd0e9600c46a18d1d243622d43ee88a3124615142a1814908be18b46f7821b00ca10346e0937300ed00c69e6856b0c6e18b4018806d1a26363c6e892d31b9900c6316803100da153435688a516a2581203ccdfb1a3e377c9698dfe80eb01bc2ee803f0ad62bfc58e8b3325a618dc59c406f80de177401f856b03e218dc03a8dfb1bfe347c6ef85170f6501d62b585a9279a350c6d387b31c1101be2ee803f0b8e1ddc6c3406d9c16384c9698dac80d706d42f540698e96146497f890b0f3a194432a92e080c7081c08b40598bb2178408b405588164f64003405199b2302c6c0404f8542355a025c3cf2565012638c8194808707c409b4039840e02f201ac5e3006900be10182a48047085419340198c6e1eda00bc54705e9004e0ac815f0a3e04ac3b64007800e010c00381bb1fba03cc00b4007802645ac0179079009e413c08981631ede000c00c80230a4a01248b28489000e201440892b51e4e505c4968580800f013c827802f20f2058c412800703f24312003c007002f17848b44007800e1734009916b00924594244804f0032008cafc802f20f2413c08981630072012c02c900f00f2204c93b92ed002d0126009804f00320124011c02f20f2013c9fe904e8033004c8b5802f20f2013c827811302c6012c2988fc30a76459400c813b100e008ca9e951d00a245a2011c02f20f2013c827811302c6006409d880b115e004c8b5806b0b06008c862827d0ec209bc1d893352289008e00c802f20f2013ca03904e8033004c8b5802f20f214ec8b2804f0091004e0179079009e413c0b185dd218a004c01181f91042208c4068e5d11ee542400c8531075652c48a2402380c601542ee90c5002600bc83c804f209e058c243916503f2208440688f72a1214c401140638bba4314009802f20f2013c82781630072554202cd16b005e41e408d916d1f86132c4a28078809f06dc027405184d24582027c1b5218a45b400d802f20f206ac84a81c11fba03bc08c84692a5e14c48b28023805e41e4a588f130045010e00990c4806f419c69f402f80d245ac017805d02fa00dc7b8870702b900be02890c5002601a48b5817d006e01648b2804f00c645a424394ab04ce0574021904f212a00bc3868039016e49e480781ff04de458425b81cd1fb9004e07b801322d101a602881f4806f01448628037209e05ac0da80630bd615548b291690a62016402890c502ce208443c86132ae6458421581fe806f018c8b481b500a217ac2aa9165090e013c2a58557218a03dc7b8812106e63e240e0914506ea3f7402190f3006e5782021c17d00a243147b8817102d64514021904e80c71764028801a80c3176400d401381de03a47ee8013201d0166028801b098206d48b68fc922ca131402ac5d922d101460db904f0bba45ac2f09169091e014429881a7212a045489895f9040e06ec7ee85e122d203cc0da916d00a214c42ee916b091e0454abf9165098a015444a85010fe253ec45f881d025e12cc25c8093000606442d786a715da59c40374055836a45b42f0916900a214c42ee916b091e55fc8b284c5009e05bc01c817910fa201495a87172b0256ac2c0801708ae0d5c3b094e480a3081c9d34049aafe57e200bd14504f2005a020c6cd022d005e00b90f2802706ec02093d701f6026400980df00921a7c50e40498bb2045a009d3d7009219a4350801309c612448b0805103764312028c04900260104002809905aa43cc13b93d70d3e0acc06c837922ca0b8c002808f228a001407a954702ca) (ReplayFast.packedGroup 6 0x1af406a80f0809316149eb83c50a9a001482e802d050209b487691471fae0ae48364025804a081c0874025804a57341d1955d032e525c20c82af00920f147fb8207006a070c0e2801b212243040718fd711c217644ed83c8804b065c20c82af05560ee43ca802500e61b847be4025804a016cae683a32aba065ca4b8419055e01241fb808f1abe1cb457d8c6f1a661d344ba408f95f60ecc1fb808f02262404610411387ee044cb358b6a82271d3456c408f87ee2404634402580b657341d1955d032e525c20c82af00920cfc2d2808f004a044c08b85ab0f46419c5b581f104da26b208bc5ab1a69044e0cb8419055e57341d1955d292e0124aae83a30582350a012c2ab07721e540128072811f55740478c26804b3df401286e324bd023e2d2805b2aba065c20c83b90b5616a404781f301b230f2047c5ab08320abc0898c2080b7016c35f8197292e1c4c2d292551ad210641dc8117011e357208bc5a50a62169c9df81f280b7016c48583a32b9a55740cb949708320abc0248afb07ee1e72089c2ab07721e540398f7d01b216fc3718fca80b722c4ae683a32aba065ca4b8419055e012438983f700b5023e0f8845a80b7016c68e8d431a9e486caf285c12111016e0478d69108e016a024c70b08321afc15590ad0c521a74a5b8721009210d4187411194663372087c031003501be3c2806e8217110c295410987aa0f4c4a44107899a4862080cd111a2e16ac67b40fd91f6316206dc20701ed02c60f0805d2c3901a62d48068802700542c38013022d026e2838052805700ac61780831b061cc400191072bce31dc20688fb08b500ae0418403286e0c4404d85a5035e00aa04dcd83010650dc0c58e231aca026c90481fc81374c44b24872f1bd5020e3668100802b0804058820112e6041c2dd87bd01f64374087928b01fa026c6be8207022e15ac2ec90170336042c00a80db192900560858257010633d400a8dbc8107214c04181088217335c65f80151bd9036e656806501b5042688e9115098a4462083c201020e06d486e410781362cbc04d8201251625cc07e8b41154e2cf45858b25020e234c3688c74820f169c51b8b18813708044b9800d00c6000a027c0c9009e03d47fa868b11ca026a082c0130035040e19c88de8203030c128403b880a00ea07fc201031903f61008e9c81f708040c68002816306d4933404f8186013a029c0b100a503e67fd8c7881eb3a3411a401381ea081c2d9801281eb081c100926b084103be07a874520860d0c1fd878b0a2a1cdc07d80f901ea1d14821834307f61454a2c8e8b1216198c8dc83dd01de56fc22d40f981ea00542b7874520860d0c1fd85150a62080407e80f90b4a16ec4e8839281fb410c39b851501ea1d141fd83430f1603ee32988f32b6903e6982834307f65164745890b0cc617c47cf91b907ba003420690dd197d03d682180f906860fec3c580fb196e4df4488890b037222c466095c501ea325a07dc2011aca1d4c1a183fb0f161cdc4e8937d2b7a07dc2d285a7122210343df81b90ba903e682180f9199256fc65b40f99612116a07bc0d1003503d6100863c816302c492384790b620872050c0a11b0d003e7fb9063001e424a00bc057002d013e19a804e81e710e400f40f18b7e055a077c3b51ad103b63608201064903ae92b8c6e81d317c435689fc81c31e346e793390fd103765b083131769036e3aa81a081930cd45368004818b02f4002401384023e9c33c875d0bba08340de81a707e6067c385801280cb1d3c03240c384021f2a05ec5e30bb6006a05bc6471a5d013e0278004816b17e41a440ab880a068c1a58a00813708246a440898df61bf4055407d8d9a05a406b40538b6201f2023cbd72496011c5e785a517461d344be921d0d662f14283805300fb11e406894a509d61584a24801a80a723145e44047a4962f3ca44939117a218b45e9403b869600f401d88df07e6065c001403b816a01f401d834b007a011c1f98637027a0e1ca58806a808f06ac05a403b869608543ca87590d4a00ec023851d00a60c0c4f5844880a71d6402982150696011c0cb81450112162c0ad842680fb02d41a5807d042a1e5404d81ab286e0fcc05b8fbf010a095402385470aae07ac98d40b7869601f407f93ad1f7e3d2a044c759084e0cb404440b586960e2403e809b030e00c41e540b38d4a1dd4ac6409b807a01aa04cc1b71401023e0da839a807b1764047803d12b1023e04c808f06960f2c143838d036e018204cc5d90132060c00d408f811e0f0404cc14512b102565e68b4b17ae2f545e786952755023e3218070811b0a3c858407d85161bfa03cc389071a0a1c0cc958c8043051c035400380062b9456f8aed17ba2b6a001cae315b62bb456f92df0042000c56d8adf0a2e2bb4397878b12262444443807d0d8e1b0435d8add15ce2ba44948441238e01e4556407d811a2a6401080030f2601f45568e232a6e0a44210809480fb2b6c56f890b11623a842d289110a2e023c3e28aeb00fa2ad2047cadf15da1cbc3c5930500f22b9a046c00315da2b6c56f92df121622c4750808d0b4a2bac3e292708043000c5468021052e0a4c5658a990836023a010c00315b62bb456f8021081a023c54c92df012b2b6c576869715be244c48586b11162566c573408f95da2b6c56f86c9286a2bac435808d95b6)))) (q (q (ReplayFast.packedGroup 6 0x23ec63b403d805e00ac17784b4805700f4663804d0e9a36cc3468003220e0e8c206802b04c900f6000804d007a1cac3538003220e081c20681f50ed1013607d8d86807b30c461780fb005e41644858dcf280630ca017c40d220e000a011c0a528ae1cbc28b961e8023004402a4017880a00f2008c003009a00440278017005e0554011402f82aa023c071868b081a054c002831316aa4fc448e87d928ae082a011c0e301ba001200bc15500060044026804f002e081c01184f50036016c2dc80d909d6497c24a8057007e02c481c808503d600bc0d8807880b7000c20c8048804700440018419009a013c00b80230093315466f8cd3199a333c3a692fc8047000c10385b901b2006c02c803f1f3613ac92f8fcb016240e404284950d063ecc0f586032cc6050c0c98048802f016400b85b508321a2c206805b232a014403186170f2e242c6e780230202500c057402381b21b2c01140178b6a1064206821509ea01440318617199613dc03d925f01b23edc00b402389d6154c011407b81fa33ea02dc0510185013e008800300b6106466e4011802201346c3804f052e1a3c0088791081a000c3538d6700f634f425585ab2702248446e86ef011101ee2068d670d4e34ac60d8d79040e03dc6a6904b1ab5016e0aa80f4809f2dec008c04d00222df40268011081a029c1a28c7a80231a9c20680110d1610345aa93f1123a1f64a2b8b6c809b000c20f807d0106030c07a868b01f6082c001813301c600147fa80c9009e269407690591226484c46580b4804f02ac01d40158002000c03e814e80033fdc1778001213203fc04e879b121646e48218027213a06fcaf18a291a120052013d0871fee410c077909c8003116c8438ff705de009c8319075261a000c2d2826d000202a410380f700b631dc065840d0d5a15ec39e804d023d016e01390870002081cb2b90630a2e116c7fb82ef20ea4c3413680f7019602a463b815706860d6c1ac909d0f36065c883803912260abc0f78b5517460be403d805a82af3fdc177878b26f6253c488811f2c920132054c341075e2c244a48cdb082a00e45e9404d8152013202dc05b0099025604a804c8137026c0264025804a0132087c10f009901be037804c801f003c026404f8d9a013a01dc03b0099004e366801281eb1b3407a40c98d9a032201ec03d009905563668176810f021c026403180620132031c6cd00c50166366805882a71b340ee415183e201320a7c21f009905360ea804c8117022c026414b8db201320a4c8df009904f6b0d804c82772d4402641378c6e0132097c14f009904ae316804c80ef01dc026412999060132093d66f0099048612a804c82371c74026407180e2013208cd4310099045e108804c822718ec026410d8c720132061c6cd018504163e4804c82071af402640f38d760132078c69f009903a6321804c81cb190402640e38d9a0cd206fc3310099035e283804c81830cbc02640a981820fdc04e825520ca02a408690988153116c7fb8a2901ae054c05440d7985e407460140c18182048c84c40c1a0ca18a4065845b20ea3fdc06b938f1216373c925835f081a0304a8a40d78c52032c34e86bd0b623fdc34b8795271e244c4858dcf01d2492c148840d21321a140cb8207095e12b41579657003d032e6158c73075e35da054cff707fe2de41d780f8813b3fdc0ce83fb2139016e283805a811f003c0474095a8721cec01d82050205023e04795dd179603ec5eb804d17aa2e7c0cb808f232e2d2c77c890b1b9e2444157962917922e8c3a683410f4e2f14a528bcf0be2271c5e3408f81f601342068047123a1f645ea868b28ae2f1a044c6f50111021e3e4806a8103041400a407f84023bd2039c07f1b0d008e7db802280cb000c02ec207007d01461038042809b3524001804d040e35fc3978d631b0231d43a68051032e019469c803900ba2f446ab841501ee35d44a4924d067e1a649618b7680cb145c6bf9603225a1f742068915220e57745bb8ef918590176adf8d7e80a331d46c0874d1ac635fc66c805104c1013600180fb0402035c2b585bb260a01346b18ad31a7235d400980651aad012631180a901e500be0c0860680334f3c6c1400f804a065c103810f036a006c2ec85db00760634024840d001e054c35e80b100be07ac06793d7003617642ed84a3021e0f1400c859303aa14c4029802908b628a47fb9087206257f457d85a28053430419b802e8033006c2ec81b50d7a176c251810f078a021c2c481812ab62d440628019266e093493990a912d2009c8399153060e4522013c45b1fee418c84395bf037d003e103810f036a006c2ec85db009200ec1e2818d004a065c0139347001e021c04085890302037c0e38029080e091422d802d20ce0a02013c3c503d63e2402e8853212642448ab90c12092454c120900a801f081c08781b5003617642ed8049081a00ec0c68025032e07849bb8531004e037c07283c5005e116c136800f210d00be84890c127f641ca013c2070036065c012810f036a176c2ec8049268e4ddc2c2840d00760f140c6856b0052009c06595110016071c2038bbf0c6218ec017845b005a025481e82810d6a09b43b44049840e065c0f6809d040e00ec0cb910703de07b47c4817d055e063401296570aae152c02d80490e160fd48f488de80931e5402486a480b7) (ReplayFast.packedGroup 6 0x56002800f00221d04395876106ae005405b802b16d6000677c8911118600043b34015a47200a2008c011002a360c69d87310d6635942d5801f00562de434c83ff2156525200fcd651b060d5c01a8cda802b00340a88d5b1a6200a491c8d508023003402c815100c5003e001800d000a003c0088207005214c400a810f056a44bc0c7400f817a0d5c00f8054800b00a4002800f0e620194010883d00c636c40234021800a003c0328d431b623592007c00d01ae02f400780e501d2051c020806a801f003400280511ace16a428c874b017a035c1ab80011b060ad463c872b00560d045bd80e1001a1cac46388fd26121dac6b8856b021a044c0104005800a356c006800502a2000c00782b4800b0194014869706ae00940028057121600346e7807f18ee2f6c9298cdb005e2f4a002c3fb000a004466d402586ae00043988083018e1d9a002c3f706ae4f640028002802f00340128016804f0034013834b0076101415580ab002e01f201bcbb30096014a00ac015006d012600a8048811700540504089802a07a2039c01500e5021e00a8e92810b00547134083802a41d2025c0150095020600a8a9c80ff005422d407d802a4c6a03dc015287501e600a8d7a80ef005463d4067802a108a031c0151b09016600a8d5c80a7005468c4051802a361a027c0151ae5011e00a8d4e800b5734015800480872f5c00ac00d002901060068030807f02946b3403d841e013a01cc003003f003400740138296021a008c00d005601dc087400d801a00446a780130d4e00440148d4313b242944c180031a82081c07b8d47063a010c6a5401180261a2c00f94571226232c00881ad0d9d004601480130d16515c4898887003e00fc48588b12a7e56c428b803d098202b40c580130d16515c4858dcf1226232c4208003040e0144029804105c600e406c804705660554008404781ce1b54049801328fa3e8c03394e10cfa3fe47f9878108b50106009868b28ae244c42088cb1216373c0c580ad0006014402982070126244444e872f008e108c35583cf0da60c4c0ef87ed1032064408a852d0ad60102029c003040e062c009868b03de528c05f80470d56521436981df2552208c0fd8059218d0146103840d29462a74aee9107011e118483683f70c4100fe009868b28ae244c465801f2cee35a201ec0130d1600a4a2b890b1b9e169499280eb1ad1007e00f9077005213d4009868b28ae2444461803d00a635440018207008215ac5fd8d5f0c5619946b2403d803e35a4009868b28ae242c6e7891324263584941803d1d26354410382db008202446b2403d8026000c1038041008615ac8c78d64803f00a427b84f500261a2ca2b890b116224443c593252a7e12a4600801f1a7e00f401f8d7b09be0144031406d840e000a031c0971412145c44e801300521cbc7498d5d040e5754020811d07b608642b5810b2c8500fe009805300ba3a4a01ec45b003f00a4009868b28ae242c458953f03164c942d2851709ee13d46e7891111862274397883d0006081c020856b0a56110401f8063003e00f469d401f840e014c3e1806d081a07bca5180d5003d01b600994030af635da00fc207081a595c09a801e80c7081c020856b0026356401ec7410ec9004e6b380131b0e00f46ad86a7142e247491980291cf2353201ec03d00a3014400140138f46004a01ec03d01f60ad202dc5a91acd00f66a68d831b0e1d0435380c300da500cb16803d081a16946ad8d670f4e34f4001806300b6241406892131af2093c07a802b022101b66a68d87123e230c031cd830e521d0497c805b80c6000a01eca171acd004e6c3800d801a004c01e4029800600a469680ff002a01f44bc4027804e4b02014c0290005005e00b8094805300a400780031a56016c20680292bba441c0408d1d0e5e2fd448588b100da00e468e8d212c06346a036c05b0f463f4202dcd1d00b6000c6908d2b0e5e16a42d58d1f11f615ec64380db18f9016e0838d2a806b016c480402998ce00a46658411068a1d34695878d1a3a1cbc4bc81511a3e1454095813700da349447886ad123a1ebc2d48d208053332c208874d1a56487c345891d0dce3472002d3d9005201e40078001078a4f6404780e30186054c07a900b000a0bbc07c82eb11f500a69ec807b000600a4071800e80534f6403c807b00fe000c0cb808900020f1404291e5001e031401a8f890106054c02c80f501922a04014813f253d02160cb8089010a00041e28197001e070401a801b1f1240e402c8531005102269eb81c6810b033c2dc8197010a0504092813900160fcc00d849509050216a88801a8103307c8098d2a80ff072c103963d014604c203dd3d92b9a000a03cc0fb27b101de107804f0055015e1778798801b00340698002807b000c076803d01f602042b582b5231e089201ec0031aca015c099807f17ca16ec1008d8301f634ec2558059202a1a2c53b91951aee00f40668d4b18ee336c2ca829b0e5e0d1412c405781da0034069401581e61e4c10081210006049c07d807f029e16ec09187030e261c443ad80d3202e176404290390166022c19980f10e36534caec801500ad016e1fd819c80af08cc05b404f841a01da01bc0b9006d00ae015804da872000a015c02b001e000a01ecd291a9632e46b2402f804a000a015c0fb08b600ac177803d005e)) (q (ReplayFast.packedGroup 4 0x27c33b866f000a0fdc000810f0036070408c8f591dda01d2004c039001a02f40048117002e004400a8067026e046c00e4015801a00dc00b8015026e007600681511ab6016c6a68029000a35c4aff803e802b003463c80011a9a02f408b80e5005200141fb81370256046c22e8d711af204b400a8bd4802f003405e811700020394014800507ee022c0238077026e04ac08d845d009e01e403d8081025a010c00ac44d04ae443a008c0650013003401480bd000201fc01382b5031e022439785170012336c62a9317009221542d2800301ae497c5da4009817a0004013818f00fe020c15a8029011200140848cb8800f02f400080270c9d001600080bd000a009c004864f000a000405e8027031e01fc0348006801300340028001017a009c0c7807f0052001c34b80891326211c05d80b7000616940c5810301ae026c103801b010a017c00e85570a961f0c33a84f30011001e00080bd000a001c20282b4800b0034002804700a20544039805d010d0016006800102a204140148003002e01746b38d5b095216a400287dd124604ac6bc80370c090006000802c801f178403040058a32166a000c005001e00443b0807f000a003c00887410002359c69e87a7123a48cc30a4001800a003c0088761002a063c1ab87610e821cac015800116e1) (q (ReplayFast.packedGroup 3 0x2240c786970046011465c4007801a000c06080df0002001c0a2800b00e202f40da84a32971001e007800d0006030400283f7001204a406f8001009a02f4036806b038e00cc0c58011025e162403f818f000e02044d980cc802301b405e84a300d5000e007800d001202f400283f70002052409e80110696000c0378031044d000e05e82b5002a15ac001820700d50046006800507ee02f40a4813b0002023400880e5022e051c01880128023003405e8001000a0fdc0468009029204f400884a3001a000405e8147007615ac15a8015800a022c00c8741047a00a2008c0bd000200141fb809900d5002600681bb0012) (ReplayFast.packedGroup 2 0x17a003c0008007041a00240354001800200141fb8003001e06d405e8f59001252e2003c00d000200141fb800f036a001c05e800900d652e4107803d266a05341584009801a001c0048029017a00141fb80010ad600c42ee8027056a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34472 : (runProg 6 (evenMask 217) (s34472,get4 s34472 0) p34472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h110 h112 h116
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34472 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,Z6972,(R u1 Z6 1)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z4463 u32 32) u96 96) u126 126),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5308 u126 126),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R Z2581 u52 52),Z5806,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u68 Z168 68),Z3651,Z7280,(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),Z4719,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,(R (R Z5445 u91 91) u102 102),Z1816,Z1816⟩,⟨(R u117 Z2750 117),(R Z6168 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3860,Z7572,(R u68 Z367 68)⟩,⟨Z1163,(R (R Z5001 u15 15) u102 102),Z1163,Z1163⟩,⟨(R Z2055 u48 48),(R Z5550 u106 106),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2929 57),Z6409,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4309,(R Z7802 u64 64),(R u68 Z587 68)⟩,⟨Z1331,(R (R Z5130 u102 102) u109 109),Z1331,Z1331⟩,⟨(R Z2267 u48 48),(R (R Z5649 u32 32) u96 96),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u116 Z3096 116),Z6606,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3469,Z7028,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4504 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5341 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u116 Z2649 116),Z5914,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u65 Z212 65),Z3713,Z7385,(R u65 Z212 65)⟩,⟨(R u53 Z1043 53),(R Z4928 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R Z5469 u91 91) u106 106),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2786 117),(R Z6232 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3884,Z7636,(R u65 Z415 65)⟩,⟨(R Z1207 u32 32),(R (R Z5021 u15 15) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2945 121),Z6456,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4348 u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1364,(R Z5208 u91 91),Z1364,Z1364⟩,⟨(R Z2320 u46 46),(R Z5677 u102 102),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6686 u64 64),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3540,Z7110,(R u68 (R u65 Z63 65) 68)⟩,⟨Z899,(R (R Z4560 u106 106) u109 109),Z899,Z899⟩,⟨Z1712,(R Z5376 u106 106),Z1712,Z1712⟩,⟨(R u116 Z2709 116),Z6010,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z291,Z3756,(R Z7443 u64 64),Z291⟩,⟨Z1101,(R (R Z4960 u15 15) u91 91),Z1101,Z1101⟩,⟨Z1977,(R Z5500 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2843 117),Z6305,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4116 u15 15) u126 126),(R Z7686 u64 64),(R u78 Z467 78)⟩,⟨(R u57 Z1239 57),(R (R Z5052 u15 15) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2208,(R (R (R Z5608 u32 32) u96 96) u106 106),Z2208,Z2208⟩,⟨(R u57 Z3000 57),Z6502,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4398,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1436,Z5232,Z1436,Z1436⟩,⟨Z2446,(R (R Z5715 u106 106) u126 126),Z2446,Z2446⟩,⟨Z3263,Z6787,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3596,(R Z7201 u64 64),(R u4 Z152 4)⟩,⟨Z944,(R Z4632 u109 109),Z944,Z944⟩,⟨Z1770,(R Z5427 u91 91),Z1770,Z1770⟩,⟨(R u53 Z2731 53),(R Z6100 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z332,Z3808,Z7498,Z332⟩,⟨Z1128,(R (R (R Z4982 u15 15) u32 32) u96 96),Z1128,Z1128⟩,⟨Z2010,(R Z5521 u102 102),Z2010,Z2010⟩,⟨(R u116 Z2898 116),Z6350,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z546,(R (R Z4204 u32 32) u96 96),(R Z7747 u64 64),Z546⟩,⟨Z1300,(R (R Z5102 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2237,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2237,Z2237⟩,⟨Z3052,Z6546,Z3052,Z3052⟩⟩,⟨⟨Z748,(R (R Z4434 u32 32) u96 96),Z748,Z748⟩,⟨Z1471,(R Z5258 u106 106),Z1471,Z1471⟩,⟨(R u112 (R u110 Z2495 110) 112),(R Z5760 u106 106),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3351,(R Z6862 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z6989,(R u1 Z12 1)⟩,⟨(R u112 Z791 112),(R (R Z4467 u32 32) u96 96),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u78 Z1543 78),(R Z5318 u91 91),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u116 Z2599 116),(R (R Z5826 u109 109) u126 126),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u68 Z172 68),Z3677,(R Z7306 u64 64),(R u68 Z172 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z4731 u126 126),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u4 Z1827 4),(R (R Z5450 u91 91) u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),Z6185,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3868,Z7580,(R u68 Z377 68)⟩,⟨Z1177,(R Z5006 u15 15),Z1177,Z1177⟩,⟨(R u112 Z2065 112),(R Z5557 u126 126),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2933 121),Z6418,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z595,(R Z4314 u91 91),(R Z7822 u64 64),Z595⟩,⟨Z1337,(R Z5137 u102 102),Z1337,Z1337⟩,⟨(R u112 Z2275 112),(R (R Z5653 u102 102) u106 106),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3105,(R Z6628 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3475,Z7042,(R u65 Z29 65)⟩,⟨Z869,(R Z4511 u102 102),Z869,Z869⟩,⟨(R Z1605 u91 91),(R (R Z5346 u32 32) u96 96),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u116 Z2693 116),Z5970,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z219 65),Z3726,Z7412,(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),(R Z4934 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),(R Z5475 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2809 53),Z6253,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3915 u91 91),Z7643,(R u65 Z424 65)⟩,⟨Z1212,(R (R Z5027 u15 15) u126 126),Z1212,Z1212⟩,⟨Z2151,(R (R (R Z5595 u32 32) u96 96) u102 102),Z2151,Z2151⟩,⟨(R u57 Z2949 57),Z6470,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4364 u91 91) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1394,(R Z5213 u91 91),Z1394,Z1394⟩,⟨Z2413,(R Z5693 u102 102),Z2413,Z2413⟩,⟨(R Z3233 u64 64),Z6716,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,(R Z7127 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z914,(R (R Z4582 u106 106) u126 126),Z914,Z914⟩,⟨Z1724,(R (R Z5380 u106 106) u126 126),Z1724,Z1724⟩,⟨(R u116 Z2715 116),Z6036,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R Z306 u15 15),Z3776,(R Z7460 u64 64),(R Z306 u15 15)⟩,⟨Z1113,(R (R Z4965 u15 15) u91 91),Z1113,Z1113⟩,⟨Z1985,(R Z5507 u91 91),Z1985,Z1985⟩,⟨(R u117 Z2847 117),Z6313,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z493,(R (R Z4138 u32 32) u96 96),(R Z7711 u64 64),Z493⟩,⟨(R u57 Z1251 57),(R (R Z5056 u15 15) u126 126),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2217,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2217,Z2217⟩,⟨(R u57 Z3010 57),Z6522,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z732,Z4417,Z732,Z732⟩,⟨(R Z1444 u91 91),(R (R Z5238 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u112 (R u110 Z2482 110) 112),(R Z5723 u126 126),(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨(R u112 Z3307 112),Z6812,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3620,Z7227,(R u4 Z156 4)⟩,⟨(R Z967 u91 91),(R (R Z4644 u109 109) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1787,Z1787⟩,⟨(R u117 Z2737 117),Z6121,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3828,Z7506,(R u4 Z339 4)⟩,⟨Z1135,(R (R (R Z4987 u15 15) u32 32) u96 96),Z1135,Z1135⟩,⟨Z2024,(R Z5526 u102 102),Z2024,Z2024⟩,⟨(R u116 Z2904 116),Z6362,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u4 Z555 4),Z4242,(R Z7758 u64 64),(R u4 Z555 4)⟩,⟨Z1310,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1310,Z1310⟩,⟨Z2241,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2241,Z2241⟩,⟨(R Z3075 u64 64),Z6558,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z752,(R (R (R Z4440 u32 32) u96 96) u109 109),Z752,Z752⟩,⟨Z1478,Z5267,Z1478,Z1478⟩,⟨(R u112 Z2500 112),(R (R Z5767 u106 106) u109 109),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R Z7008 u64 64),(R u1 Z16 1)⟩,⟨Z811,(R (R Z4474 u102 102) u106 106),Z811,Z811⟩,⟨Z1566,(R Z5326 u91 91),Z1566,Z1566⟩,⟨Z2611,(R (R Z5837 u109 109) u126 126),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z176 1),Z3689,(R Z7352 u64 64),(R u1 Z176 1)⟩,⟨Z1023,(R (R Z4911 u15 15) u106 106),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R (R Z5456 u91 91) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),Z6194,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z387,Z3876,(R Z7604 u64 64),Z387⟩,⟨Z1182,(R Z5011 u15 15),Z1182,Z1182⟩,⟨(R Z2079 u102 102),(R Z5563 u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2937 121),Z6430,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z4320 u32 32) u91 91) u96 96),Z7834,(R (R Z620 u14 14) u15 15)⟩,⟨Z1342,Z5147,Z1342,Z1342⟩,⟨(R u112 Z2287 112),(R Z5662 u102 102),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6650 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,Z7077,(R u65 Z33 65)⟩,⟨Z879,(R Z4524 u109 109),Z879,Z879⟩,⟨Z1680,(R (R (R Z5350 u32 32) u96 96) u126 126),Z1680,Z1680⟩,⟨(R u116 Z2699 116),Z5985,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z249 u14 14),Z3733,Z7424,(R Z249 u14 14)⟩,⟨(R u117 Z1069 117),(R (R Z4944 u15 15) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5480 u91 91),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2819 53),Z6270,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4076 u15 15) u102 102),Z7647,(R u65 Z431 65)⟩,⟨Z1224,(R (R Z5033 u15 15) u109 109),Z1224,Z1224⟩,⟨Z2189,(R (R Z5599 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z6484,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4374 u102 102),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1403,(R Z5219 u91 91),Z1403,Z1403⟩,⟨(R u112 Z2432 112),(R Z5704 u102 102),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3244,(R Z6730 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3581,Z7142,(R u68 (R u65 Z115 65) 68)⟩,⟨Z922,(R Z4592 u109 109),Z922,Z922⟩,⟨Z1735,Z5407,Z1735,Z1735⟩,⟨(R u53 Z2721 53),Z6061,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z317,Z3784,Z7468,Z317⟩,⟨Z1118,(R Z4970 u15 15),Z1118,Z1118⟩,⟨Z1998,(R (R Z5512 u32 32) u96 96),Z1998,Z1998⟩,⟨(R (R Z2881 u52 52) u64 64),Z6326,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z520,Z4166,Z7720,Z520⟩,⟨(R u121 Z1279 121),(R Z5076 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2222,Z2222⟩,⟨(R u57 Z3014 57),(R Z6532 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z737,(R (R (R Z4422 u32 32) u96 96) u102 102),Z737,Z737⟩,⟨Z1448,(R (R Z5243 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u112 Z2487 112),(R Z5741 u126 126),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3321,Z6826,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3635,Z7238,(R u68 Z160 68)⟩,⟨(R u4 Z973 4),(R Z4688 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1791,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1791,Z1791⟩,⟨(R u117 Z2741 117),Z6130,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3835,Z7525,(R u4 Z346 4)⟩,⟨Z1146,(R (R Z4991 u15 15) u102 102),Z1146,Z1146⟩,⟨Z2028,(R Z5532 u106 106),Z2028,Z2028⟩,⟨(R u57 Z2917 57),Z6378,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4261 u32 32) u96 96),(R Z7775 u64 64),(R u4 Z563 4)⟩,⟨Z1316,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1316,Z1316⟩,⟨Z2246,(R (R (R Z5641 u32 32) u96 96) u126 126),Z2246,Z2246⟩,⟨(R u116 Z3086 116),(R Z6568 u64 64),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z756,(R (R Z4451 u32 32) u96 96),Z756,Z756⟩,⟨Z1497,(R Z5276 u106 106),Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5782 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R Z6931 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R Z7015 u64 64),(R u65 Z21 65)⟩,⟨(R u1 Z828 1),(R (R Z4484 u102 102) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1593,Z5331,Z1593,Z1593⟩,⟨Z2639,(R Z5868 u126 126),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z202 65),Z3696,Z7364,(R u65 Z202 65)⟩,⟨(R u53 Z1033 53),(R (R (R Z4924 u15 15) u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1857 68),(R (R Z5462 u91 91) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),Z6210,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3880,(R Z7622 u64 64),(R u1 Z396 1)⟩,⟨Z1195,(R (R Z5017 u15 15) u106 106),Z1195,Z1195⟩,⟨(R u57 Z2095 57),(R Z5586 u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),Z6449,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4336 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1349,Z5164,Z1349,Z1349⟩,⟨Z2313,(R (R Z5668 u102 102) u106 106),Z2313,Z2313⟩,⟨(R Z3180 u64 64),(R Z6670 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,Z7096,(R u4 (R u1 Z37 1) 4)⟩,⟨Z888,(R Z4548 u126 126),Z888,Z888⟩,⟨(R u65 Z1698 65),(R Z5362 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2704 116),Z5998,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u78 Z262 78),Z3739,Z7431,(R u78 Z262 78)⟩,⟨Z1088,(R (R Z4955 u15 15) u91 91),Z1088,Z1088⟩,⟨Z1940,(R Z5494 u91 91),Z1940,Z1940⟩,⟨(R u117 Z2833 117),Z6294,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4092 u15 15) u109 109),(R Z7666 u64 64),(R Z461 u14 14)⟩,⟨(R Z1232 u96 96),(R (R Z5045 u15 15) u126 126),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2196,(R (R Z5604 u32 32) u96 96),Z2196,Z2196⟩,⟨(R u121 Z2974 121),(R Z6492 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4382 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1418,(R Z5225 u106 106),Z1418,Z1418⟩,⟨(R u112 Z2436 112),(R (R Z5709 u106 106) u109 109),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3258,Z6742,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3589,Z7180,(R u4 Z145 4)⟩,⟨Z938,Z4612,Z938,Z938⟩,⟨(R Z1762 u106 106),(R Z5420 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2726 53),Z6076,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z327,Z3801,(R Z7487 u64 64),Z327⟩,⟨Z1124,(R Z4978 u15 15),Z1124,Z1124⟩,⟨Z2005,(R (R Z5517 u32 32) u96 96),Z2005,Z2005⟩,⟨(R u116 Z2891 116),Z6338,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4194 u91 91),Z7733,(R Z540 u91 91)⟩,⟨Z1289,(R (R Z5092 u91 91) u106 106),Z1289,Z1289⟩,⟨Z2230,(R (R Z5622 u32 32) u96 96),Z2230,Z2230⟩,⟨(R u121 Z3028 121),Z6538,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z743,(R (R (R Z4429 u32 32) u96 96) u106 106),Z743,Z743⟩,⟨Z1459,(R (R Z5248 u102 102) u106 106),Z1459,Z1459⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z5752 u126 126),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3331,Z6839,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3642,(R Z7256 u64 64),(R u68 Z164 68)⟩,⟨(R u4 Z984 4),(R Z4704 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1808,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),Z1808,Z1808⟩,⟨(R u117 Z2745 117),Z6146,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3841,(R Z7545 u64 64),(R u4 Z353 4)⟩,⟨Z1155,(R (R Z4996 u15 15) u102 102),Z1155,Z1155⟩,⟨Z2040,(R Z5540 u126 126),Z2040,Z2040⟩,⟨(R u57 Z2922 57),(R Z6400 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4272,(R Z7790 u64 64),(R u68 Z577 68)⟩,⟨Z1326,(R (R Z5124 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2263 u48 48),(R (R (R Z5645 u32 32) u96 96) u126 126),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u116 Z3092 116),Z6582,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4458 u32 32) u96 96),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1505,(R Z5287 u109 109),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5790 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3384,(R Z6945 u64 64),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3413,(R Z6981 u64 64),(R u1 Z8 1)⟩,⟨(R u78 Z785 78),(R (R (R Z4464 u32 32) u96 96) u126 126),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1531,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1531,Z1531⟩,⟨(R Z2582 u52 52),Z5807,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u68 Z169 68),Z3671,(R Z7282 u64 64),(R u68 Z169 68)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z4724 u126 126),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1818,(R (R (R Z5446 u91 91) u102 102) u109 109),Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z6174,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3861,(R Z7577 u64 64),(R u68 Z371 68)⟩,⟨Z1165,(R (R Z5002 u15 15) u106 106),Z1165,Z1165⟩,⟨(R Z2056 u48 48),(R Z5551 u109 109),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2930 121),Z6410,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4310,Z7805,(R u68 Z589 68)⟩,⟨Z1334,(R Z5132 u102 102),Z1334,Z1334⟩,⟨(R Z2268 u48 48),(R (R (R Z5650 u32 32) u96 96) u126 126),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3097,Z6610,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3470,(R Z7030 u64 64),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z4506 u102 102) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5342 u32 32) u96 96) u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2658,Z5923,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3719,(R Z7387 u64 64),(R u65 Z213 65)⟩,⟨(R u117 Z1053 117),(R (R Z4929 u15 15) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R (R Z5470 u91 91) u106 106),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨Z2806,Z6234,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z418 65),Z3885,Z7637,(R u65 Z418 65)⟩,⟨(R Z1208 u32 32),(R Z5023 u15 15),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2138,(R (R (R Z5592 u32 32) u96 96) u102 102),Z2138,Z2138⟩,⟨Z2946,Z6462,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z679 78),(R Z4354 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1365,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1365,Z1365⟩,⟨Z2321,(R Z5679 u102 102),Z2321,Z2321⟩,⟨Z3211,(R Z6688 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3546,Z7112,(R u68 (R u65 Z64 65) 68)⟩,⟨Z908,(R Z4566 u106 106),Z908,Z908⟩,⟨Z1717,(R Z5377 u106 106),Z1717,Z1717⟩,⟨(R u116 Z2710 116),Z6018,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R Z302 u15 15),Z3757,Z7447,(R Z302 u15 15)⟩,⟨Z1103,(R (R Z4961 u15 15) u91 91),Z1103,Z1103⟩,⟨Z1981,(R (R Z5501 u91 91) u126 126),Z1981,Z1981⟩,⟨(R u117 Z2844 117),Z6306,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4118 u15 15),Z7688,(R u78 Z472 78)⟩,⟨(R u57 Z1242 57),(R Z5053 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z2210,Z2210⟩,⟨(R u57 Z3001 57),Z6508,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4406,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5235 u32 32) u96 96) u102 102),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2447,(R Z5716 u106 106),Z2447,Z2447⟩,⟨Z3295,(R Z6792 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3599,Z7202,(R u4 Z153 4)⟩,⟨Z956,(R Z4634 u109 109),Z956,Z956⟩,⟨Z1771,(R Z5428 u91 91),Z1771,Z1771⟩,⟨(R u53 Z2732 53),Z6110,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z333,Z3823,(R Z7500 u64 64),Z333⟩,⟨Z1129,(R (R (R (R Z4983 u15 15) u32 32) u96 96) u109 109),Z1129,Z1129⟩,⟨Z2012,(R (R Z5522 u102 102) u106 106),Z2012,Z2012⟩,⟨Z2901,Z6354,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z548 4),Z4212,Z7748,(R u4 Z548 4)⟩,⟨Z1302,(R Z5103 u102 102),Z1302,Z1302⟩,⟨Z2238,(R (R (R Z5628 u32 32) u96 96) u109 109),Z2238,Z2238⟩,⟨Z3062,Z6549,Z3062,Z3062⟩⟩,⟨⟨Z749,(R (R Z4436 u32 32) u96 96),Z749,Z749⟩,⟨Z1473,(R Z5260 u109 109),Z1473,Z1473⟩,⟨(R u112 (R u110 Z2496 110) 112),(R (R Z5764 u106 106) u109 109),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3352,(R Z6868 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3420,(R Z6991 u64 64),(R u1 Z13 1)⟩,⟨(R u112 Z793 112),(R (R Z4468 u32 32) u96 96),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R Z5319 u91 91) u109 109),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨(R u116 Z2600 116),(R (R Z5830 u109 109) u126 126),(R u116 Z2600 116),(R u116 Z2600 116)⟩⟩,⟨⟨(R u68 Z173 68),Z3682,Z7333,(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),(R Z4732 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),(R (R (R Z5452 u91 91) u102 102) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),Z6186,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3873,Z7588,(R u68 Z378 68)⟩,⟨Z1178,(R Z5008 u15 15),Z1178,Z1178⟩,⟨Z2066,Z5558,Z2066,Z2066⟩,⟨(R u121 Z2934 121),Z6422,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,(R (R (R Z4317 u32 32) u91 91) u96 96),Z7824,Z599⟩,⟨Z1338,(R Z5140 u109 109),Z1338,Z1338⟩,⟨Z2276,(R Z5654 u102 102),Z2276,Z2276⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6634,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z7070,(R u65 Z30 65)⟩,⟨Z873,(R Z4512 u102 102),Z873,Z873⟩,⟨Z1659,(R (R Z5347 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u116 Z2694 116),Z5974,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z225,Z3727,Z7417,Z225⟩,⟨(R u117 Z1064 117),(R (R Z4935 u15 15) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),(R Z5476 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2810 53),Z6254,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4068 u15 15),Z7644,(R u65 Z427 65)⟩,⟨Z1215,(R Z5028 u15 15),Z1215,Z1215⟩,⟨(R Z2157 u46 46),(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2950 57),Z6471,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4368 u91 91),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1396,(R (R Z5214 u91 91) u109 109),Z1396,Z1396⟩,⟨Z2415,(R Z5697 u102 102),Z2415,Z2415⟩,⟨(R Z3234 u64 64),Z6724,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3574,Z7128,(R u4 (R u1 Z90 1) 4)⟩,⟨Z915,(R (R Z4584 u106 106) u126 126),Z915,Z915⟩,⟨Z1726,(R Z5381 u106 106),Z1726,Z1726⟩,⟨(R u116 Z2716 116),Z6042,(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨Z309,Z3778,Z7461,Z309⟩,⟨Z1114,(R (R (R Z4966 u15 15) u32 32) u96 96),Z1114,Z1114⟩,⟨Z1986,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1986,Z1986⟩,⟨(R u117 Z2848 117),Z6318,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4140 u32 32) u96 96),Z7712,(R Z514 u15 15)⟩,⟨(R u121 Z1268 121),(R (R Z5060 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z6524,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z733,Z4419,Z733,Z733⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R (R Z5239 u32 32) u96 96) u109 109),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 (R u110 Z2483 110) 112),(R Z5726 u109 109),(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩,⟨(R (R Z3312 u96 96) u126 126),Z6819,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3629,Z7228,(R u4 Z157 4)⟩,⟨(R Z968 u91 91),(R Z4648 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1788,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1788,Z1788⟩,⟨(R u117 Z2738 117),Z6122,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3829,(R Z7511 u64 64),(R u4 Z340 4)⟩,⟨Z1137,(R (R (R Z4988 u15 15) u32 32) u96 96),Z1137,Z1137⟩,⟨Z2025,(R Z5529 u102 102),Z2025,Z2025⟩,⟨Z2909,Z6370,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z557 4),Z4244,(R Z7762 u64 64),(R u4 Z557 4)⟩,⟨Z1311,(R (R Z5116 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2242,(R (R Z5638 u32 32) u96 96),Z2242,Z2242⟩,⟨(R Z3076 u52 52),(R Z6565 u64 64),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z753,(R (R Z4446 u32 32) u96 96),Z753,Z753⟩,⟨Z1487,(R Z5268 u106 106),Z1487,Z1487⟩,⟨(R u112 Z2505 112),(R Z5776 u106 106),(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3359,(R Z6900 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,Z7009,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z4476 u102 102) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,(R (R Z5327 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2613,(R Z5855 u126 126),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z180 1),Z3690,Z7356,(R u1 Z180 1)⟩,⟨(R u53 Z1027 53),(R (R Z4913 u15 15) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z5458 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),Z6202,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3877,Z7615,(R u1 Z389 1)⟩,⟨Z1186,(R (R Z5012 u15 15) u106 106),Z1186,Z1186⟩,⟨Z2083,(R (R Z5564 u109 109) u126 126),Z2083,Z2083⟩,⟨(R u121 Z2938 121),Z6440,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4322 u91 91) u102 102),(R Z7836 u64 64),(R u78 Z626 78)⟩,⟨Z1343,(R (R Z5149 u106 106) u109 109),Z1343,Z1343⟩,⟨(R Z2292 u106 106),(R (R Z5663 u102 102) u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6652 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z7081 u64 64),(R u65 Z34 65)⟩,⟨Z882,Z4532,Z882,Z882⟩,⟨(R u65 Z1689 65),(R (R Z5351 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2700 116),Z5986,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R Z250 u14 14),Z3735,Z7426,(R Z250 u14 14)⟩,⟨Z1076,(R Z4949 u15 15),Z1076,Z1076⟩,⟨Z1928,(R (R Z5483 u91 91) u109 109),Z1928,Z1928⟩,⟨(R u53 Z2820 53),Z6274,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,(R Z4080 u15 15),Z7649,Z436⟩,⟨(R Z1229 u96 96),(R (R (R Z5034 u15 15) u109 109) u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2191,(R (R (R Z5600 u32 32) u96 96) u109 109),Z2191,Z2191⟩,⟨(R u57 Z2954 57),(R Z6489 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4378,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1404,(R (R Z5220 u91 91) u126 126),Z1404,Z1404⟩,⟨(R u112 Z2433 112),(R (R Z5705 u102 102) u126 126),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3247,Z6733,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3583,(R Z7144 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z926,Z4600,Z926,Z926⟩,⟨Z1736,(R Z5417 u126 126),Z1736,Z1736⟩,⟨(R u53 Z2722 53),Z6062,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z321,Z3786,Z7471,Z321⟩,⟨Z1119,(R (R Z4971 u15 15) u109 109),Z1119,Z1119⟩,⟨Z2000,(R (R (R Z5513 u32 32) u96 96) u109 109),Z2000,Z2000⟩,⟨(R Z2883 u64 64),Z6329,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z523,Z4174,(R Z7722 u64 64),Z523⟩,⟨(R u121 Z1280 121),Z5087,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R (R Z5619 u32 32) u96 96),Z2223,Z2223⟩,⟨(R u57 Z3015 57),Z6533,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z738,(R (R (R Z4424 u32 32) u96 96) u102 102),Z738,Z738⟩,⟨Z1450,(R (R Z5244 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u112 Z2488 112),Z5742,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3323,(R Z6828 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3637,(R Z7247 u64 64),(R u68 Z161 68)⟩,⟨(R u4 Z976 4),Z4692,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1796,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1796,Z1796⟩,⟨(R u117 Z2742 117),Z6134,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3837,(R Z7530 u64 64),(R u4 Z347 4)⟩,⟨Z1148,(R (R (R Z4992 u15 15) u102 102) u106 106),Z1148,Z1148⟩,⟨Z2029,Z5536,Z2029,Z2029⟩,⟨(R u57 Z2918 57),Z6390,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4262 u32 32) u96 96),(R Z7781 u64 64),(R u4 Z564 4)⟩,⟨Z1317,(R (R Z5121 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2252,(R (R Z5642 u32 32) u96 96),Z2252,Z2252⟩,⟨(R u116 Z3087 116),Z6570,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z757,(R (R Z4452 u32 32) u96 96),Z757,Z757⟩,⟨Z1498,(R Z5277 u109 109),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5783 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,Z6935,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R Z7021 u64 64),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4490 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,(R Z5332 u109 109),Z1594,Z1594⟩,⟨(R u116 Z2646 116),(R Z5871 u126 126),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u65 Z206 65),Z3707,(R Z7369 u64 64),(R u65 Z206 65)⟩,⟨(R u53 Z1038 53),(R (R Z4925 u15 15) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R Z5464 u91 91) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z6214,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R Z7626 u64 64),(R u1 Z398 1)⟩,⟨Z1198,(R (R Z5018 u15 15) u106 106),Z1198,Z1198⟩,⟨(R u57 Z2100 57),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2942 121),Z6450,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4340 u91 91) u109 109),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1352,Z5179,Z1352,Z1352⟩,⟨(R Z2316 u46 46),(R (R Z5669 u102 102) u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6672 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3531,Z7098,(R u4 (R u1 Z38 1) 4)⟩,⟨Z889,Z4552,Z889,Z889⟩,⟨(R u65 Z1700 65),(R Z5363 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2705 116),Z6000,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u78 Z268 78),Z3741,(R Z7433 u64 64),(R u78 Z268 78)⟩,⟨Z1090,(R (R (R Z4956 u15 15) u91 91) u106 106),Z1090,Z1090⟩,⟨(R Z1945 u46 46),(R Z5495 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2834 117),Z6298,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4100 u15 15),(R Z7672 u64 64),(R Z462 u14 14)⟩,⟨(R Z1233 u96 96),(R Z5046 u15 15),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2198,(R (R Z5605 u32 32) u96 96),Z2198,Z2198⟩,⟨(R u121 Z2976 121),Z6493,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4386,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R Z1419 u32 32),Z5226,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 Z2437 112),(R Z5711 u106 106),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3259,Z6752,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3591,Z7190,(R u4 Z146 4)⟩,⟨Z940,(R Z4616 u126 126),Z940,Z940⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5421 u91 91) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2727 53),Z6078,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z328,Z3803,Z7490,Z328⟩,⟨Z1125,(R (R (R (R Z4979 u15 15) u32 32) u96 96) u102 102),Z1125,Z1125⟩,⟨Z2007,(R (R Z5518 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u116 Z2892 116),(R Z6345 u64 64),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z541,(R Z4196 u91 91),Z7735,Z541⟩,⟨Z1290,(R Z5097 u91 91),Z1290,Z1290⟩,⟨Z2234,(R (R (R Z5623 u32 32) u96 96) u126 126),Z2234,Z2234⟩,⟨(R u121 Z3036 121),Z6541,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z744,(R (R (R Z4430 u32 32) u96 96) u106 106),Z744,Z744⟩,⟨Z1464,(R Z5254 u102 102),Z1464,Z1464⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z5757 u106 106),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3335,Z6842,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3644,(R Z7264 u64 64),(R u68 Z165 68)⟩,⟨(R u4 Z987 4),Z4708,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1813,Z1813⟩,⟨(R u117 Z2747 117),Z6150,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3854,(R Z7556 u64 64),(R u68 Z361 68)⟩,⟨Z1158,(R (R Z4997 u15 15) u102 102),Z1158,Z1158⟩,⟨Z2046,Z5541,Z2046,Z2046⟩,⟨(R u57 Z2926 57),Z6401,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4275 u106 106),(R Z7795 u64 64),(R u68 Z580 68)⟩,⟨Z1328,(R (R (R Z5125 u32 32) u96 96) u126 126),Z1328,Z1328⟩,⟨(R Z2264 u48 48),(R (R Z5646 u32 32) u96 96),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u116 Z3093 116),(R Z6597 u64 64),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4460 u32 32) u96 96),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1507,(R (R Z5290 u109 109) u126 126),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5794 u109 109) u126 126),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3385,Z6953,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,Z6985,(R u1 Z9 1)⟩,⟨(R u78 Z786 78),(R (R Z4465 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1532 78),(R (R Z5315 u91 91) u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2585,Z5810,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z170 68),Z3674,(R Z7286 u64 64),(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),Z4728,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R (R Z5448 u91 91) u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),Z6182,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3862,Z7578,(R u68 Z372 68)⟩,⟨Z1169,(R Z5003 u15 15),Z1169,Z1169⟩,⟨(R u112 Z2061 112),Z5555,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2931 121),Z6414,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4311,(R Z7807 u64 64),(R u68 Z590 68)⟩,⟨Z1335,(R Z5134 u102 102),Z1335,Z1335⟩,⟨(R u112 Z2273 112),(R (R Z5651 u32 32) u96 96),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u116 Z3098 116),Z6618,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3471,(R Z7035 u64 64),(R u65 Z27 65)⟩,⟨Z859,(R (R Z4508 u102 102) u126 126),Z859,Z859⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5343 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2659,Z5958,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z214 65),Z3721,(R Z7410 u64 64),(R u65 Z214 65)⟩,⟨(R u117 Z1056 117),(R Z4932 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R (R Z5472 u91 91) u106 106),Z1871,Z1871⟩,⟨(R u53 Z2807 53),Z6245,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3886,Z7640,(R u65 Z421 65)⟩,⟨Z1209,(R Z5025 u15 15),Z1209,Z1209⟩,⟨Z2140,(R (R (R Z5593 u32 32) u96 96) u102 102),Z2140,Z2140⟩,⟨(R u57 Z2947 57),Z6468,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4358 u91 91),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1366,(R Z5211 u91 91),Z1366,Z1366⟩,⟨Z2401,(R (R Z5681 u102 102) u109 109),Z2401,Z2401⟩,⟨Z3231,(R Z6706 u64 64),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3548,(R Z7117 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z911,(R Z4570 u106 106),Z911,Z911⟩,⟨Z1720,(R Z5378 u106 106),Z1720,Z1720⟩,⟨(R u116 Z2713 116),(R Z6026 u64 64),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z303 u15 15),Z3763,(R Z7452 u64 64),(R Z303 u15 15)⟩,⟨Z1105,(R (R Z4963 u15 15) u91 91),Z1105,Z1105⟩,⟨Z1982,(R Z5505 u91 91),Z1982,Z1982⟩,⟨(R u117 Z2845 117),Z6309,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4120 u15 15),(R Z7696 u64 64),(R u78 Z478 78)⟩,⟨(R u57 Z1248 57),(R (R Z5054 u15 15) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2212,Z2212⟩,⟨(R u57 Z3002 57),Z6510,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4410,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5236 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R Z2453 u109 109),Z5719,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨(R u112 Z3296 112),Z6800,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3609,Z7217,(R u4 Z154 4)⟩,⟨(R Z964 u91 91),(R Z4640 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1777,(R Z5430 u91 91),Z1777,Z1777⟩,⟨(R u53 Z2735 53),Z6114,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z334,Z3826,Z7502,Z334⟩,⟨Z1130,(R (R (R Z4985 u15 15) u32 32) u96 96),Z1130,Z1130⟩,⟨Z2013,(R Z5523 u102 102),Z2013,Z2013⟩,⟨(R u116 Z2902 116),Z6358,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u4 Z551 4),Z4220,(R Z7753 u64 64),(R u4 Z551 4)⟩,⟨Z1305,(R Z5105 u106 106),Z1305,Z1305⟩,⟨Z2239,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2239,Z2239⟩,⟨(R (R Z3073 u52 52) u64 64),Z6550,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z750,(R (R (R Z4437 u32 32) u96 96) u109 109),Z750,Z750⟩,⟨Z1474,Z5263,Z1474,Z1474⟩,⟨(R u112 Z2498 112),(R (R Z5765 u106 106) u109 109),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3353,(R Z6873 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,Z6995,(R u1 Z14 1)⟩,⟨(R u112 (R u78 Z797 78) 112),(R Z4470 u102 102),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1553,(R Z5322 u91 91),Z1553,Z1553⟩,⟨(R u116 Z2601 116),(R Z5831 u109 109),(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨(R u68 Z174 68),Z3683,Z7337,(R u68 Z174 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u4 Z1833 4),(R (R Z5453 u91 91) u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),Z6188,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3874,(R Z7596 u64 64),(R u68 Z379 68)⟩,⟨Z1179,(R Z5009 u15 15),Z1179,Z1179⟩,⟨(R u112 Z2073 112),(R Z5560 u109 109),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2935 121),Z6424,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z618,(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7826 u64 64),Z618⟩,⟨Z1339,Z5145,Z1339,Z1339⟩,⟨Z2278,(R Z5659 u102 102),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6642,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7071,(R u65 Z31 65)⟩,⟨Z875,(R Z4516 u106 106),Z875,Z875⟩,⟨(R u1 Z1663 1),(R (R Z5348 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2697 116),Z5978,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z228,Z3729,(R Z7422 u64 64),Z228⟩,⟨(R u117 Z1065 117),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),(R Z5477 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),Z6258,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4070 u15 15) u32 32) u96 96),Z7645,(R u65 Z428 65)⟩,⟨Z1218,(R (R Z5031 u15 15) u109 109),Z1218,Z1218⟩,⟨(R Z2159 u46 46),(R (R (R Z5597 u32 32) u96 96) u102 102),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2951 57),Z6473,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4370 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1397,(R Z5217 u91 91),Z1397,Z1397⟩,⟨Z2418,(R (R Z5700 u102 102) u126 126),Z2418,Z2418⟩,⟨(R Z3235 u64 64),Z6725,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3575,Z7131,(R u4 (R u1 Z91 1) 4)⟩,⟨Z916,(R Z4586 u106 106),Z916,Z916⟩,⟨Z1729,Z5405,Z1729,Z1729⟩,⟨(R u116 Z2717 116),Z6052,(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨Z315,Z3780,Z7462,Z315⟩,⟨Z1115,(R (R Z4967 u15 15) u102 102),Z1115,Z1115⟩,⟨Z1990,(R (R Z5510 u32 32) u96 96),Z1990,Z1990⟩,⟨Z2859,Z6322,Z2859,Z2859⟩⟩,⟨⟨(R Z515 u15 15),(R Z4142 u102 102),Z7715,(R Z515 u15 15)⟩,⟨(R u121 Z1270 121),Z5070,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),Z2220,Z2220⟩,⟨(R u57 Z3012 57),(R Z6529 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z734,Z4420,Z734,Z734⟩,⟨(R Z1446 u96 96),(R (R Z5241 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 (R u110 Z2484 110) 112),(R (R Z5730 u109 109) u126 126),(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,⟨Z3317,Z6822,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3632,Z7232,(R u4 Z158 4)⟩,⟨(R Z969 u91 91),Z4676,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1789,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1789,Z1789⟩,⟨(R u117 Z2739 117),Z6126,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3830,(R Z7521 u64 64),(R u4 Z341 4)⟩,⟨Z1141,(R (R (R (R Z4989 u15 15) u32 32) u96 96) u126 126),Z1141,Z1141⟩,⟨Z2026,(R (R Z5530 u102 102) u126 126),Z2026,Z2026⟩,⟨(R u57 Z2914 57),Z6372,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4248 u126 126),(R Z7767 u64 64),(R u4 Z560 4)⟩,⟨Z1313,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1313,Z1313⟩,⟨Z2244,(R (R Z5639 u32 32) u96 96),Z2244,Z2244⟩,⟨(R (R Z3078 u52 52) u64 64),(R Z6566 u64 64),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨Z754,(R (R Z4448 u32 32) u96 96),Z754,Z754⟩,⟨Z1495,(R (R Z5269 u106 106) u109 109),Z1495,Z1495⟩,⟨Z2507,(R Z5779 u106 106),Z2507,Z2507⟩,⟨Z3372,Z6914,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,Z7010,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4480 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1571,(R Z5328 u102 102),Z1571,Z1571⟩,⟨(R Z2634 u52 52),Z5856,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u1 Z186 1),Z3691,(R Z7361 u64 64),(R u1 Z186 1)⟩,⟨(R u53 Z1030 53),(R Z4915 u15 15),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1853 68),(R Z5460 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z6206,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3878,(R Z7617 u64 64),(R u1 Z392 1)⟩,⟨Z1189,(R (R (R Z5013 u15 15) u106 106) u109 109),Z1189,Z1189⟩,⟨(R u57 Z2086 57),Z5576,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),(R Z6446 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4328 u91 91),(R Z7841 u64 64),(R u78 Z627 78)⟩,⟨Z1346,(R Z5154 u106 106),Z1346,Z1346⟩,⟨Z2308,(R (R (R Z5664 u102 102) u106 106) u109 109),Z2308,Z2308⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6654,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R Z7094 u64 64),Z35⟩,⟨Z885,Z4544,Z885,Z885⟩,⟨(R u65 Z1692 65),(R (R Z5353 u102 102) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2701 116),Z5989,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z251,Z3737,Z7427,Z251⟩,⟨Z1077,(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),Z1077,Z1077⟩,⟨Z1931,(R (R Z5484 u91 91) u109 109),Z1931,Z1931⟩,⟨(R u53 Z2821 53),Z6282,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z440,(R (R Z4084 u15 15) u106 106),(R Z7651 u64 64),Z440⟩,⟨(R Z1230 u96 96),(R (R Z5035 u15 15) u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2194,(R (R Z5602 u32 32) u96 96),Z2194,Z2194⟩,⟨(R u57 Z2955 57),(R Z6490 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4380,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1409,(R (R Z5222 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u112 Z2434 112),(R (R Z5707 u102 102) u126 126),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3256,Z6736,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3585,(R Z7171 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z928,Z4604,Z928,Z928⟩,⟨Z1741,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1741,Z1741⟩,⟨(R u53 Z2724 53),Z6070,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z322,Z3787,Z7476,Z322⟩,⟨Z1121,(R Z4973 u15 15),Z1121,Z1121⟩,⟨Z2001,(R (R Z5515 u32 32) u96 96),Z2001,Z2001⟩,⟨(R (R Z2884 u52 52) u64 64),Z6330,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z526,(R Z4182 u126 126),(R Z7726 u64 64),Z526⟩,⟨(R Z1282 u91 91),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,(R (R Z5620 u32 32) u96 96),Z2224,Z2224⟩,⟨(R u121 Z3026 121),Z6534,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z740,(R (R Z4426 u32 32) u96 96),Z740,Z740⟩,⟨Z1453,(R (R (R Z5245 u32 32) u96 96) u126 126),Z1453,Z1453⟩,⟨(R u112 Z2489 112),(R Z5745 u126 126),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3325,Z6833,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3639,Z7248,(R u68 Z162 68)⟩,⟨(R u4 Z978 4),Z4700,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1802,Z1802⟩,⟨(R u117 Z2743 117),Z6138,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3839,Z7533,(R u4 Z351 4)⟩,⟨Z1151,(R (R Z4993 u15 15) u102 102),Z1151,Z1151⟩,⟨Z2030,Z5538,Z2030,Z2030⟩,⟨(R u57 Z2920 57),(R Z6397 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4263 u32 32) u96 96),(R Z7786 u64 64),(R u4 Z566 4)⟩,⟨Z1322,(R (R Z5122 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2256,(R (R Z5643 u32 32) u96 96),Z2256,Z2256⟩,⟨Z3088,Z6577,Z3088,Z3088⟩⟩,⟨⟨Z758,(R (R Z4454 u32 32) u96 96),Z758,Z758⟩,⟨Z1499,Z5281,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5785 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3380,Z6940,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,Z7024,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4494 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1595,Z5339,Z1595,Z1595⟩,⟨(R u116 Z2647 116),(R Z5872 u126 126),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u65 Z207 65),Z3710,Z7370,(R u65 Z207 65)⟩,⟨(R u53 Z1039 53),(R Z4926 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R (R Z5465 u91 91) u106 106) u109 109),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u117 Z2780 117),Z6222,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3882,(R Z7631 u64 64),(R u1 Z404 1)⟩,⟨(R Z1203 u32 32),(R (R (R Z5019 u15 15) u106 106) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z6453,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z637,(R Z4345 u91 91),Z637,Z637⟩,⟨Z1358,Z5194,Z1358,Z1358⟩,⟨(R Z2318 u46 46),(R (R Z5671 u102 102) u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6678,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3536,Z7107,(R u4 (R u1 Z39 1) 4)⟩,⟨Z895,(R Z4556 u106 106),Z895,Z895⟩,⟨(R u65 Z1703 65),Z5364,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2706 116),Z6002,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z277 u102 102),Z3750,Z7438,(R Z277 u102 102)⟩,⟨Z1093,(R (R Z4957 u15 15) u91 91),Z1093,Z1093⟩,⟨(R Z1948 u46 46),(R Z5498 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2835 117),Z6301,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z464,(R Z4106 u15 15),(R Z7677 u64 64),Z464⟩,⟨(R Z1234 u96 96),(R Z5047 u15 15),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2202,(R (R (R Z5606 u32 32) u96 96) u126 126),Z2202,Z2202⟩,⟨(R u121 Z2981 121),Z6494,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4388,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R Z1420 u32 32),(R Z5227 u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2444,(R Z5713 u106 106),Z2444,Z2444⟩,⟨Z3260,Z6770,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3593,Z7191,(R u4 Z147 4)⟩,⟨Z941,Z4620,Z941,Z941⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5422 u91 91),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2728 53),Z6092,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z329,Z3805,Z7492,Z329⟩,⟨Z1126,(R (R (R Z4980 u15 15) u32 32) u96 96),Z1126,Z1126⟩,⟨Z2008,(R (R (R Z5519 u32 32) u96 96) u126 126),Z2008,Z2008⟩,⟨(R u116 Z2896 116),(R Z6346 u64 64),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z543 u91 91),Z4200,(R Z7740 u64 64),(R Z543 u91 91)⟩,⟨Z1294,(R Z5098 u91 91),Z1294,Z1294⟩,⟨Z2235,(R (R Z5624 u32 32) u96 96),Z2235,Z2235⟩,⟨(R u121 Z3037 121),Z6542,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z745,(R (R (R Z4431 u32 32) u96 96) u106 106),Z745,Z745⟩,⟨Z1469,(R (R Z5256 u102 102) u126 126),Z1469,Z1469⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z5758 u106 106),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3337,(R Z6847 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3645,Z7275,(R u68 Z166 68)⟩,⟨(R u68 Z999 68),(R Z4714 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,(R (R Z5443 u91 91) u102 102),Z1814,Z1814⟩,⟨(R u117 Z2748 117),Z6158,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3858,(R Z7565 u64 64),(R u68 Z365 68)⟩,⟨Z1161,(R (R Z4999 u15 15) u102 102),Z1161,Z1161⟩,⟨(R Z2052 u48 48),(R Z5542 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2927 57),Z6402,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4280,Z7797,(R u68 Z581 68)⟩,⟨Z1329,(R (R Z5126 u32 32) u96 96),Z1329,Z1329⟩,⟨(R Z2265 u48 48),(R (R Z5647 u32 32) u96 96),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3094,(R Z6600 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R Z4461 u32 32) u96 96) u126 126),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1509,Z5302,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5795 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3386,(R Z6958 u64 64),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3417,Z6986,(R u1 Z11 1)⟩,⟨(R u112 (R u78 Z788 78) 112),(R (R Z4466 u32 32) u96 96),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u78 Z1534 78),(R Z5316 u91 91),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u116 Z2598 116),(R Z5816 u126 126),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u68 Z171 68),Z3675,Z7301,(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),(R Z4730 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),(R (R Z5449 u91 91) u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,Z6184,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),Z3866,Z7579,(R u68 Z373 68)⟩,⟨Z1172,(R (R Z5004 u15 15) u109 109),Z1172,Z1172⟩,⟨(R u112 Z2064 112),Z5556,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2932 121),Z6416,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4312,(R Z7811 u64 64),(R u68 Z592 68)⟩,⟨Z1336,(R Z5135 u102 102),Z1336,Z1336⟩,⟨(R u112 Z2274 112),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3101,(R Z6626 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3472,Z7038,(R u65 Z28 65)⟩,⟨Z864,(R Z4510 u102 102),Z864,Z864⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5344 u32 32) u96 96) u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2665,Z5962,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z218 65),Z3725,Z7411,(R u65 Z218 65)⟩,⟨(R u117 Z1058 117),(R Z4933 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),(R (R Z5473 u91 91) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),Z6246,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3914 u91 91),(R Z7642 u64 64),(R u65 Z422 65)⟩,⟨Z1211,(R Z5026 u15 15),Z1211,Z1211⟩,⟨Z2145,(R (R (R Z5594 u32 32) u96 96) u102 102),Z2145,Z2145⟩,⟨(R u57 Z2948 57),Z6469,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4360 u91 91),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1367,(R (R Z5212 u91 91) u106 106),Z1367,Z1367⟩,⟨Z2412,(R (R (R Z5685 u102 102) u109 109) u126 126),Z2412,Z2412⟩,⟨(R Z3232 u64 64),(R Z6708 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3550,Z7123,Z88⟩,⟨Z913,(R Z4572 u106 106),Z913,Z913⟩,⟨Z1723,(R Z5379 u106 106),Z1723,Z1723⟩,⟨(R u116 Z2714 116),(R Z6028 u64 64),(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨Z304,Z3775,Z7455,Z304⟩,⟨Z1108,(R (R (R Z4964 u15 15) u91 91) u126 126),Z1108,Z1108⟩,⟨Z1984,(R (R Z5506 u91 91) u126 126),Z1984,Z1984⟩,⟨(R u117 Z2846 117),Z6310,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4126,(R Z7704 u64 64),(R Z490 u106 106)⟩,⟨(R u57 Z1250 57),(R Z5055 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2216,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2216,Z2216⟩,⟨(R u57 Z3003 57),Z6514,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4414 u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z5237 u32 32) u96 96) u106 106),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u112 (R u110 Z2481 110) 112),Z5720,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨(R u112 Z3298 112),(R Z6805 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,Z7220,(R u4 Z155 4)⟩,⟨Z966,(R (R Z4642 u109 109) u126 126),Z966,Z966⟩,⟨Z1782,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1782,Z1782⟩,⟨(R u53 Z2736 53),Z6118,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3827,Z7504,(R u4 Z335 4)⟩,⟨Z1134,(R (R (R Z4986 u15 15) u32 32) u96 96),Z1134,Z1134⟩,⟨Z2021,(R (R Z5524 u102 102) u109 109),Z2021,Z2021⟩,⟨(R u116 Z2903 116),Z6361,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4224 u109 109),Z7756,(R u4 Z554 4)⟩,⟨Z1308,(R Z5107 u109 109),Z1308,Z1308⟩,⟨Z2240,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),Z2240,Z2240⟩,⟨(R (R Z3074 u52 52) u64 64),Z6557,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z751,(R (R (R Z4438 u32 32) u96 96) u109 109),Z751,Z751⟩,⟨Z1475,(R Z5266 u126 126),Z1475,Z1475⟩,⟨(R u112 Z2499 112),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3355,(R Z6877 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R Z7000 u64 64),(R u1 Z15 1)⟩,⟨(R u112 (R u78 Z799 78) 112),(R Z4472 u102 102),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1564,(R Z5323 u91 91),Z1564,Z1564⟩,⟨(R u116 Z2602 116),(R (R Z5835 u109 109) u126 126),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z175,Z3684,(R Z7342 u64 64),Z175⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z4909 u15 15) u102 102),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u4 Z1836 4),(R (R Z5454 u91 91) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),Z6193,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z384,Z3875,Z7597,Z384⟩,⟨Z1181,(R (R Z5010 u15 15) u126 126),Z1181,Z1181⟩,⟨(R u112 Z2076 112),(R Z5562 u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2936 121),Z6426,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z619,(R (R (R Z4319 u32 32) u91 91) u96 96),(R Z7831 u64 64),Z619⟩,⟨Z1340,(R Z5146 u126 126),Z1340,Z1340⟩,⟨(R u112 Z2285 112),(R (R Z5661 u102 102) u126 126),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6649 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,Z7076,(R u65 Z32 65)⟩,⟨Z877,Z4520,Z877,Z877⟩,⟨(R u1 Z1668 1),(R (R Z5349 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2698 116),Z5982,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z244,Z3732,Z7423,Z244⟩,⟨(R u117 Z1067 117),(R Z4941 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R Z5478 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),Z6262,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4072 u15 15) u32 32) u96 96),Z7646,(R u65 Z430 65)⟩,⟨Z1221,(R (R Z5032 u15 15) u109 109),Z1221,Z1221⟩,⟨(R Z2161 u46 46),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2952 57),Z6474,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4372 u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1398,(R Z5218 u91 91),Z1398,Z1398⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z5701 u102 102),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3237,Z6728,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3577,(R Z7136 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,(R Z4588 u106 106),Z917,Z917⟩,⟨Z1734,(R Z5406 u126 126),Z1734,Z1734⟩,⟨(R u116 Z2718 116),Z6054,(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨Z316,Z3782,(R Z7467 u64 64),Z316⟩,⟨Z1116,(R Z4968 u15 15),Z1116,Z1116⟩,⟨Z1995,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1995,Z1995⟩,⟨(R (R Z2880 u52 52) u64 64),Z6325,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z517,(R Z4150 u106 106),(R Z7717 u64 64),Z517⟩,⟨(R u121 Z1271 121),(R (R Z5075 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2221,Z2221⟩,⟨(R u57 Z3013 57),(R Z6530 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z736,(R (R (R Z4421 u32 32) u96 96) u102 102),Z736,Z736⟩,⟨Z1447,(R (R Z5242 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u112 Z2485 112),Z5738,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3319,Z6823,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3633,(R Z7237 u64 64),(R u68 Z159 68)⟩,⟨Z970,Z4684,Z970,Z970⟩,⟨Z1790,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1790,Z1790⟩,⟨(R u117 Z2740 117),Z6129,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3833,Z7522,(R u4 Z345 4)⟩,⟨Z1143,(R (R (R Z4990 u15 15) u32 32) u96 96),Z1143,Z1143⟩,⟨Z2027,(R Z5531 u102 102),Z2027,Z2027⟩,⟨(R u57 Z2916 57),Z6377,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4252,Z7773,(R u4 Z561 4)⟩,⟨Z1315,(R (R Z5118 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2245,(R (R Z5640 u32 32) u96 96),Z2245,Z2245⟩,⟨Z3084,(R Z6567 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z755,(R (R Z4450 u32 32) u96 96),Z755,Z755⟩,⟨Z1496,(R Z5273 u106 106),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5781 u106 106) u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R Z6916 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,Z7013,(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R (R Z4482 u102 102) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5329,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R Z2635 u52 52),(R Z5862 u126 126),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z192 1),Z3692,Z7362,(R u1 Z192 1)⟩,⟨(R u53 Z1032 53),(R (R Z4919 u15 15) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5461 u91 91),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2761 53),Z6208,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3879,Z7620,(R u1 Z395 1)⟩,⟨Z1192,(R (R Z5016 u15 15) u106 106),Z1192,Z1192⟩,⟨(R u57 Z2089 57),Z5585,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),(R Z6448 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4330 u91 91) u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1347,(R Z5157 u109 109),Z1347,Z1347⟩,⟨Z2310,(R (R Z5667 u102 102) u106 106),Z2310,Z2310⟩,⟨(R (R Z3179 u46 46) u64 64),Z6662,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3503,Z7095,(R u4 (R u1 Z36 1) 4)⟩,⟨Z887,(R Z4546 u126 126),Z887,Z887⟩,⟨(R u65 Z1694 65),(R Z5360 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2703 116),Z5990,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R Z254 u14 14),Z3738,Z7428,(R Z254 u14 14)⟩,⟨Z1087,(R (R (R Z4954 u15 15) u91 91) u102 102),Z1087,Z1087⟩,⟨Z1937,(R (R Z5485 u91 91) u109 109),Z1937,Z1937⟩,⟨(R u53 Z2822 53),(R Z6290 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z450,(R Z4088 u15 15),(R Z7659 u64 64),Z450⟩,⟨Z1231,(R Z5042 u15 15),Z1231,Z1231⟩,⟨Z2195,(R (R Z5603 u32 32) u96 96),Z2195,Z2195⟩,⟨(R u57 Z2956 57),(R Z6491 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4381 u106 106),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1415 u32 32),(R Z5223 u102 102),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2435 112),(R Z5708 u106 106),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3257,Z6740,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3586,Z7176,(R u68 (R u65 Z118 65) 68)⟩,⟨Z935,Z4606,Z935,Z935⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5419 u91 91) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2725 53),Z6074,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z323,Z3789,(R Z7478 u64 64),Z323⟩,⟨Z1123,(R Z4976 u15 15),Z1123,Z1123⟩,⟨Z2004,(R (R Z5516 u32 32) u96 96),Z2004,Z2004⟩,⟨(R (R Z2885 u52 52) u64 64),Z6337,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z532,(R Z4184 u126 126),(R Z7731 u64 64),Z532⟩,⟨Z1288,(R (R Z5090 u91 91) u102 102),Z1288,Z1288⟩,⟨Z2225,(R (R Z5621 u32 32) u96 96),Z2225,Z2225⟩,⟨(R u121 Z3027 121),Z6537,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z742,(R (R Z4428 u32 32) u96 96),Z742,Z742⟩,⟨Z1455,(R (R Z5246 u32 32) u96 96),Z1455,Z1455⟩,⟨(R u112 Z2490 112),Z5746,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3327,(R Z6838 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3641,Z7251,(R u68 Z163 68)⟩,⟨(R u4 Z982 4),(R Z4702 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1805,Z1805⟩,⟨(R u117 Z2744 117),Z6140,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3840,(R Z7538 u64 64),(R u4 Z352 4)⟩,⟨Z1153,(R (R (R Z4994 u15 15) u102 102) u109 109),Z1153,Z1153⟩,⟨Z2033,Z5539,Z2033,Z2033⟩,⟨(R u57 Z2921 57),(R Z6398 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4264 u32 32) u96 96),Z7788,(R u68 Z574 68)⟩,⟨Z1325,(R (R Z5123 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2258,(R (R Z5644 u32 32) u96 96),Z2258,Z2258⟩,⟨Z3090,Z6581,Z3090,Z3090⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4456 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1500,(R Z5283 u126 126),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5788 u106 106) u126 126),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,Z6943,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3446,(R Z7026 u64 64),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R Z4496 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1599,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1599,Z1599⟩,⟨(R u116 Z2648 116),Z5903,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u65 Z208 65),Z3712,Z7374,(R u65 Z208 65)⟩,⟨(R u53 Z1041 53),(R (R Z4927 u15 15) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),(R (R Z5468 u91 91) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2783 117),Z6224,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3883,Z7633,(R u1 Z405 1)⟩,⟨Z1205,(R (R Z5020 u15 15) u106 106),Z1205,Z1205⟩,⟨(R u121 Z2125 121),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z6454,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z639,(R Z4346 u91 91),Z639,Z639⟩,⟨Z1363,(R (R Z5195 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2319 u46 46),(R (R Z5672 u102 102) u109 109),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3183 u46 46),(R Z6685 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3538,Z7108,(R u68 (R u65 Z62 65) 68)⟩,⟨Z897,(R (R Z4558 u106 106) u109 109),Z897,Z897⟩,⟨Z1706,(R Z5365 u109 109),Z1706,Z1706⟩,⟨(R u116 Z2707 116),Z6006,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z281,Z3753,Z7439,Z281⟩,⟨Z1098,(R (R (R Z4958 u15 15) u91 91) u109 109),Z1098,Z1098⟩,⟨(R Z1949 u46 46),(R Z5499 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2836 117),Z6302,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4112 u15 15),(R Z7681 u64 64),(R Z466 u14 14)⟩,⟨Z1235,(R (R Z5049 u15 15) u126 126),Z1235,Z1235⟩,⟨Z2207,(R (R Z5607 u32 32) u96 96),Z2207,Z2207⟩,⟨Z2999,Z6498,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z695 78),(R Z4392 u109 109),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1435,Z5231,Z1435,Z1435⟩,⟨Z2445,(R Z5714 u106 106),Z2445,Z2445⟩,⟨Z3261,Z6781,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3594,Z7196,(R u4 Z150 4)⟩,⟨Z942,(R Z4628 u109 109),Z942,Z942⟩,⟨Z1765,(R (R Z5423 u91 91) u109 109),Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R Z6098 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z330,Z3806,Z7494,Z330⟩,⟨Z1127,(R (R (R (R Z4981 u15 15) u32 32) u96 96) u106 106),Z1127,Z1127⟩,⟨Z2009,(R (R Z5520 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u116 Z2897 116),(R Z6348 u64 64),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4202 u32 32) u96 96),Z7742,(R Z544 u91 91)⟩,⟨Z1299,(R Z5099 u91 91),Z1299,Z1299⟩,⟨Z2236,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2236,Z2236⟩,⟨(R u121 Z3039 121),Z6545,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z746,(R (R (R Z4432 u32 32) u96 96) u106 106),Z746,Z746⟩,⟨Z1470,(R Z5257 u102 102),Z1470,Z1470⟩,⟨(R u112 (R u110 Z2494 110) 112),(R (R Z5759 u106 106) u126 126),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3341,(R Z6855 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3647,(R Z7277 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1002 68),(R Z4716 u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,(R (R (R Z5444 u91 91) u102 102) u106 106),Z1815,Z1815⟩,⟨(R u117 Z2749 117),(R Z6166 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3859,Z7568,(R u68 Z366 68)⟩,⟨Z1162,(R (R (R Z5000 u15 15) u102 102) u126 126),Z1162,Z1162⟩,⟨Z2053,(R Z5548 u106 106),Z2053,Z2053⟩,⟨(R u57 Z2928 57),Z6406,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4296,Z7800,(R u68 Z586 68)⟩,⟨Z1330,(R Z5127 u102 102),Z1330,Z1330⟩,⟨Z2266,(R (R (R Z5648 u32 32) u96 96) u126 126),Z2266,Z2266⟩,⟨(R u116 Z3095 116),Z6602,(R u116 Z3095 116),(R u116 Z3095 116)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z4462 u32 32) u96 96) u126 126),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1518,(R Z5305 u126 126),Z1518,Z1518⟩,⟨Z2560,(R Z5805 u126 126),Z2560,Z2560⟩,⟨Z3390,(R Z6970 u64 64),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34472 ok34472)
