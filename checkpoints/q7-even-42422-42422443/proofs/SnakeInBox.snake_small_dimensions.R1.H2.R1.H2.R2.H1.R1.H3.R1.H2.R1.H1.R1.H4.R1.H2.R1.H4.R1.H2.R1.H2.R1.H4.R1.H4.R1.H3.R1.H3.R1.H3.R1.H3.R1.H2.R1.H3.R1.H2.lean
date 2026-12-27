import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s33631 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195149) (lf 7969876230037792391194) (lf 286725)) (node (lf 3825541157) (lf 9060679764) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 8486529194683838267446) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101272225) (lf 1022425977399590938) (lf 15101272225) (lf 15101272225))) (node (node (lf 1138699) (lf 3178821) (lf 7969876248729490063420) (lf 1138699)) (node (lf 1071953479747289230) (lf 12080578612) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 52232104501263) (lf 9371981929517390020684) (lf 52232104501263) (lf 52232104501263)) (node (lf 1007725) (lf 1022425979681292348) (lf 1007725) (lf 1007725))) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 65425170178103) (lf 138552827412566) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511432038939215151126) (lf 9298167937122211463254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584161841) (lf 5903651735997144842254) (lf 7584161841) (lf 7584161841))) (node (node (lf 1812127759) (lf 16912523388) (lf 1812127759) (lf 1812127759)) (node (lf 12685107373) (lf 819754096281436212) (lf 12685107373) (lf 12685107373)) (node (lf 68725987057741) (lf 1022435872064864268) (lf 68725987057741) (lf 68725987057741)) (node (lf 16577650871) (lf 8191345242015231868948) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335435) (lf 3211553) (lf 6789194542823244169252) (lf 1335435)) (node (lf 3959791659) (lf 119855828107354) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 8855364999165921312826) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 1022439171941974048) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 42334217674763) (lf 3440975) (lf 8117540277710028996676) (lf 42334217674763)) (node (lf 11879686289) (lf 112162668904506) (lf 11879686289) (lf 11879686289)) (node (lf 16175079631) (lf 1008919574282502222) (lf 16175079631) (lf 16175079631)) (node (lf 1958115) (lf 1022425980218163268) (lf 1958115) (lf 1958115))) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 131956697071716) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 1026940569861783642) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 111830139851395718072385586) (lf 6936714440123032567822) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2617548835) (lf 1080962875541815348) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 1144013269855010868) (lf 17114325179) (lf 17114325179)) (node (lf 6510338139) (lf 1022425976594284558) (lf 6510338139) (lf 6510338139)) (node (lf 2056411) (lf 8560009908611962896406) (lf 2056411) (lf 2056411)))) (node (node (node (lf 319495) (lf 3375405) (lf 8560280132286187012132) (lf 319495)) (node (lf 26941055082509) (lf 1144040758250029158) (lf 26941055082509) (lf 26941055082509)) (node (lf 1908937) (lf 1008908579166224442) (lf 1908937) (lf 1908937)) (node (lf 108203214782563297027211302) (lf 1022420480646676518) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473615) (lf 3277145) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 123158993305676) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1026940568519524436) (lf 1728595) (lf 1728595)) (node (lf 7315693613) (lf 6051171644292049518604) (lf 7315693613) (lf 7315693613))) (node (node (lf 5973155865) (lf 11543830572) (lf 5973155865) (lf 5973155865)) (node (lf 12416639157) (lf 8264952087519248678956) (lf 12416639157) (lf 12416639157)) (node (lf 123159866687640) (lf 1035953266674679908) (lf 123159866687640) (lf 123159866687640)) (node (lf 9224480056518695862450) (lf 6936651393026784149524) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88255274414894044227608580) (lf 927843786745823290) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12685025441) (lf 9372026952319524274228) (lf 12685025441) (lf 12685025441)) (node (lf 123710025195727) (lf 1022438071625023508) (lf 123710025195727) (lf 123710025195727)) (node (lf 69826975227999) (lf 7969840199041750106134) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 79791760605869320014184452) (lf 3178809) (lf 8191327243009885143088) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 126455380754476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 112158239785036) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 846777891659677752) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812111379) (lf 3539301) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 139651802185806) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995624981) (lf 126451891093588) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523751535) (lf 8191345237617185357836) (lf 8523751535) (lf 8523751535))) (node (node (lf 120409073868947) (lf 14362402902) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559963) (lf 94566053740588) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733373595) (lf 138001326563388) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023543) (lf 7010591491709087449108) (lf 2023543) (lf 2023543))) (node (node (lf 10847144912192706764806) (lf 1144026464598868044) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1613893) (lf 1144014369366638646) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 1022435872735952918) (lf 6510338137) (lf 6510338137)) (node (lf 8389533793) (lf 8117288053041151606810) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 8191345245313766752282) (lf 286739)) (node (lf 7046897705) (lf 1035945571099918422) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 9298194941127789690934) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 843875) (lf 1044959918455324698) (lf 843875) (lf 843875))) (node (node (lf 1812062219) (lf 3342661) (lf 8191327249606954909756) (lf 1812062219)) (node (lf 1450033) (lf 112162400469046) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1026933971449708622) (lf 13893198023) (lf 13893198023)) (node (lf 1007727) (lf 1022438074309378108) (lf 1007727) (lf 1007727))) (node (node (lf 10182981059645284720644) (lf 3424627) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 30239992635415) (lf 126458467762266) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 9371972927815693402198) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177961) (lf 8117261024846317568014) (lf 16175177961) (lf 16175177961))) (node (node (lf 6375563279) (lf 810742499852582956) (lf 6375563279) (lf 6375563279)) (node (lf 12685058221) (lf 837768494790950964) (lf 12685058221) (lf 12685058221)) (node (lf 139103322218715) (lf 1022398488803180558) (lf 139103322218715) (lf 139103322218715)) (node (lf 66528440295481) (lf 7231817313704694988822) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1597603) (lf 3178789) (lf 7010591500505180471332) (lf 1597603)) (node (lf 11611234467) (lf 1035953267547095140) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 1080966172667183162) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644005) (lf 846766896543399972) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 112711552868493) (lf 3424597) (lf 8191345279398627213400) (lf 112711552868493)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 16174915785) (lf 9371981930616901648462) (lf 16174915785) (lf 16174915785)) (node (lf 1859787) (lf 1044959921273897028) (lf 1859787) (lf 1859787))) (node (node (lf 963870386017198214) (lf 3441021) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925158) (lf 131956831289446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 9298239996915272777818) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007251) (lf 8191201123528620867598) (lf 2007251) (lf 2007251))) (node (node (lf 87650737709102135901454371) (lf 1144013270459334708) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819325111) (lf 9371909858729212428340) (lf 12819325111) (lf 12819325111)) (node (lf 8523620447) (lf 1044959917650018318) (lf 8523620447) (lf 8523620447)) (node (lf 8389566525) (lf 6936723451720333836310) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1368199) (lf 3244337) (lf 7969822193439333613606) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 139647037456504) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107537483) (lf 9371972912422530613306) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394310) (lf 1022435873809694758) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9731956877) (lf 3440987) (lf 9731956877) (lf 9731956877)) (node (lf 33538661834773) (lf 13691191372) (lf 33538661834773) (lf 33538661834773)) (node (lf 5704933395) (lf 1135026961187029076) (lf 5704933395) (lf 5704933395)) (node (lf 16175177957) (lf 8191029985643268849676) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563877015) (lf 12214902838) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 8264979109117012951084) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 9372026978707803340900) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 8559964871516177481748) (lf 8121131093) (lf 8121131093))) (node (node (lf 125905692598437) (lf 1026922978548154426) (lf 125905692598437) (lf 125905692598437)) (node (lf 104466222612640) (lf 8264979114614571089974) (lf 104466222612640) (lf 104466222612640)) (node (lf 140202833862863) (lf 1022405086409916438) (lf 140202833862863) (lf 140202833862863)) (node (lf 1148555360443678910) (lf 7305766419586253045782) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1646727) (lf 3309881) (lf 7969840217733447778360) (lf 1646727)) (node (lf 11879669903) (lf 139649520484396) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939107644646129676) (lf 8486466156383682871372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404901) (lf 1130507972423172152) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3422740499) (lf 3506535) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 15301640276) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 1135039055815114836) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735119) (lf 8191020979543525720078) (lf 8523735119) (lf 8523735119))) (node (node (lf 119859250946194) (lf 15033171975) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227824150620029098) (lf 981879284820557868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 1022399588180606988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121147447) (lf 7010609506107596963860) (lf 8121147447) (lf 8121147447))) (node (node (lf 15503532199) (lf 113258624122958) (lf 15503532199) (lf 15503532199)) (node (lf 55531042054213) (lf 9371909859828724056118) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332555800609) (lf 1022439171270885398) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227907) (lf 8191147086930162090010) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 8117423164328507850784) (lf 1204357)) (node (lf 15637749927) (lf 117656804851798) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 1135007169977974838) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892579) (lf 1022418281220735008) (lf 1892579) (lf 1892579))) (node (node (lf 13624254603) (lf 3293511) (lf 8191237178713918963774) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 119858981978166) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 13893165199) (lf 8265105228598277226574) (lf 13893165199) (lf 13893165199)) (node (lf 811051) (lf 1022424880303865918) (lf 811051) (lf 811051))) (node (node (lf 810731505810817156) (lf 3252619) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 139652607492186) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 9298239994716249522262) (lf 119311441649815) (lf 119311441649815)) (node (lf 958563) (lf 6936696425724523053070) (lf 958563) (lf 958563))) (node (node (lf 6375858199) (lf 94566926450732) (lf 6375858199) (lf 6375858199)) (node (lf 1135011022429913260) (lf 927840484922605620) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123160135155916) (lf 1022407284896333838) (lf 123160135155916) (lf 123160135155916)) (node (lf 66527500640313) (lf 6493974572352735019030) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 303109) (lf 3309861) (lf 8560118002699601379364) (lf 303109)) (node (lf 1532075) (lf 125353386246244) (lf 1532075) (lf 1532075)) (node (lf 13490512069) (lf 9371909862027747311674) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229124) (lf 1022425978070679588) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 918828891648401540) (lf 3408215) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92484965266054652776169490) (lf 131953878499386) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16175079625) (lf 981902372551442516) (lf 16175079625) (lf 16175079625)) (node (lf 9224444023323630321834) (lf 1044959921408114758) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797335) (lf 3359103) (lf 2214797335) (lf 2214797335)) (node (lf 9076653868811560468630) (lf 16107110512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 1026943868396666976) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023635) (lf 7969885230639977381902) (lf 2023635) (lf 2023635))) (node (node (lf 12013854883) (lf 100064484294710) (lf 12013854883) (lf 12013854883)) (node (lf 12819341497) (lf 9298167918430513791028) (lf 12819341497) (lf 12819341497)) (node (lf 69825364451407) (lf 1022413882368851988) (lf 69825364451407) (lf 69825364451407)) (node (lf 139104127525053) (lf 6936804516513626652694) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 204805) (lf 3375413) (lf 8560145025396877279270) (lf 204805)) (node (lf 103915728511141) (lf 102266124582956) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107521035) (lf 1135009369001230394) (lf 6107521035) (lf 6107521035)) (node (lf 1908841) (lf 846773493613166640) (lf 1908841) (lf 1908841))) (node (node (lf 10805715085) (lf 3342685) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 117661569302606) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 1080987063388209236) (lf 14698602707) (lf 14698602707)) (node (lf 16980484325) (lf 7231862344203410636812) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416458905) (lf 12482723847) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399003) (lf 9371864818334892130348) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608357357961290) (lf 9298240003512342544486) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389566517) (lf 6493992585651732906004) (lf 8389566517) (lf 8389566517))) (node (node (lf 8412490009117514285188) (lf 1135009369605242938) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 918834387595395126) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 828744801452490774) (lf 140202699579599) (lf 140202699579599)) (node (lf 8523849849) (lf 8560145016600784257046) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1646725) (lf 3440955) (lf 8191210153817619808312) (lf 1646725)) (node (lf 12819243151) (lf 113261777895476) (lf 12819243151) (lf 12819243151)) (node (lf 14832738501) (lf 9298140910026889052236) (lf 14832738501) (lf 14832738501)) (node (lf 132506789388457) (lf 1022435875017654328) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 16912449620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 1144052852273938516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974511) (lf 6789077437138304417806) (lf 1974511) (lf 1974511))) (node (node (lf 4228128795) (lf 15435874309) (lf 4228128795) (lf 4228128795)) (node (lf 9224227823600260169882) (lf 9371972904725949218860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817045) (lf 1022408384273760268) (lf 53332555817045) (lf 53332555817045)) (node (lf 7986798679) (lf 8191201126827155750932) (lf 7986798679) (lf 7986798679))) (node (node (lf 15503646887) (lf 119855693643860) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 9298140897932261146678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321437) (lf 1022408385213284378) (lf 15101321437) (lf 15101321437)) (node (lf 3514795) (lf 8191183115727181119514) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 8191345248612301635616) (lf 1204359)) (node (lf 12416589993) (lf 1008926172358901850) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 918836586618650682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930430971941) (lf 1022424878290599968) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11476885643) (lf 3440973) (lf 8117540274411494113342) (lf 11476885643)) (node (lf 1450153) (lf 131953610063926) (lf 1450153) (lf 1450153)) (node (lf 8781650092016033906830) (lf 9298122896727891165262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941731) (lf 1022438074443595838) (lf 1941731) (lf 1941731))) (node (node (lf 5838921751) (lf 3449251) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091735) (lf 15033368672) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 8486511200076538052698) (lf 135804116066455) (lf 135804116066455)) (node (lf 974899) (lf 8117288046444081840142) (lf 974899) (lf 974899))) (node (node (lf 15100813465) (lf 1135001673158066220) (lf 15100813465) (lf 15100813465)) (node (lf 8523341883) (lf 1008905279020630068) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 846754801915494414) (lf 1826911) (lf 1826911)) (node (lf 1007707) (lf 7231844335302459260950) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1351813) (lf 3227943) (lf 8117423166527531106340) (lf 1351813)) (node (lf 1417261) (lf 126452763656294) (lf 1417261) (lf 1417261)) (node (lf 1646789) (lf 9298140900131284402234) (lf 1646789) (lf 1646789)) (node (lf 65427989127207) (lf 1044959919126413348) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 927820697673220230) (lf 3539287) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170899) (lf 113263388508236) (lf 12148170899) (lf 12148170899)) (node (lf 1080977173958426768) (lf 117655797940308) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 7584194637) (lf 1022439175968505948) (lf 7584194637) (lf 7584194637))) (node (node (lf 3825410069) (lf 3473791) (lf 3825410069) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 17046683768) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509769) (lf 9371981940512506298464) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056371) (lf 5903633724897170210836) (lf 2056371) (lf 2056371))) (node (node (lf 55528894341157) (lf 1035927978779656246) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819308705) (lf 1035926878395613236) (lf 12819308705) (lf 12819308705)) (node (lf 6376054863) (lf 1022421578950361108) (lf 6376054863) (lf 6376054863)) (node (lf 1139548160517701820) (lf 8191183113528157863958) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 598033) (lf 3408183) (lf 8560118009296671146032) (lf 598033)) (node (lf 130304007577741) (lf 117659287601196) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 981896874993287244) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 1022435874480783408) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1319057) (lf 3391845) (lf 1319057) (lf 1319057)) (node (lf 93091568025196665124454420) (lf 126457662455886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569875) (lf 1080989262411497556) (lf 14698569875) (lf 14698569875)) (node (lf 16980484269) (lf 7010609501709550452748) (lf 16980484269) (lf 16980484269))) (node (node (lf 1269787) (lf 13825515598) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 9371873825534146887724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 1135039055815180400) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549861) (lf 7010510426915794632724) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368103) (lf 1035940073541779532) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 9371873831031705026614) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1130506870629826582) (lf 1843297) (lf 1843297)) (node (lf 8523817057) (lf 8191345243114743496726) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1384601) (lf 3309885) (lf 8191327247407931654200) (lf 1384601)) (node (lf 16040386703) (lf 123157382692916) (lf 16040386703) (lf 16040386703)) (node (lf 15906480269) (lf 9371954907919625748556) (lf 15906480269) (lf 15906480269)) (node (lf 1049465172316979368) (lf 1022421581634715708) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013756563) (lf 3441003) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 125358687682646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775720983) (lf 9371927891819419615318) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114718415) (lf 7969669057857863204878) (lf 17114718415) (lf 17114718415))) (node (node (lf 6375612439) (lf 983045) (lf 6375612439) (lf 6375612439)) (node (lf 68723570860077) (lf 9372026947921477763116) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605909) (lf 1022420478901846028) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114783959) (lf 8191237155624174780436) (lf 17114783959) (lf 17114783959))) (node (node (lf 3288670247) (lf 131948912214021) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878448541828) (lf 8855446061760190873654) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101321377) (lf 1022420479841370138) (lf 15101321377) (lf 15101321377)) (node (lf 3227913) (lf 7231979445490303877146) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 8117540254620284813338) (lf 155655)) (node (lf 7046766629) (lf 139646903238740) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 1026920778652483638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976714764448) (lf 1022438072027676698) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1006739467) (lf 3195205) (lf 8117450201319434911804) (lf 1006739467)) (node (lf 1071961176731369614) (lf 138550545711156) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12322920488879339946054) (lf 1080976068808933452) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 893003) (lf 972880880249536572) (lf 893003) (lf 893003))) (node (node (lf 10182836929063844724740) (lf 3482023) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 139652339056726) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 9371954913417183887446) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312605488510992432) (lf 7010456380421731205134) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4228079639) (lf 16912539772) (lf 4228079639) (lf 4228079639)) (node (lf 16980091067) (lf 9371765743541136310324) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556749) (lf 1022438071088152588) (lf 68725718556749) (lf 68725718556749)) (node (lf 1144050110474928310) (lf 5903651740395191353366) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1597579) (lf 3244321) (lf 6936768495413189017636) (lf 1597579)) (node (lf 3959775243) (lf 1144034161046044762) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 927843785873408058) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 1044959918857977888) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9887652990688889487364) (lf 3457359) (lf 8191327254005001420868) (lf 9887652990688889487364)) (node (lf 16174686381) (lf 113262180548666) (lf 16174686381) (lf 16174686381)) (node (lf 15101190289) (lf 9298167932724164952142) (lf 15101190289) (lf 15101190289)) (node (lf 2056431) (lf 1022435875822960708) (lf 2056431) (lf 2056431))) (node (node (lf 819738705199775878) (lf 3375485) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642742935) (lf 15301804132) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1035947769116541018) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023669) (lf 8191147080333092323342) (lf 2023669) (lf 2023669))) (node (node (lf 2885984291) (lf 1144013269854748677) (lf 2885984291) (lf 2885984291)) (node (lf 1564855) (lf 8265105214304626065460) (lf 1564855) (lf 1564855)) (node (lf 53332690001999) (lf 1022435872199081998) (lf 53332690001999) (lf 53332690001999)) (node (lf 2056379) (lf 6789140491931134230550) (lf 2056379) (lf 2056379)))) (node (node (node (lf 581639) (lf 3440941) (lf 6789194543922755797030) (lf 581639)) (node (lf 33538393350157) (lf 1144046255808168048) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 9298167921729048674362) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777095) (lf 1022421580158320678) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731789) (lf 3293529) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 125358016593996) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 1035947767908483156) (lf 5839167571) (lf 5839167571)) (node (lf 8389501005) (lf 6493893502061884063756) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268893333) (lf 12080685108) (lf 10268893333) (lf 10268893333)) (node (lf 12416639145) (lf 9371756731943835041836) (lf 12416639145) (lf 12416639145)) (node (lf 119311374549144) (lf 9298194966416557129828) (lf 119311374549144) (lf 119311374549144)) (node (lf 2007157) (lf 7010438369321756573716) (lf 2007157) (lf 2007157))) (node (node (lf 125905692565667) (lf 102263507550266) (lf 125905692565667) (lf 125905692565667)) (node (lf 12416589985) (lf 1135006070466347060) (lf 12416589985) (lf 12416589985)) (node (lf 140202833862875) (lf 1022439171136667668) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457101795695841518534718) (lf 8117414151631694954518) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1187975) (lf 3211577) (lf 8191345257408394657840) (lf 1187975)) (node (lf 8707709976289488486540) (lf 131952938975276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458639373) (lf 1135019264605585484) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751456828358694338600) (lf 1022420481854636088) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422724115) (lf 3408231) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447573) (lf 14362001492) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076869) (lf 1135033558256894036) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584211023) (lf 5534689832924518449166) (lf 7584211023) (lf 7584211023))) (node (node (lf 120409073868939) (lf 14630821978) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916399648923) (lf 1144008871808499756) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 124807724097604) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523817079) (lf 7231952420594004721684) (lf 8523817079) (lf 8523817079))) (node (node (lf 10847144912192639614982) (lf 963883579015348302) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734143692867) (lf 8265105215404137693238) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332690018337) (lf 972859991139221526) (lf 53332690018337) (lf 53332690018337)) (node (lf 8121098337) (lf 8191075029336124031002) (lf 8121098337) (lf 8121098337))))) (node (node (node (node (lf 548899) (lf 3178773) (lf 8191147090228696973344) (lf 548899)) (node (lf 11342766245) (lf 1080981567373705302) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768159698950) (lf 9371981917422762115126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811075) (lf 1022407286104293408) (lf 811075) (lf 811075))) (node (node (lf 9597722763) (lf 3162439) (lf 8560262131081817030716) (lf 9597722763)) (node (lf 1369121227708629008) (lf 113261912113206) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 13893197967) (lf 1035941170838667342) (lf 13893197967) (lf 13893197967)) (node (lf 909387) (lf 999902478013808700) (lf 909387) (lf 909387))) (node (node (lf 99516071190675) (lf 3473779) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307581975) (lf 131956025983066) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 1035945570093285462) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175177905) (lf 8191048001141289992206) (lf 16175177905) (lf 16175177905))) (node (node (lf 6375858203) (lf 810742494416699399) (lf 6375858203) (lf 6375858203)) (node (lf 16980091061) (lf 9371783757939645825076) (lf 16980091061) (lf 16980091061)) (node (lf 139103053766861) (lf 1022399588314824718) (lf 139103053766861) (lf 139103053766861)) (node (lf 8121032793) (lf 7969687076654419230742) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7231952429390097743908) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 1035953267681312868) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 8265105217603160948794) (lf 7047028805) (lf 7047028805)) (node (lf 128108474179749) (lf 1022420480512458788) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 774698310208405636) (lf 3473749) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 123157785346106) (lf 3691421747) (lf 3691421747)) (node (lf 16175079629) (lf 9298239990318203011150) (lf 16175079629) (lf 16175079629)) (node (lf 1859755) (lf 1022435875957178438) (lf 1859755) (lf 1859755))) (node (node (lf 963870385950048390) (lf 3473789) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 15436021862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 1144034160576233562) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007219) (lf 7969849201842958352398) (lf 2007219) (lf 2007219))) (node (node (lf 11208532131) (lf 837769595174993974) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866551) (lf 9371927873127721943092) (lf 140200551866551) (lf 140200551866551)) (node (lf 52232909938767) (lf 1022399588717477908) (lf 52232909938767) (lf 52232909938767)) (node (lf 8389369917) (lf 7969741119849947774998) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1630343) (lf 3260721) (lf 8560118003799113007142) (lf 1630343)) (node (lf 97318390292645) (lf 1144052852743716988) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107553867) (lf 1080966173204283450) (lf 6107553867) (lf 6107553867)) (node (lf 9076870068535266394278) (lf 1022438072832983078) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715087) (lf 3473755) (lf 10805715087) (lf 10805715087)) (node (lf 29140480991253) (lf 138552156323916) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107619411) (lf 1144034160575987796) (lf 6107619411) (lf 6107619411)) (node (lf 16980517101) (lf 7969687071156861091852) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805780629) (lf 12214919222) (lf 10805780629) (lf 10805780629)) (node (lf 833265998702641304) (lf 837764096744439852) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52233044189211) (lf 1135032458745413732) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121131061) (lf 7969687075554907602964) (lf 8121131061) (lf 8121131061))) (node (node (lf 125906229469349) (lf 1035930177802911802) (lf 125906229469349) (lf 125906229469349)) (node (lf 104466222547104) (lf 837769594302578742) (lf 104466222547104) (lf 104466222547104)) (node (lf 122610245099727) (lf 1022407285433204758) (lf 122610245099727) (lf 122610245099727)) (node (lf 1148555360443547838) (lf 7969849206241004863510) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1187973) (lf 3326265) (lf 8191201146618365050936) (lf 1187973)) (node (lf 12819243175) (lf 100067638165556) (lf 12819243175) (lf 12819243175)) (node (lf 13758980293) (lf 963882478497087564) (lf 13758980293) (lf 13758980293)) (node (lf 132506789404873) (lf 1022424879901212728) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3178857) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 15435874388) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045589) (lf 1144046255204073556) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175194343) (lf 5682272792713718054926) (lf 16175194343) (lf 16175194343))) (node (node (lf 119859250946186) (lf 15033491552) (lf 119859250946186) (lf 119859250946186)) (node (lf 9224227824150620029082) (lf 9371927868729675431980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 1022401787203895308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800679) (lf 7231970434992514236436) (lf 8523800679) (lf 8523800679))) (node (node (lf 127005875314855) (lf 1144027564110495822) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 8265123229802647207990) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321697) (lf 1044959918186889238) (lf 6510321697) (lf 6510321697)) (node (lf 3260675) (lf 6936804518712649908250) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 8191210140623480274976) (lf 1335429)) (node (lf 11879653541) (lf 1135024762902249558) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 1144014369366933558) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 846764697520144416) (lf 1859779) (lf 1859779))) (node (node (lf 10403045515) (lf 3342663) (lf 8560172060188781084734) (lf 10403045515)) (node (lf 1450157) (lf 123157516910646) (lf 1450157) (lf 1450157)) (node (lf 14966972559) (lf 8412679181188222074958) (lf 14966972559) (lf 14966972559)) (node (lf 614443) (lf 972881979761164350) (lf 614443) (lf 614443))) (node (node (lf 98966046916740) (lf 3375481) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730988573316399126) (lf 125359358771296) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 9372026971011221946454) (lf 135804250415255) (lf 135804250415255)) (node (lf 958547) (lf 7010483402019495477262) (lf 958547) (lf 958547))) (node (node (lf 6375858191) (lf 1135001672419213317) (lf 6375858191) (lf 6375858191)) (node (lf 1564735) (lf 8855364995867386429492) (lf 1564735) (lf 1564735)) (node (lf 138553499295962) (lf 1022408384407977998) (lf 138553499295962) (lf 138553499295962)) (node (lf 113643491687329514818043960) (lf 6789122477532624715798) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 565253) (lf 3326245) (lf 7010609514903689986084) (lf 565253)) (node (lf 1400971) (lf 1135032459483644004) (lf 1400971) (lf 1400971)) (node (lf 1646791) (lf 8265123232001670463546) (lf 1646791) (lf 1646791)) (node (lf 9003074085041039229092) (lf 1022435873675477028) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 12483231802) (lf 12282405043) (lf 12282405043)) (node (lf 16175079569) (lf 1026938369496236116) (lf 16175079569) (lf 16175079569)) (node (lf 1941613) (lf 1022438076188426328) (lf 1941613) (lf 1941613))) (node (node (lf 3825410071) (lf 3383707) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 9371972933313251541088) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023603) (lf 8191327224318187470862) (lf 2023603) (lf 2023603))) (node (node (lf 8338730055520019054755) (lf 963870384741597238) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819341489) (lf 9371954894725486215220) (lf 12819341489) (lf 12819341489)) (node (lf 6376087631) (lf 1022418280415428628) (lf 6376087631) (lf 6376087631)) (node (lf 1139548161054703836) (lf 7010591492808599076886) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 598021) (lf 3424565) (lf 7969885243834116915238) (lf 598021)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 1144016568390189114) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243941) (lf 1022420481317765168) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456909) (lf 3318163) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 119860592590926) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 1135030259721961556) (lf 14430134467) (lf 14430134467)) (node (lf 15906676941) (lf 6936804511016068513804) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563942553) (lf 12483354682) (lf 14563942553) (lf 14563942553)) (node (lf 33539064422427) (lf 927836086876094508) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357961242) (lf 9372026979807314968678) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852564565) (lf 7010501419716539875348) (lf 7852564565) (lf 7852564565))) (node (node (lf 8412526037914533249156) (lf 1144016568860000314) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97322144410151951708749891) (lf 9371864823832450269238) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1008928926708973774) (lf 1022418280549646358) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 8523849841) (lf 7969885235038023893014) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1253521) (lf 3473723) (lf 8560145035292481929272) (lf 1253521)) (node (lf 16040468623) (lf 12080283700) (lf 16040468623) (lf 16040468623)) (node (lf 15906480325) (lf 8486511192379956658252) (lf 15906480325) (lf 15906480325)) (node (lf 1080992019110461640) (lf 1022438074040942648) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403111059) (lf 3342697) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 17046683732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 8265123247394833252438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718439) (lf 6936651389728249266190) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375612443) (lf 15436144742) (lf 6375612443) (lf 6375612443)) (node (lf 1548349) (lf 1035922480349102124) (lf 1548349) (lf 1548349)) (node (lf 53332555817037) (lf 1022413881831981068) (lf 53332555817037) (lf 53332555817037)) (node (lf 7986798647) (lf 7969849205141493235732) (lf 7986798647) (lf 7986798647))) (node (node (lf 8486322021408760414342) (lf 123154228576340) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 9371927874227233570870) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025212065) (lf 1022413882771505178) (lf 123710025212065) (lf 123710025212065)) (node (lf 3383707) (lf 8560117997202043240474) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3293463) (lf 8560289137286418513952) (lf 1335431)) (node (lf 15637815465) (lf 1080983766262743130) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 9371864826031473524794) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 1022425977802244128) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624369291) (lf 3457357) (lf 8191327250706466537534) (lf 13624369291)) (node (lf 1450129) (lf 12214796342) (lf 1450129) (lf 1450129)) (node (lf 15101190349) (lf 9371909873022863589454) (lf 15101190349) (lf 15101190349)) (node (lf 2056429) (lf 1022439173955239998) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546404981246148614) (lf 3473785) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 138553498501216) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 8855446081551400173658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811091) (lf 8191075022739054264334) (lf 811091) (lf 811091))) (node (node (lf 15100813457) (lf 1144008872278605868) (lf 15100813457) (lf 15100813457)) (node (lf 8523341879) (lf 1026919677798547508) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034775) (lf 1022420479036063758) (lf 53332690034775) (lf 53332690034775)) (node (lf 1007675) (lf 7969714098252183502870) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1613957) (lf 3309863) (lf 8191210142822503530532) (lf 1613957)) (node (lf 26941055131661) (lf 126452897874022) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270277) (lf 9371927876426256826426) (lf 14564270277) (lf 14564270277)) (node (lf 57731273252903) (lf 1022413883576811558) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3178841) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 13690896460) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069697327248) (lf 1135024762163740756) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 7584194605) (lf 1044959922884509788) (lf 7584194605) (lf 7584194605))) (node (node (lf 5972893717) (lf 3506559) (lf 5972893717) (lf 5972893717)) (node (lf 94300641405253634983526424) (lf 139654889193596) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709622509721) (lf 1080987063925211232) (lf 123709622509721) (lf 123709622509721)) (node (lf 1859795) (lf 6051207677487115059220) (lf 1859795) (lf 1859795))) (node (node (lf 88253503491431971867082756) (lf 1080963975053443126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819243169) (lf 9298194940028278063156) (lf 12819243169) (lf 12819243169)) (node (lf 8523604055) (lf 1022424877485293588) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 7010609507207108591638) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 335897) (lf 3424567) (lf 7231979457584931782704) (lf 335897)) (node (lf 103915460010125) (lf 119858310889516) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698537163) (lf 1008918473160163404) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642341) (lf 1022438073504071728) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1450129) (lf 3424613) (lf 1450129) (lf 1450129)) (node (lf 101716973740197) (lf 131955220676686) (lf 101716973740197) (lf 101716973740197)) (node (lf 981902380672499858) (lf 125352379449428) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 15906480301) (lf 8117423153333391573004) (lf 15906480301) (lf 15906480301))) (node (node (lf 6107389979) (lf 1089620) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 981879282807242796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350227) (lf 1144046255204139120) (lf 122610379350227) (lf 122610379350227)) (node (lf 16980549813) (lf 6789194534027151147028) (lf 16980549813) (lf 16980549813))) (node (node (lf 10846928731713944436742) (lf 112159246712908) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14161600707) (lf 1026920777310175286) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051161) (lf 1022424877619511318) (lf 53332690051161) (lf 53332690051161)) (node (lf 8523751521) (lf 8560289131788860375062) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1646745) (lf 3350935) (lf 8191345261806441168952) (lf 1646745)) (node (lf 16040583311) (lf 125356405981236) (lf 16040583311) (lf 16040583311)) (node (lf 121509793800333) (lf 1026932873280389196) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110232232) (lf 882808887701962812) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14161240211) (lf 3457387) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 126458199326806) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 8412724221582542372950) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089199) (lf 8117243010447808053262) (lf 2089199) (lf 2089199))) (node (node (lf 4228128783) (lf 1089656) (lf 4228128783) (lf 4228128783)) (node (lf 68723570810925) (lf 1144008871808794668) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605901) (lf 1022421578413490188) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114783927) (lf 8560172037099036901396) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825541159) (lf 131950321729620) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878649892996) (lf 1008906380142968886) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101305049) (lf 1022421579353014298) (lf 15101305049) (lf 15101305049)) (node (lf 3260681) (lf 7969849208440028119066) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155659) (lf 3260685) (lf 8191327230915257237530) (lf 155659)) (node (lf 3825606697) (lf 139647037456468) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 9371972910223507357750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 1022439171539320858) (lf 1859683) (lf 1859683))) (node (node (lf 1812045835) (lf 3260741) (lf 8560172059089269456956) (lf 1812045835)) (node (lf 1071961176731336846) (lf 139650057355316) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 12322920488879339945998) (lf 1144026463994839116) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 892971) (lf 1022435875286089788) (lf 892971) (lf 892971))) (node (node (lf 10182981044251920580612) (lf 3359091) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307680295) (lf 123159932829786) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038389123694614) (lf 8486529212276024311894) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175194345) (lf 7231817309306648477710) (lf 16175194345) (lf 16175194345))) (node (node (lf 6375563287) (lf 17046741118) (lf 6375563287) (lf 6375563287)) (node (lf 139100906021045) (lf 8264979113515059462196) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839366271999406669900) (lf 1022439170599796748) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 8121147497) (lf 6936669408524805292054) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1335443) (lf 3277089) (lf 7231916400593078714404) (lf 1335443)) (node (lf 10994520700901422022666) (lf 1144034161180262490) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5973286983) (lf 9298086856935755857978) (lf 5973286983) (lf 5973286983)) (node (lf 130307766132901) (lf 1022408385884373028) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9887797105876965343236) (lf 3490127) (lf 8191345268403510935620) (lf 9887797105876965343236)) (node (lf 16174686377) (lf 12482936890) (lf 16174686377) (lf 16174686377)) (node (lf 16174932113) (lf 8486529207877977800782) (lf 16174932113) (lf 16174932113)) (node (lf 1958091) (lf 1022438074846249028) (lf 1958091) (lf 1958091))) (node (node (lf 963853893275631750) (lf 3391869) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135801968320663) (lf 138553766936676) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 9298194960918998990938) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 6936804512115580141582) (lf 2056437) (lf 2056437))) (node (node (lf 2886000675) (lf 1144013270325116980) (lf 2886000675) (lf 2886000675)) (node (lf 17114325175) (lf 8855401024664405458996) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 1022438071222370318) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 6936714444521079078934) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1171591) (lf 3457325) (lf 8560081975002093977638) (lf 1171591)) (node (lf 33538124849165) (lf 138547391594616) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 9371954898024021098554) (lf 1663051) (lf 1663051)) (node (lf 135805324288167) (lf 1022424878693253158) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473613) (lf 3359067) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 126457528238156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107603027) (lf 1080983764853276756) (lf 6107603027) (lf 6107603027)) (node (lf 8389500973) (lf 6936615359831718608908) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805780631) (lf 12080021511) (lf 10805780631) (lf 10805780631)) (node (lf 12416639129) (lf 819749698234925100) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905540248) (lf 9371981942711529554020) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389599349) (lf 7969669061156398088212) (lf 8389599349) (lf 8389599349))) (node (node (lf 125906229436579) (lf 963872583764852794) (lf 125906229436579) (lf 125906229436579)) (node (lf 855787295642878112) (lf 1144013269855305780) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025162959) (lf 1044959918052671508) (lf 123710025162959) (lf 123710025162959)) (node (lf 140204310257855) (lf 8191201127926667378710) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1253511) (lf 3227961) (lf 7010609525898806263864) (lf 1253511)) (node (lf 8707709974640019669132) (lf 11543707692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153092) (lf 1144026463994544204) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 108807751488355205487591464) (lf 855785090914435128) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5570207763) (lf 3424615) (lf 5570207763) (lf 5570207763)) (node (lf 134702859493557) (lf 14630469716) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133264076821) (lf 1144040757645852756) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523735143) (lf 5903624714399380570126) (lf 8523735143) (lf 8523735143))) (node (node (lf 102264984453258) (lf 15033171973) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 8265105209906579554348) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 1022395190134030348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147495) (lf 7969822183543728963604) (lf 8121147495) (lf 8121147495))) (node (node (lf 100616656707747) (lf 981897977390645326) (lf 100616656707747) (lf 100616656707747)) (node (lf 55531042021443) (lf 963870383869182006) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338081) (lf 1022438071759241238) (lf 6510338081) (lf 6510338081)) (node (lf 3162371) (lf 7969732114849716273178) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 8191183119025716002848) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 117655797940229) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 9298239977124063477814) (lf 118211393167559) (lf 118211393167559)) (node (lf 811043) (lf 1022408385615937568) (lf 811043) (lf 811043))) (node (node (lf 10403029131) (lf 3211591) (lf 8191345264005464424508) (lf 10403029131)) (node (lf 1369155862660481040) (lf 12214501430) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14966972615) (lf 113257751412814) (lf 14966972615) (lf 14966972615)) (node (lf 909355) (lf 1044938474623098940) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 3506547) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65425170161703) (lf 14630715482) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881943) (lf 9371981935014948159574) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175145137) (lf 6493974567954688507918) (lf 16175145137) (lf 16175145137))) (node (node (lf 4228046863) (lf 819749699107340332) (lf 4228046863) (lf 4228046863)) (node (lf 16980091053) (lf 8043699249423435006004) (lf 16980091053) (lf 16980091053)) (node (lf 139103322218701) (lf 1022401787338113038) (lf 139103322218701) (lf 139103322218701)) (node (lf 8121032761) (lf 8117261029244364079126) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 106501) (lf 3227941) (lf 7969822192339821985828) (lf 106501)) (node (lf 11611234443) (lf 1080989263955099748) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 8855401027962940342330) (lf 7047159881) (lf 7047159881)) (node (lf 130307497435301) (lf 1022421580024102948) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918813498284261508) (lf 3490133) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (node (lf 15101173905) (lf 1135020364117508174) (lf 15101173905) (lf 15101173905)) (node (lf 2056363) (lf 1022438074980466758) (lf 2056363) (lf 2056363))) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 138553901154406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 8486529217773582450784) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 8117423154432903200782) (lf 2056439) (lf 2056439))) (node (node (lf 11476967587) (lf 918834388467810358) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 8486511179185817124916) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451415) (lf 1022405086275698708) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852565098911132447113276) (lf 6936768487716607623190) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 204807) (lf 3309873) (lf 7010609516003201613862) (lf 204807)) (node (lf 97318390292621) (lf 98967589650476) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214667) (lf 9298239979323086733370) (lf 5302214667) (lf 5302214667)) (node (lf 8781695141208057757862) (lf 1044959919260631078) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456911) (lf 3490139) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 139651667968076) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586627) (lf 1026943867054456916) (lf 6107586627) (lf 6107586627)) (node (lf 16175177933) (lf 8191048000041778364428) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416393365) (lf 12482723845) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 9371783753541599313964) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 1144039658134372452) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389566565) (lf 8191048004439824875540) (lf 8389566565) (lf 8389566565))) (node (node (lf 125906229502117) (lf 1080966174076698682) (lf 125906229502117) (lf 125906229502117)) (node (lf 104465954111648) (lf 9371783759039157452854) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202699612375) (lf 1022408384944848918) (lf 140202699612375) (lf 140202699612375)) (node (lf 1148555359906676926) (lf 8117423158830949711894) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1253509) (lf 3359035) (lf 8560136028093227171896) (lf 1253509)) (node (lf 11879637135) (lf 102266661453876) (lf 11879637135) (lf 11879637135)) (node (lf 14832738507) (lf 8265123241897275113548) (lf 14832738507) (lf 14832738507)) (node (lf 132506789404841) (lf 1022425979412856888) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403094675) (lf 3211625) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 16107044948) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 138546787582036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114734831) (lf 5903633721598635327502) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214813719) (lf 15301910628) (lf 2214813719) (lf 2214813719)) (node (lf 9224227824150619963546) (lf 9298167914032467279916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1022405085738827788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800663) (lf 7969840197942238478356) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282290339) (lf 117656670355540) (lf 12282290339) (lf 12282290339)) (node (lf 97926090784102505085681668) (lf 8855419040162426601526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288929) (lf 1022405086678351898) (lf 6510288929) (lf 6510288929)) (node (lf 3293443) (lf 7969822186842263846938) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 8117540257918819696672) (lf 1597573)) (node (lf 12416524453) (lf 1144031962157006934) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 9372080996614564446262) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 1022420480244023328) (lf 1859747) (lf 1859747))) (node (node (lf 11476787339) (lf 3375433) (lf 7969885257028256448574) (lf 11476787339)) (node (lf 11879686289) (lf 125356540198966) (lf 11879686289) (lf 11879686289)) (node (lf 16040714383) (lf 8486466157483194499150) (lf 16040714383) (lf 16040714383)) (node (lf 109412288176133264657432618) (lf 1022435875420307518) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 98966248267908) (lf 3408249) (lf 98966248267908) (lf 98966248267908)) (node (lf 101717107957911) (lf 126458870415456) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1144031961552978006) (lf 118211661586583) (lf 118211661586583)) (node (lf 958515) (lf 7231844330904412749838) (lf 958515) (lf 958515))) (node (node (lf 1318945) (lf 1135001673023848492) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 927840487338524724) (lf 4228341815) (lf 4228341815)) (node (lf 138553297944780) (lf 1022413881966198798) (lf 138553297944780) (lf 138553297944780)) (node (lf 1024123) (lf 6936696430122569564182) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1155205) (lf 3162407) (lf 7231970443788607258660) (lf 1155205)) (node (lf 12550758563) (lf 1144039658738401380) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 8855419042361449857082) (lf 14564270279) (lf 14564270279)) (node (lf 9003074083391570215076) (lf 1022438072698765348) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13892722831) (lf 3473751) (lf 13892722831) (lf 13892722831)) (node (lf 12550840499) (lf 138550948364346) (lf 12550840499) (lf 12550840499)) (node (lf 1080987069697327304) (lf 1035945568885194836) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 7584194661) (lf 1022439175700070488) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893719) (lf 3408255) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136309) (lf 139654083887216) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297584074776) (lf 8855473106447699329120) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056419) (lf 8191345238716696985614) (lf 2056419) (lf 2056419))) (node (node (lf 1351717) (lf 981884783251111990) (lf 1351717) (lf 1351717)) (node (lf 12819341473) (lf 8855464075059188760628) (lf 12819341473) (lf 12819341473)) (node (lf 8523604059) (lf 846758100450377748) (lf 8523604059) (lf 8523604059)) (node (lf 1139548161054703804) (lf 7305739397988488773654) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 204817) (lf 3473717) (lf 6936804530807277813808) (lf 204817)) (node (lf 130304007577765) (lf 113261241024556) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980291) (lf 9372080998813587701818) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 1022424879364341808) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187981) (lf 3514795) (lf 1187981) (lf 1187981)) (node (lf 93091568025198314593337380) (lf 123159127523406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1144037459110920276) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 7010591487311040937996) (lf 15906676909) (lf 15906676909))) (node (node (lf 14564139161) (lf 13691297868) (lf 14564139161) (lf 14564139161)) (node (lf 34638576115755) (lf 927836089292013612) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357895706) (lf 1135033558257041510) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7852564533) (lf 7231862348601457147924) (lf 7852564533) (lf 7852564533))) (node (node (lf 8412526040113556504708) (lf 1144016568994218042) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 8265069186607118663734) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621446862) (lf 846759199962005526) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 8523849825) (lf 8117540252421261557782) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1384593) (lf 3506491) (lf 7969876246530466807864) (lf 1384593)) (node (lf 12819193999) (lf 117659824472116) (lf 12819193999) (lf 12819193999)) (node (lf 13758931085) (lf 8855446073854818779212) (lf 13758931085) (lf 13758931085)) (node (lf 1080992019110461608) (lf 1044959920468590648) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12013723795) (lf 3359083) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 119861129461846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 981902374564741206) (lf 1761367) (lf 1761367)) (node (lf 16040911055) (lf 7010438366023221690382) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214780943) (lf 16107217008) (lf 2214780943) (lf 2214780943)) (node (lf 33539064504365) (lf 9371981911925203976236) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057755) (lf 1022418279878557708) (lf 68725987057755) (lf 68725987057755)) (node (lf 7986667575) (lf 8191210134026410508308) (lf 7986667575) (lf 7986667575))) (node (node (lf 1384489) (lf 125353386082388) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 8412724203990356328502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321433) (lf 1022418280818081818) (lf 15101321433) (lf 15101321433)) (node (lf 3178761) (lf 7010609509406131847194) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3326231) (lf 6789149506826970382372) (lf 1597575)) (node (lf 15637881001) (lf 1080983766396960858) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 8043708259921224646714) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280644) (lf 1022435873407041568) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 8560262132181328658494) (lf 7453250302387237781643)) (node (lf 1974449) (lf 138550679928886) (lf 1974449) (lf 1974449)) (node (lf 16174932173) (lf 981897976518230094) (lf 16174932173) (lf 16174932173)) (node (lf 1941707) (lf 1130525565012131902) (lf 1941707) (lf 1941707))) (node (node (lf 118207768879251) (lf 3539321) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 139653010145376) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 9298167939321234718810) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811059) (lf 8560009904213916385294) (lf 811059) (lf 811059))) (node (node (lf 123156108083344) (lf 837768495663366196) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819325111) (lf 1080962874132299828) (lf 12819325111) (lf 12819325111)) (node (lf 53332690034767) (lf 1022421578547707918) (lf 53332690034767) (lf 53332690034767)) (node (lf 2072827) (lf 8117288050842128351254) (lf 2072827) (lf 2072827)))) (node (node (node (lf 122887) (lf 3326247) (lf 7969876235535350530084) (lf 122887)) (node (lf 24741897609229) (lf 1135033558995271782) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 8486511182484352008250) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 1022418281623388198) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140973581) (lf 3211609) (lf 1140973581) (lf 1140973581)) (node (lf 12282388643) (lf 117661435084876) (lf 12282388643) (lf 12282388643)) (node (lf 1080987069697294480) (lf 1144031961552699476) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8389501029) (lf 1044959923018727518) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825475609) (lf 3539327) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289750265880) (lf 810742496564248620) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123159866687688) (lf 9298240000213807661152) (lf 123159866687688) (lf 123159866687688)) (node (lf 1859763) (lf 6124994653782087483412) (lf 1859763) (lf 1859763))) (node (node (lf 88255274378863047984037892) (lf 100064484589622) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685090993) (lf 9371981916323250487348) (lf 12685090993) (lf 12685090993)) (node (lf 8523604047) (lf 1022425976996937748) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 7231970436092025864214) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598041) (lf 3473719) (lf 8117423173124600873008) (lf 598041)) (node (lf 6936768500368374268044) (lf 123156845821996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504387) (lf 1026932871938080844) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738633) (lf 1022439173015715888) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 3457381) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 13825409102) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 1144039658134208596) (lf 48933972369477) (lf 48933972369477)) (node (lf 1957999) (lf 8191210129628363997196) (lf 1957999) (lf 1957999))) (node (node (lf 50031738707987) (lf 1106004) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178115550791936065562) (lf 1008900880974118956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350171) (lf 9372081028500401651824) (lf 122610379350171) (lf 122610379350171)) (node (lf 16443547829) (lf 6936768486617095995412) (lf 16443547829) (lf 16443547829))) (node (node (lf 10847144904496058220550) (lf 1144026463994478597) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161633475) (lf 1035927976699134006) (lf 14161633475) (lf 14161633475)) (node (lf 6510338141) (lf 1022425977131155478) (lf 6510338141) (lf 6510338141)) (node (lf 8389599345) (lf 7010483408616565243930) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1646761) (lf 3547567) (lf 8560280143281303289912) (lf 1646761)) (node (lf 855780697633505422) (lf 126455917625396) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8707854107422429315212) (lf 8855473095452583051340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992018976014504) (lf 1022424880169648188) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7748434236364146507923) (lf 3506539) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 131955757547606) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641372183) (lf 8486511197877514797142) (lf 52232641372183) (lf 52232641372183)) (node (lf 1958095) (lf 8191029986742780477454) (lf 1958095) (lf 1958095))) (node (node (lf 6375612431) (lf 983047) (lf 6375612431) (lf 6375612431)) (node (lf 11658900734477227950124) (lf 9372080991117006307372) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 53332555767885) (lf 1022424876948422668) (lf 53332555767885) (lf 53332555767885)) (node (lf 16577781975) (lf 8191327227616722354196) (lf 16577781975) (lf 16577781975))) (node (node (lf 7046766631) (lf 131948912214023) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 1130507970409906202) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293449) (lf 8117423161029972967450) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286731) (lf 3293453) (lf 8560262112390119358490) (lf 286731)) (node (lf 7046832169) (lf 1026938371845161046) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 1035927977907241014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827491) (lf 1130525562596212762) (lf 827491) (lf 827491))) (node (node (lf 2885787659) (lf 3293509) (lf 8117540273311982485564) (lf 2885787659)) (node (lf 1071961176328683662) (lf 102266795671606) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644899552838074382) (lf 1008919572671791182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909411) (lf 990895278759051324) (lf 909411) (lf 909411))) (node (node (lf 83418980840614172431630340) (lf 3391859) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307680279) (lf 125358956118106) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748167) (lf 1026938370838528086) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194289) (lf 7969687072256372719630) (lf 16175194289) (lf 16175194289))) (node (node (lf 4228079631) (lf 17046757502) (lf 4228079631) (lf 4228079631)) (node (lf 139100906021037) (lf 8855274923874838855732) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890977997) (lf 1044959917515800588) (lf 123709890977997) (lf 123709890977997)) (node (lf 8121147481) (lf 7010456384819777716246) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1597587) (lf 3359011) (lf 8560081973902582349860) (lf 1597587)) (node (lf 1417387) (lf 1144037459715145824) (lf 1417387) (lf 1417387)) (node (lf 7047028807) (lf 9371873833230728282170) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644037) (lf 1022418281489170468) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9887797121270329483268) (lf 3375445) (lf 8560280149878373056580) (lf 9887797121270329483268)) (node (lf 16174686353) (lf 117660227125306) (lf 16174686353) (lf 16174686353)) (node (lf 15101173961) (lf 9298194954321929224270) (lf 15101173961) (lf 15101173961)) (node (lf 1958059) (lf 1022439174357893188) (lf 1958059) (lf 1958059))) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 139653278580836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 9371981937213971415130) (lf 1777753) (lf 1777753)) (node (lf 2007267) (lf 8191183109130111352846) (lf 2007267) (lf 2007267))) (node (node (lf 3422904355) (lf 1144013269854748679) (lf 3422904355) (lf 3422904355)) (node (lf 2089151) (lf 963869284357554228) (lf 2089151) (lf 2089151)) (node (lf 69825498701903) (lf 1022439170734014478) (lf 69825498701903) (lf 69825498701903)) (node (lf 8389566557) (lf 8191093041535610290198) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1237127) (lf 3211569) (lf 6936804525309719674918) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 139646903238776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 1026922977675739194) (lf 5302231115) (lf 5302231115)) (node (lf 128108608413863) (lf 1022425978204897318) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288604689) (lf 3391835) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 131955086458956) (lf 1482805) (lf 1482805)) (node (lf 5704933443) (lf 119854821228628) (lf 5704933443) (lf 5704933443)) (node (lf 7315497005) (lf 6936651388628737638412) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416393367) (lf 12080701492) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 9371765739143089799212) (lf 12416622761) (lf 12416622761)) (node (lf 123159866572952) (lf 9298240002412830916708) (lf 123159866572952) (lf 123159866572952)) (node (lf 8121131109) (lf 8191029990041315360788) (lf 8121131109) (lf 8121131109))) (node (node (lf 99517413531813) (lf 981886982274367546) (lf 99517413531813) (lf 99517413531813)) (node (lf 104466222612656) (lf 9372080995515052818484) (lf 104466222612656) (lf 104466222612656)) (node (lf 140202833862871) (lf 1022401787874983958) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443678942) (lf 8560136009401529499670) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1384583) (lf 3277113) (lf 7231970454783723536440) (lf 1384583)) (node (lf 8707709976289488437388) (lf 138550008840236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285601153036) (lf 8265105227498765598796) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 108807751488355205353373736) (lf 1022421581366280248) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 15033172052) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 131949449314388) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449927759) (lf 6789068429939049660430) (lf 7449927759) (lf 7449927759))) (node (node (lf 119857170497674) (lf 15033475168) (lf 119857170497674) (lf 119857170497674)) (node (lf 105015911211163) (lf 9371909854331165917228) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 1022398488668962828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121147479) (lf 8560117993903508357140) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282306727) (lf 981897977524863054) (lf 12282306727) (lf 12282306727)) (node (lf 46734412161093) (lf 9298122883533751631926) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321753) (lf 999881587292880918) (lf 6510321753) (lf 6510321753)) (node (lf 3195139) (lf 7969786158045244817434) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 8191201133424225517600) (lf 1138821)) (node (lf 12416524455) (lf 117656670634070) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 9372026953419035902006) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876195) (lf 1022413883174158368) (lf 1876195) (lf 1876195))) (node (node (lf 11476770955) (lf 3260743) (lf 7969876249829001691198) (lf 11476770955)) (node (lf 1369155862660448272) (lf 117659958689846) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16040714439) (lf 1135020364117213262) (lf 16040714439) (lf 16040714439)) (node (lf 811083) (lf 1044959920737026108) (lf 811083) (lf 811083))) (node (node (lf 83572884127876) (lf 3539315) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730989123407855654) (lf 138553095848026) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1080981566367072342) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587504) (lf 6789122473134578204686) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6375530511) (lf 837764097616855084) (lf 6375530511) (lf 6375530511)) (node (lf 139100905971885) (lf 8855355988668131672116) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135030266232520908) (lf 1022405085873045518) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8120901689) (lf 8191048005539336503318) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 172037) (lf 3260709) (lf 8117396144929766834212) (lf 172037)) (node (lf 1400995) (lf 125353252028516) (lf 1400995) (lf 1400995)) (node (lf 12101532535098123534404) (lf 963872582892437562) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 134705543946405) (lf 1022424878559035428) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7527046280383705464964) (lf 3359063) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (node (lf 16174915729) (lf 1144027563506466894) (lf 16174915729) (lf 16174915729)) (node (lf 1663147) (lf 1022439174492110918) (lf 1663147) (lf 1663147))) (node (node (lf 1677910037) (lf 3539325) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 139653412798566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 8855464099248444571744) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023651) (lf 8191210130727875624974) (lf 2023651) (lf 2023651))) (node (node (lf 12013838499) (lf 927841587722567734) (lf 12013838499) (lf 12013838499)) (node (lf 17114325175) (lf 8855446060660679245876) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 1022407285298987028) (lf 6376087639) (lf 6376087639)) (node (lf 139104664395965) (lf 8191147084731138834454) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 598023) (lf 3309875) (lf 7969849215037097885734) (lf 598023)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107521091) (lf 9372026955618059157562) (lf 6107521091) (lf 6107521091)) (node (lf 9076870067985174806694) (lf 1022418282294476848) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187983) (lf 3539291) (lf 1187983) (lf 1187983)) (node (lf 33538930286613) (lf 13825114190) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586579) (lf 1035951066443415636) (lf 6107586579) (lf 6107586579)) (node (lf 16175177901) (lf 6493974566855176880140) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563877013) (lf 12483338298) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399027) (lf 9298077842039919706156) (lf 34638710399027) (lf 34638710399027)) (node (lf 52232909840411) (lf 9372081021903331885156) (lf 52232909840411) (lf 52232909840411)) (node (lf 8389566549) (lf 8191075026037589147668) (lf 8389566549) (lf 8389566549))) (node (node (lf 6641602578041397330052) (lf 102263507845178) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103366442483872) (lf 8265060179407863906358) (lf 103366442483872) (lf 103366442483872)) (node (lf 140202699612367) (lf 1022413882503069718) (lf 140202699612367) (lf 140202699612367)) (node (lf 9408965512754617893054) (lf 8191210135125922136086) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1384581) (lf 3391803) (lf 7969849224932702535736) (lf 1384581)) (node (lf 16040468647) (lf 112162266251316) (lf 16040468647) (lf 16040468647)) (node (lf 13758980237) (lf 981896877006602316) (lf 13758980237) (lf 13758980237)) (node (lf 132506789388489) (lf 972878681226281016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013707411) (lf 3260777) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 983124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 139646433427540) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194319) (lf 6493929531958414721038) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214813711) (lf 15301927012) (lf 2214813711) (lf 2214813711)) (node (lf 9224218816401005428890) (lf 9298185928430976794668) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810525) (lf 1022407284762116108) (lf 1810525) (lf 1810525)) (node (lf 8523800631) (lf 8117414150532183326740) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005875298467) (lf 117656804573268) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681079912863791333380) (lf 981884782378696758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212121) (lf 1022407285701640218) (lf 123710025212121) (lf 123710025212121)) (node (lf 3416479) (lf 8117396139432208695322) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 8191327234213792120864) (lf 1138823)) (node (lf 15637749925) (lf 1008926172224684122) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 8265060181606887161914) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 1022421579755667488) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3375437) (lf 8191246185913173721150) (lf 13624270987)) (node (lf 16174686381) (lf 126456051843126) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 963883578008715342) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958125) (lf 1130522266477199422) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 131956428636256) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 8412724223781565628506) (lf 122609976533143) (lf 122609976533143)) (node (lf 974947) (lf 7969714093854136991758) (lf 974947) (lf 974947))) (node (node (lf 1297089471455625232) (lf 1135001672419213319) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705591) (lf 981883680853753908) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553499295948) (lf 1022418280012775438) (lf 138553499295948) (lf 138553499295948)) (node (lf 1040507) (lf 7010483406417541988374) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1220741) (lf 3211559) (lf 8191201135623248773156) (lf 1220741)) (node (lf 12550758539) (lf 1080990363466727526) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 981886981401952314) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 1022439172210409508) (lf 1892455) (lf 1892455))) (node (node (lf 13892706443) (lf 3490135) (lf 13892706443) (lf 13892706443)) (node (lf 12148170915) (lf 139650460008506) (lf 12148170915) (lf 12148170915)) (node (lf 1008919579920498832) (lf 1080981565829988436) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8389533805) (lf 1044959922616074328) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214797333) (lf 3441023) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119897) (lf 16912449656) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297449857048) (lf 9298194964217533874272) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056403) (lf 8560289127390813863950) (lf 2056403) (lf 2056403))) (node (node (lf 55528357404707) (lf 1026920779524898870) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819308721) (lf 9371972909123995729972) (lf 12819308721) (lf 12819308721)) (node (lf 69825364418639) (lf 1022420479438716948) (lf 69825364418639) (lf 69825364418639)) (node (lf 1139548161054572732) (lf 8117396137233185439766) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 335889) (lf 3522869) (lf 8191183127821809025072) (lf 335889)) (node (lf 103915728511117) (lf 11543412780) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 963882476215369804) (lf 14698520779) (lf 14698520779)) (node (lf 57731273498697) (lf 1022425978875985968) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879587985) (lf 3375461) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 125358150811726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569923) (lf 1035953265466703956) (lf 14698569923) (lf 14698569923)) (node (lf 16980484301) (lf 8191183108030599725068) (lf 16980484301) (lf 16980484301))) (node (node (lf 7969822190145161576596) (lf 13691314252) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550665770) (lf 9298086849239174463532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584816600607743361050) (lf 1144040757646000230) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7852433461) (lf 6789149498030877360148) (lf 7852433461) (lf 7852433461))) (node (node (lf 8412526040113757855876) (lf 963882479503720524) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624713411) (lf 9298086854736732602422) (lf 13624713411) (lf 13624713411)) (node (lf 1144036915530088654) (lf 1022420479572934678) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 8523817073) (lf 8191327228716233981974) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1646737) (lf 3522875) (lf 8117450199120411656248) (lf 1646737)) (node (lf 12819161231) (lf 119858847760436) (lf 12819161231) (lf 12819161231)) (node (lf 14832738445) (lf 9298167931624653324364) (lf 14832738445) (lf 14832738445)) (node (lf 8855486620552901755048) (lf 855787289937690684) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161207443) (lf 3391851) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 123159664394326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 9298140915524447191126) (lf 52232775721031) (lf 52232775721031)) (node (lf 1958119) (lf 7231799294908138962958) (lf 1958119) (lf 1958119))) (node (node (lf 4228128791) (lf 16107233392) (lf 4228128791) (lf 4228128791)) (node (lf 68723570860085) (lf 9298239971626505338924) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 846753702403866636) (lf 51133398294605) (lf 51133398294605)) (node (lf 17114783975) (lf 8560145015501272629268) (lf 17114783975) (lf 17114783975))) (node (node (lf 2751782949) (lf 126452897726548) (lf 2751782949) (lf 2751782949)) (node (lf 1026930679425286276) (lf 8486511180285328752694) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025179297) (lf 846761398985261082) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211529) (lf 8191201130125690634266) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3178785) (lf 7231871364596804927524) (lf 1204363)) (node (lf 1400875) (lf 119855693889626) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 8265069188806141919290) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 1022438072430329888) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155085) (lf 3408207) (lf 8191345265104976052286) (lf 1155085)) (node (lf 132503030833321) (lf 139650191573046) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101190345) (lf 9298140911126400680014) (lf 15101190345) (lf 15101190345)) (node (lf 1941675) (lf 1044959920871243838) (lf 1941675) (lf 1941675))) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 126459138850916) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 9371954915616207143002) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 6789140487533087719438) (lf 679987) (lf 679987))) (node (node (lf 1335331) (lf 98961684070407) (lf 1335331) (lf 1335331)) (node (lf 1564859) (lf 98964100251700) (lf 1564859) (lf 1564859)) (node (lf 69825498701915) (lf 1022424877082640398) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089211) (lf 8191075027137100775446) (lf 2089211) (lf 2089211)))) (node (node (node (lf 188423) (lf 3309867) (lf 8117450188125295378468) (lf 188423)) (node (lf 33538393350181) (lf 1144040758115811430) (lf 33538393350181) (lf 33538393350181)) (node (lf 1777865) (lf 8855446063959214129210) (lf 1777865) (lf 1777865)) (node (lf 108203214782563847118798886) (lf 846767996055027750) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731791) (lf 3227993) (lf 2214731791) (lf 2214731791)) (node (lf 12282388627) (lf 119860458373196) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069563076752) (lf 1008926169741606996) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 7315693645) (lf 5903597691702104670220) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972959257) (lf 11543814188) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 8043591158634331406380) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 9372026976508780085344) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1728691) (lf 6789077440436839301140) (lf 1728691) (lf 1728691))) (node (node (lf 88255274414891845003001860) (lf 1135007170581987382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685090977) (lf 9298239976024551850036) (lf 12685090977) (lf 12685090977)) (node (lf 123710025195735) (lf 1022435872601735188) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523604031) (lf 7305757412386998288406) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 598057) (lf 3522871) (lf 8191210149419573297200) (lf 598057)) (node (lf 8707709976289488486564) (lf 125355869110316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504331) (lf 1035940071327039564) (lf 14698504331) (lf 14698504331)) (node (lf 66527500738601) (lf 1044959919931719728) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1543675923) (lf 3506533) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 138552290541646) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369429) (lf 1080990361923141716) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584211047) (lf 8191327223218675843084) (lf 7584211047) (lf 7584211047))) (node (node (lf 50031738707979) (lf 14362386518) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124557991190806554) (lf 1080958476085788716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733439131) (lf 1144052852273938552) (lf 121510733439131) (lf 121510733439131)) (node (lf 138554908639412) (lf 6936804515414115024916) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 88859811120682653817520134) (lf 1144026463994478599) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8338874188302428700867) (lf 1080963973643927606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051105) (lf 972859989528608790) (lf 53332690051105) (lf 53332690051105)) (node (lf 8389599329) (lf 7231844337501482516506) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 7379454317793767374980) (lf 3359043) (lf 8191210156016643063868) (lf 7379454317793767374980)) (node (lf 1071961176731369638) (lf 131953475846196) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1695823) (lf 1035940072535146572) (lf 1695823) (lf 1695823)) (node (lf 893027) (lf 891816086956720188) (lf 893027) (lf 893027))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 14362280022) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151174) (lf 8855446079352376918102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 8559964868217642598414) (lf 1974385) (lf 1974385))) (node (node (lf 6375858209) (lf 1106040) (lf 6375858209) (lf 6375858209)) (node (lf 12685107381) (lf 819754093865517108) (lf 12685107381) (lf 12685107381)) (node (lf 68725987057749) (lf 1022425976460066828) (lf 68725987057749) (lf 68725987057749)) (node (lf 16577781943) (lf 8560262109091584475156) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288670245) (lf 8926462036) (lf 3288670245) (lf 3288670245)) (node (lf 56629748359235) (lf 9371954895824997842998) (lf 56629748359235) (lf 56629748359235)) (node (lf 15101304993) (lf 1022424877887946778) (lf 15101304993) (lf 15101304993)) (node (lf 3326217) (lf 8191210137324945391642) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p33631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3a8f8c4cb0b5a154a451c903114532fe2738cbea3df18040ce51ed85aa237646e890310a947ae01a8039052e089c13051e9848e236c48c8842a1d343a439051e7837238aa8f2c1f71c9931de0308c77014d478e37687c8a3c31bac32551df8de24562472c8e5123222828eec90311b9476e372863c8ff324443fc8060a3b3236c48c8928a377051c03f4817923e205a4e9c15113a5241e49389070e4132fe65f8105117a2036490880ca20f46ec0cb48019002441c1484b4986ee2d22669cb4306ee2d3265fc4290a6d31de8e587f698e3208c0cb4c5b8aea316a636ccbf0b0631b262dc57b0af2316a631cc7118c631dc2bb8cd298c715c42b98c6298e33474638857d1991475e147833d10ca21228eac4b300fd474e02280490501474617c827e90b7246442d51cf8eaa242648c89090e4122fe48888bea37722fc4888822993f327c8dd8cf6993f16b42db8c9ea39b1dc427f91410c79472e4908800a393054c4e9c0d700fd266e4cd837913a5471e06c807ea38b1c341e7486d8af6056c43651c390de21623fdc0610ff623028e0c3bd0e1d20b6488882ca37f033c03f51bd82aa01fa0b5c29d079905a60b5801f02d146ee2d88c98854f0a9c152807ea37308841bc835aa36f0a5c8dac6f1050546ce198832901e6051c09251b18f421be422d87cf0e6215928cdc7a10ad2159c352919aa2b71e7c37d915aa35f1e64157815b2192154c8d6c87710fa233a8d5c79f0eee1bcc3e4518f8eea463a8c0d1810f9122ce48c88b2a3531b8c44fc695113e120a8d3c8d51149469606d807ea34721f443b51a1852609fa473c90311cd44f63cd83972279467e3cd82af072a0d5a8ced0df1245466e39887cea333132c2cd8550a32f1e6c0ad85a10aa9462e3d1918aa32b453435851438c12450a8c9c0cd01714646354873b0ad5463e08c8312a31b100431e518b86d21cac3da51898d961ed28c3c7a305760e741b85185887a01fa858c7a311ee0dbc85882c10586454a86dc7a30f6e1ee439590daa15f1fec03048f78f461abc11a8237215d21964888864913f23dc493889e90d3234c434518389961402291c7a30dda148a8c0c73306d145fe0a8834aa2fb0e0c86548fb91f61a528bdc6ed0f8d432e3d187b90f6e1a7c39590caa2c71b3c22d9162a2f31bc413f51778b121edc394856488b31e8c39f82c1058611642b6517589ca426a492c74f173d1fbe3f78924a2af1e8c1189156a2e708c43585161a2c222ca462c933118945c603b916f80f6067285fc7a30f6a1cac85f516d882a42b28b5c6ed0f9944b6030912d067d45a6079812a8a8314a4280453d8a7a01ec2a051678706164a8b2c7a30a470e843e6451d8a461cc428e51638dde1ac28b0c919126d19063048640a2bf184437a84150efa193a8aec7790f8d456e1d687c891eb0ebc3e447f38fe623d434a5159853a1c3a8abc39f06d92336151870e8fe31fc44665155924e231a8a9c45f08b1454604d816108b31174015445588b2115401544bb8976231a8a7c02702cd451e8a38936a29b184c30a802a9137240c44d50cd8b1a43328a5c4c50aee15428a4c2310505451e48c88e4a17342e434a5145871a43ca8a1c4010c8145064738903116944fe34a88cb120623ea89ec2af06ad44ee0a48122a273130c27f5137918a24cc44b513589a21492899c8c51266248a898c6f721f144be19e8061225b219c3fdc8ff0ff544ae1ea841885f300e410581ab03a50bbe177872b05f144a6268856681df03c40778740a24f0ad41b4512582461e0409240ab8de202c405586cd0123024411986b0a2470acc195410d806e0acc15f810ca15b1dfc85651218866123c25c511f806e053403f511d835607440e7875d05e5446e0d581d0a233085c33c5117841a082c12f441d8866123420e511582aa110c888511388a61ac2888c049041e01fa887c0ed021944361028338a217089c36d910988ae1ac2883c921108d4416025843700fd440e12d90faa20303b4173810ca1ff43ec05686db04bd43f61b08164a1f700d4055482b924220aa009c049002543e61058049035607ca009c1f3002601fa445c91f111543de253807e90db1e54389855506b2231438a87f312461eb2389c79510da21d43f987f1124623342a985550e261a0c3d650f58df60e9c3e450f38f3a1b443ac87b4a1e31e5c3b7839b0f8543be220807ea1db19fc3d689230fe621b448283570d221c8233fc67f0d0a43ae390835721d3242448c8870a1cf03ac08950c58f42170486250e5913a1a543f888fca1c7130c29484fea1c31bf424c50bb89a21e8485d856d08ba106286fc93310d9079615e834303ca0ca225dc7ef126912d625a80770975136626c856ca1bb1b641c68262a17b181c3aa86c12179436e34f8368a1b31b5c2c850d7856a0bda86ac8c5098a0fac3f988a709d918c63078630a1a71e043a050d1836a0a2412350cf8f42115c2b550cd8dae1ee2865c39f06d143260ad835ea18f1e8426885cb218b116c2b250c38f4213442e5845b0ad9430649a886f924e21ba85fc23106d142f60dc8620a177116c268856ca173249c47b50b78f3213142bc8550a16b1e640ad835a926324cc49850b38fe224ea858c56b0e7e0dba857c56b09b3135c26c802aa15b184437b81f10c9d42ae3bd87ce8ceb168c2238401090519ce339807d0ce9) (ReplayFast.packedGroup 6 0x1d643d952598f2e0e6415687c3120e24d292bc7f1107d48b6368922ca4ab0fac88e5253828e048a928c21d0ced493e10e867aa49b112c26588e311d245548d388b70ab2121c0c08504a4973f4c0c69094a4930a0c142822f03e542de265852b216e491e27f924591662322921c23106d149068998554a47f0e6443b920ea47b0ab41ac523b8e4643d291cc7f7109a0a3a91bc65521db1afc876511d8aee44744785235926a48ce8aa88f0a26744cc3d652318d8a1eb2803cfed0f1a401a917c11b102e1faa916c7590c6148ae36b87b2a453024c05c52278d3a1eca14dc29b053201fa479c573089223ca912c6fb22b9488e1d392218df61f3290fc61d243b13b490dc8ad11bd48661b99156a42f1b5c2c587b2a42b1de487a51fb870643ca8f8c45b0b1215928c6c44b231a42da8edc6d70f69473637c915ca3731b5c3dc51b3899615ec8d7c4490aa146a62c38564a3331be42e487c6a31b232c4518484a303084c0eb5177898a452e2258550a23b13b445488c8a20303cc09150ff8fee213414850fd8b7e13442b250ed87d61872864c6bd0f5942ee06b819ca167086c33d4f998df21f1a63bc7e50fd523c622488f093a700b463b4933888e46a2493c79521d9248630491cc923f0e548d749199f3246ca055c035015513663d084d8922f00e488e4681806a43fa33fc6810cfd24463b8918c921f1e848bb490d8f3e460220ec04b0839242e02590ba920b1e6c86446758dce19d2481c609216523d63cf88f4920318248ed48ff8d9e47ea47ec21913a523ee3cb91f091f31e6c8dc48f38f324662478c799229523be0a6910091b3023487e435b8f360d6a30ec6070c39040e01781028c7b182431e41bd806206f20dfc031037d06ee01881ba87df00cc1f743ed80660fb21f8c03307e1028e01680a2814b00b405240a7805a029a08dc03f0235041e017810683bb01040ee41df8082077a0edc04103b5078e02081e2821300bc08441c1806207020f0c04103c104160178104880b010c20244078086101a201c0430805102e021840a8813010c204463f8c1218fa46ac92711b11ffe49987fe87a724cc1e941a9926606a2457c933115d003647f800c910b23fc442482f91fe20ba402c8ff1009223e47f88ee909723fc425487d91fe223a3f4c9110fd120e64888838901f2444407485f90fa217a42bc87d10ad22de46a88b6915b2354456489d91aa227246dc90311f5234e481890091a3246448b48539232214a454c9191151225648c88da90f721ec468488990f62222449c87b11e5220e43d88928563234c158422591a6089243fc8d311e121e64698878909b234c426483b91a620ea418c8d310611f9e49087e6909f248444147e5923e1f9241ac91f10691c864878720907f2434390482792161c823ffc9050e411a5647e86948ffb23e434a442f912a10ba1e9c87f07a50ac642782b0844b20fc11241a9904e06a2030c7ff00c11fde3fe80608feb1fdc03047eb8fea0182006c7eb00191fb63f6800c8fd31fa400647e78fce0032909c3eb0d7e1d4c234809f04ca06d4310487790ee21f4908c93d0f85483e2da839902b60d6438f879706b61a4c38c868d0f86231e49a8927118e15621abc79b06ad0d7e3cd835e86b31e6c1ac435d8f360d723d6c7950f591f0e3cb87c28aab1e642aa45598f3215622a8c7990aa1154e3cc85528aaf1e642ab461f8c0e187a310c6070c4148160229204a277011c89d51e38f3e478a8c9c0452325478630891e0a36f089c8db516b8f3e45aa8c4c79d231145ee3cf917aa363173c8d851658df645928aec79f22b944960239124a257012c8955169808e45a2866c79d219944a63d09128a24f1e8c893511b8416446a887c037221d440e0469102a1eb1e7c87a41f3809207ca20dc04b0835107e025841e8833012c20c44178096105a3e5c79f0f951f263cf87c88f9b1e7c3e647c78f3e1f1a3e7c79f0f9d42ae3cf90aa83a300e40e845698f4215a22b3c7a10acd0dc63d183708adb1e842b645658f4215922b5c7a10ad51ede3ce87b6815b00d405641b38c2a06ca1efc61307bd044e01b8112821f00dc087464f8c22193a873c03721cd04960238124824f011c093412b808e04aa094c047025102e602280b8815f00d405740b1806a02c2088c0370221048e0238122822b00dc08a46338c1e18ca326c6110c99192e308864a8c93184432441cf8072073a0ebc03903ad074e01c81d283ab00e40ea43f580760fd21f9c03b07e50fe601d83f887ef00ec1fb43fb80760fea1b4c7a306d10dae3d1836a86db1e8c1b6436f8f460dba31ac60f0c691eee3ce87ba8f731e743dc47b58f3a1ed23d9c79d0f65481e0229206803700e400d51eb8d9e47aa8c8c7a123211f963f2800c812f025c358520d8aba05a21edc41b0c260f6c3a0520b8e8203f490444d389a6135401552098d56482265fc13b006632fa904c6a9013a4532859c6e50c7d22963cb86e9090a1f0c85988a4a40f033c2459205812e02e2901c5bd0b763262900c6c10372091a68ec5a90b6a34728fec04b0a393f7e8fe8aca8037019c00d81d29f33011c02483309e2b3c547cc81811fbd47fe00b801902cd47f65788577161d47ee1518266a25f04e489751f98e9a1af4303879511ae2144491862105b213a43d651f790aa21164818844a3eb112c85b51f38dd6)) (q (ReplayFast.packedGroup 6 0x233c8d18358a81b110438680db0979502e3ac87baa5631d7495847fb8ff614caa04c6970d3e0a0a43ec87d1181501e17c93fd280b1b5431854038292144421a8542a8030f541fb4885910a230228cc5150a321d029ffc20f03e54ff60d581ce89ff132c27f53fb858208d41b453f98c6a085c31853b18e8e4ec29fbc70b0e0e1ac222cc73f08b108de3578235046e13629fac4cb0ab14fce1f593caa7e300940e952b9a36615ec95c49118c1224429f7c14502494fb615587750ffd11662b6845f08b14fae268851aa7d310543be851a8ac7158c8584c718ff231c29f3c38325ed4c063d19300a7cb1d740e6838905e14f8e2df9128a75f4ebc30f53e18b7e46a29efc0c50516028c8e58846a7bb0aec1b4491392261e4a9edc6ed22b94f660dc882723ba187a9ebc78b09d94f562e39272a7a7236c41353d18b9249ca9e7d1dd11954f369e48468a797187423293c9913a237a9e3c5c30f8d4f1610b81d6a07f0aac3ff503da07e139481e53c387161eda9e0c2b30e814efe1108356a77b1b5c96e53bb87c211f29dcc73305e14ede2df851aa76b0ad486b82f1029a043a9d9c1cd0daa097a9d8c65b0c394ebe46a8914a5631b5495851ef81b247ba9bad37507e54eb6012801f023a4cd29d5c0ef27394ea607b80f50e814e9e04580c921f602b49a593a588a61bf49c253a38dee09fa9b3c14926cd4e86160823506dd4e7e081833910d2204a9c1c42307a204149c183eca73b052c087539b8c760772204c63b03ba1024441883ca2270fdc1f986d322254e6641a81daa72f188c23983f4a72b1fd44068104a72705440659184a723110425f938f8e121c14358538d85ce04429c5c88310394dde9bb8828a71306b4358538788ee12fa9c2c6db25ad4e0e44488148a8b054c2a253818ca6342a9bfc4270ff14df63bf86f703e2192a9bdc69d0d5e097a237c6d90eb61eea197c46f08f21ac2193c32f0e660c9a9bcc13b01be13ec08d5377906a07729bac53f0936105a9b9c0f90e814dc606f8104a6df06bc0e9536d8c52074a9b1c05900be10841fb83f30c2e11840de9363014d4dae02e805900be06ec4188813100e4da6081800501454d8602e8059000e00249b053678a2204929b2c0ed021d4d8e4188806a6c3028c9878104a6bf18ac1fb535d88e20fca9adc0e102094d662468517082d4d5e04680aca6ab06fc9a9c1df26a320d4414534f9062204a9a6c3030342077a9a5c08b019202e29a4c73d0e5e0cb29a3c08f268b035405653438426074a9a0c21503a1461601d9184a67f18ac1fd44ff8ece14b42cd84fe92271ffc489533d9d56392431d8eb6a67713940825339863204a2333c7f710fe199a665c4cb0986332a99bc7490e962e8299ac4d30a3d4cce39f851ea66306840dd532f84a60742996cdc505a638e2995c7a30576434a994c14f02294c9e0a9853f00ee0672992c38325fa08ac395836ea64703440585321828a04a298fc231230d4c760498166844b08943f6531b83023c4a1c2c75b070a0ad43da93198d3e0dba98ac38326294afe3a792bea62f0eb4118915b0e660dc298ac2bb073a0daa989c4c3257948c63a79230a6231afc966530f900a2042986c23106e14c2e2248468a51b0eb494653098db20e1c3da433183e20cc2983c0f302494c161558310a6071dec1d587c8a6030aec3a052ff94c60dd453f52fd8db24bee1c687b4a5f30ab411092d4a5ef0aec1ce8368a5eb1cac93852f38fb22cc2978c6f50efa105432452ef87064bb615d839d24854bae0dc87550c3d4ba61558908a5cf1a4c1af52e590de2412961d2c316654ace69d8d5d256634f2947c7190f8549ee1c0927a921b0e841c1928f121a1ed2971ca9925c31dec87a52df8eca242296ec75b07161ed296dc22704c54b661138282a5af089c35852d582b60d72969c1b905a94b462a48592a59f13142a952cd87d61882965c85f0e414b263ae8630a58f1a3c2a852ab8ea21b1495552c5811600aa961cb350fa22cc293bc39f24ed4b0637490f0a57f1b0c3d652bd823214062958500a57714ac27652b98d8644ca95bc1190802141295ac14302454ace3ec8d58a563073431952af8ede23243f8890912761a1c87852ad8efa192a955c37b0f594aa630487731211356e3ea87df1ab54a9e1ca8c4e9a7734ec3ef87d11a7d4a960ad8ab09a77356c3ea8d3aa4ef08c493b52a384420de48cf518f855e463a950c07d00f2151a625cc4b187d4a7e93185008a83130c2a0529da35a15528c1c11923054a6e3578262a53304643ba9182a52f0abc1ac5295829204a2625c7df18954a4e03a807903394a463288632921b1a5c34f890ca51f1c8c39587c90d4e0da2945d28b162d4a3637d823112194a2e59991958fbe2cc21b3c16302c20d9c8ca5289856a0bca943c36102d14a167eb81751e654a0e0a28122a50320343fa527f839a1b5431a527d898613b293dc22b06d149e62fd851aa353115c8d4527786fe449a93ac3d907e549ce3bb86f30f8d49c61cf9242a4df1d5c4845161a2c21402936d1dd0c3949ae1f586bf0ea6130c27688ab114e4774457861d09fe19441fe8648a4d306bc0e7526787aa105a932c3eb09da119444d88aaa4c722dc41f52618e8e132c2959254a457163491551a7842219f2243d1a7090d497e1d391aaa27f44fc479525d87da2224030525b8da2) (ReplayFast.packedGroup 6 0x1f7458b441d95ee14aca88856f083a43d42eac7d116391076257819d028a1b3457b87a10e621cbc2b58565093a2b542ea86ed0f8a1ddc3588b15083a3cc28d8c4eb163615bc8b7950b160a547ca898b1ca2df542c5828b1b08ae54426f1c153033a4c9ca85856f160a2c6ca8f9511163a12bca8a4ddfa4ee2ad2275d51d0afe13ac59d857f0fb22cda275c56f2a3a15fca858b0f0afa2b2c22b951b2a3e4c9c1d391b109d61dec8f1916e8a83032c91444eb8afe2c042d2852909862a743ba81190a8222c445b9521156a4c847a28ddf1bc613ac483927705562a0aa90c79b072a0abc7498f7309d620faa8ed51d15e1547e26885cd0ac954763ef8aeea36b0a748da51238682448aa8dc14b021e4d94078856aa497008c01384d702ca15aa798c099080202e49258f30aa330344a8bc08d21f545be06c916f0979542ea8585710aea2bc2a8ac7d3162d544e3e88b18aa232b9c2c18ac0a2eb45d47ba550f8dd61922a86c4010caa2482a85cb1b0af22b9a9b8c12f26e154268579507918214d25d3c79105a22e9aa82c475015d540e32a833eaa03152c57a4409817211fc20454b3882e52cc20d537381f64dcaa7fc083017a0292a7ec6d30c650cbe19780aca9f70064008814f087e01faa7cc47f269553de2fc819c892f125c9a554f591060182a79c78b0a6951ce06a9472a9e317640cb54ef8bfa0672a76c2d1067d53ae24880b8a9d317ac0cb54e7902621a419f42678bfa054c2a3425d84ba1a7c13354e580b2472c40680a507ce04129c5c11b2716101aa71c77f0cf153862ae8592910b221429954df82aa0d2aa6ec43d07ed50160e7940503a511ee068847b0159536e0aa84430a85536606880aca9af034487d54d587aa10c41f954d3a5c21bec8d593ff04fd534604280a4a99f087403f54cd874e1752a65c821032d532604580c90159531e23a80aca98b03ac09254c3842e4412340c08d0d01526e076949aa6ff010c9bf54c1801e005c03f40ef81de043a16dc2e905b61d029b4d1cb26d152fe03980770a8d52f61eb83f4a977241c4718640a97310fc246850b082d497602183d124b920b602f824126c206f4416882f100620440518005020952de16d81d2a96b087433c42eb82220b741758740a9671bd4325450f87aa0fcc2878417093614f29c8c475267d093e1279390a96304dc9ad54af887e52b60a4850d0a7d52ae01781971042208c40687f900060412a54c62b07e94d7e21e935ea7fb082c9fe539580ea01f405791cd80460fca636c02f272912561e8863b0809122e0a4930684b3032487d424d811602bc25c8259049a122c24a86b098c7108c1e8840307da213c4464c5b8df21f3a2e8c5d1239911be1c7846e98b30f641fc458198b6318c636857f0b02316262dcc5b18c53f7e7ef94a92956160c55f54ab95ca52a62bc857b157509ce13482730d61529e07084e92705529607082d1020531f60fd8c7ca94717cc0ce54a18c520be2a4fc83b03bd5276079913aa937053c087549983ee06840df54978d9a11f2877c0db21dd52560198429215d4d7621c935ca9271d6c3ac81d2a5f71b6439392faa923097c13280d30159523e27d8dea91ab23544715117a22e09ac19581f2a91b024c8a654718d5651c2a45c04700924d22a44ce2b1c4e398c1698db2a8e309949a1826299bf139ca124cd79b5a04ec70e4c838cb2335a63fc2cf0272040a63ec2fd067131863088c7d18c20fac641865318fd31f632d865518fa0fac66f51e5a8e2479471c548785a64cc2a42c13f026e36faa41c8110209520601c803504c94e06355873d0c1e1854393826304be50549c0547fa15e1e44433833ea8fb030ca3dc08501454d0e3078615268551e60a78546a7030bcc0e94d0f8c1e184468793811a0d51de0a180eb021d38ae7158db7059a36ba715c2cf05a238aaa3ac079038e0452a39c477015951c610181fd1c494da64069368996b32d465c546f805e00cc6dd546d802e018c056546b85ce516aa34c041007a364aa19d4331cbe07e47265433840e07f471d4dbd886a50ca6d5cdbd09f636aaa33c0e1197d519637f9250a8c7236c439835ca857183c308942a9b87139c6e154618bfe1eca6dccdb909ce3a42673c14b02293186307861119ce336c3298ce098bf318462f865518b951160768112a85750aca22945f8cb2196c58f545d817a42baa2dc60f0c2a505aa2cd4571a5a196c69a54578caa19646975455a1be2142a29c01f015951462488418a89f186c70c544d808600fc6ee4cb58c1e184465a86551965512e397873b0c22184c290851f091a1062a24d4490f161e3473854499cea1e3c75b5447888619e2a22c60f0c222ca432a8b20a8871a4c2ab54418c1e185410b81d2a43f1afc1f5921ea87f38642738e1ca87b124c9a5543b9b5a17b46df54398b36132c2a954378c1e184c1fb543590fe1fdaa19c6110c26142c20d49439286251c03f5431853e0874387542f86063722a0ac037282950b671c8dc505a239d2a15c60f0c2250a65918b310ca62caaa13c14d02295096307861115da508e575865315d150867578a72a83f10e406a8475097d50764378358a837389c30d8e6aa70f03549c3541981aa12daa0bc21503a53abe7088e0b05a236b26f4ceaf1d6a13ec6f4541581da02348a654138c1e184403d80790ced504639387b2a81f))) (q (q (ReplayFast.packedGroup 6 0x2ba027c09d1f7a10ac7e384731f2a029c7d2821701c2017408182c729620f8c1f384231f7e0164029804f00be108404294d129ca200c42387e92a4a067ca0684bd039e3eb437f8290814f02747de84291f82017405394a502aa3ec2239c09d1f7a10a47e08153014f02747de8429091d0276210809d1f7e10947e080a71f2a09a60a986010a8d029e210809d1f7e109c7e38473014e3e146ec8dd704d2188c0b9816f02e23f147798fbb019e481c24984bd0de209d4358462380ba0164a784269813a3efc2138fc700b2017c2108825109609a43118ec708ea507c1f986ff0e1a008c7d694c7052308e414846238c4609a441091cb014e3e1404e8fbf084e3f1c02c8421010a51f40528461097e4cfc3868fa504823eb2311c0a71f0a033c47e4269814e3e1404e8fbf084a3f042fa824d82e63f12053c09d1f7e10947e080a729363d02053c09d1f7e10947e082690c023e542ec84271f8e017402c8421049a3e949c88ec72996085c31580a704720744014935e814f472c10b862b00ba01642109369014e0b1c23081d3005252a2126c09d1f7e10947e082690c023e542ec805d00b2017c311808d298e08e41268fad032e2094425828a8c871a5c353825e849b02747df862308ea03542128fc10c023e542fa8fc5084e3f1c2108dd91bae1c34126862d82fa3bca311c09d1f7e109c7e384251f8218047ca86230e1a036c2fa85d90076017402c805f0842488c0cb881f104620d4432862d222a493c7d486372a5518b60da80ff00ba017c7d882ef05a22a1453f87d7067d188e76381b5013a3efc2128fc10c023e542ec84271f8e017402c8fad04ba09040cb894110420f3c8e58155043a028c8c28083019e3bca2c2c3d707e509a604e8fbf084e3f1c2128fc100ba0164210847304d24e44315821726be4cfc763801d0052118423881d11f8608e42c28f95014e472c41094e88bbf542c5828ae50afe2c3a2c2c15301b24612239c4730c460fea134c09d1f7e109c7e384251f82108413483fb0c4e16143da85968b0b3f0c2758fdf0b0a01cc2a34585896e431c29e42699f4a02747df84251f8211c47e182691f2a16140aa814f1f620bbc7a082d10bd629e22c2c09d1f7e1094247cfc10842151a134c7b90839027621083d504d20fcca00847108d613ac7e1809d1f0a190c7a084e51f8252e47e2848f0b0a15942a381531f2a177c31645858a0e14f2247c4ad0c024d847ca409d88420f5413483f308e23f0ca0084eb08d6056404e8f4109ca3f04a5c8fc50ad2152c587857f02e62c143008f94813b108402c83d507e611d4763808508c20294a92926722561df431b8803107202747d2805f1bb2375c2478fc1085a54b47e3448f829e03bca00875d265109a61ea805904d23e142478fc7085a3f04a5c8fc52a0a3b1c04294d508c211c47e1854b014a202443d85dd0b09541623a94d4a98f0354a82448f88420f549cb848f1bb2375ca978ec701aa0244a63552f884209a47c2809d1f4a016402f808529aa118405288031072549489586372a5b191c7d4952b83420772a92c48d09223f140c48ef2a1df086c87754ff81b2033c7ca88fd82de3bca134c2691e82190ca6a482d81360264358464388420f546eb8dd9013a190c7e0842d1f8e4e5c24780ed009600ec235952c8c8703b41ea804b0076053c1f994010a1e4dd4088846b08e6141c3ae86330e82123c15b95250d6109a6a958ec704d23f1c2168fc10c8602747d2804b0076017402c805f084254bc7ca81532a6220dca6a846129fe200c4078105021200241688fb111fa44447d68fa9105a195c0ee54ffa9fe0294779808129d554c602e80590842472c40681050212001416880a31f62090447e8facaa5f54ac76382691f8e10b47e0864307aa52e49b1cfc526c305f477984912451190e1ea809d1f4a036c7d6824126c24d8a134c64307aa012c01d84211bb2375c2478269272e54b63588099005608d40b2535b81b212fa321c46b29a909a621083d5091e54ac763809d1f4a00ec6ec8dd7004a5354230826908d611cc358448f8c86123c20c42698096017402c935b10222014a7f80a71de609041348facaa570234a94c0d5298d444e15b802a8c5b542c582409daa520f54025803b084237646eb862d29aa11c47e1846b28024d7c31784eb1f8e10b47e094b90a1e3f1488992672256141c2b28741035e027401593731f0a152c5878ae50afe2c140c484ad01723bca04ecdd91bae027477980952a5502766eb8dd90166027404c952b8dee1ac204ec2330139444e1ea935f1f8e10b47e094b91f8a108428794010c5e012c01d8dd91bae123c24891131de606b4a96802b013254aaa96cdd91bae4dcca95c1891f0918b6239862d07e954a61ea84212a4f11d41f9535ba6b604147c280dd2a4b0264015552387aa4d72a90c493019e12daa8ec6cd0d61471e0b0802aa3871b0c224857b08c922160a291c686270abc18991c306ad0fb644283ecaa2b1de48f155138d261a344518482a4fb160c93e540b888e11928d8c6130c221cec397851b050b10cc20c427d850a1a9c13e516f8c121b7c3f94bd797ae17245fe4f318f6e1d6c54044eb8da2502a20ec41d09d62b9a6f1c3a3065511e63d08479011a4644048441d89d6107458c439d85760e7493d441d89d646c458d916f2a162c146f1841d0f8b) (ReplayFast.packedGroup 6 0x16ac8fa55838c360fba1b1c23106e20db416082c306c61a9422f845d2a62012401544db8af2136aac0c579162155fe394856aaafb0faca054db99b723a52abdc4292a114aa69548b2eaaf316ac8bb5577888e236a79ac1811e69249e3ba8926aaeb0124025864e9f4313147d055738dbe19643b2863eaae348a4141554d82b65532aaac6092aa955be41d87ecaadb116c2e08568a6e74dcc0b2521ba4361882ab5c3eb089215dc35c889b08c955a627688ad107d559e30486e711b555962688740aac71b9c3f9530b8aee4c2aab0c2bf00554aee26192baaaa31d24aa8555f8dfa116c35853b187d64ec2aaec1f10651556e00f810ea37b46f4926555990e2155c3478908aaaf4cec92655558ee22422aa9c8950ff955463048765276954fe41887eca67f1bcc3bb864aa6771e6c46488cf1212468c974c69106bd49362bb953ea037100492689109f43112c2ab4f1da0363c740c78fa0a15700e401a825c875f1bec1d790aaa213056c58750b5898a056c2bb8449267642d2807c023004e05927cac3d91f2914063b385009f37129c1fb4f95887a0fca7a7c6cd22113ce63b492e89e2f1b1c46d4f119f36063c78b4f0f9e223e540c7900e8c5b3c3c3168fc49e1f05e40ba8f289de33bc48068f93031e3c3a778d33f1f7205f47784ee59e723d3c0c78ee4aa9f05349b2554d898a16cc2258558aa9716cc4784eef82fa3bba22cc23708b20dba6accd592a93351c32a8d50aa8f196c6aa55458e6215b2aa1c3ad2619550642c8310aa7f1314a9f5213a3ba226c909553f8892155aa48d491011a0992a9ec5772a790fe63ff88d681a7034c05843d787ae0fe2a9ec7530d6a196c26283eb089218749e78556839f435c0e783f2a29f008c8a7553b829e0442a9cc0d52a2d1c1613f870504f94e8e0f893a286631dfc1984d458cb2351226dc4c50aad0f761ee84daaa6f34ac65785ab1a2954d605c924886c71cfc1b1856aaa67183c358845b08ae117c22e953107e64ff431a553184fe464c143552fa7fa1914319552d858252e41b853f983da09f233dd3f90cf618c20e7d0d700fa10f40e7863290f7009c43d53b58f32131448353ad846e11641b848b78eea182420093ad107e0c2c45b8504a1af18d49fc81ce8c83239c32043858eb64bf41c294b9056a4ed407690d726820bca9dac2b5276a074403c8215021e0bca9dcc723277154ae1189126aa4b171c91254ff8ca206d435e874d0c3d454e39f82b922a615b2a7ec45f005543de26b845d0ac927de30889f7229912b625690f6a9e31b3ca74c22b04bd4e86a5c93a0a8c71e6ca3154e58d961b645af54cb8de2089c14b86cf04fe531617c825ea977089c36786b0a7c313449f054b9804200940b35241889215ec92054b78f721edc34b87230f91243e3dc869d121d52ae36c822b2315475625891d4a77f0ab41ba93bea9531d54439887123ba214c30f878d05a9320e32d8c82a75b1824a5d539f826e52aa1b3c7a306cd0fb621483eca4bb108c92e42eb829a0baa9c0c69927014dd62199374a57b04e49cf524d8b66493285bc767216d4abe3ba92bca3df1e5c95743db80960f6a499c6b912651b4e36991eea4fb1d3c93e456380da4eb22adc55b0ac54c4e3ba9312a47f16d491f511d898a447292ac75324a9245e1058916a6c30abc9b04709826a1c22126c139049922160238884a94b04e4a52447988ee11e224ac42b0929143e21f850ea4971174925548783ee521aa18c6cf28614e4e10e9392a73707f49cd4d5b8fc2356a1e9c60b07a506a630681a8a8e310ec2a1487d829221f2148c21705214e5e2209396a6db085c9b6541f842a52daa06c143298950062fa94aea7cb0874a6f53dd887a52a2998c1f726614ec635a93b0a7231a64a38538d829a4e32488c6e712214d662199358a65f084c9975339828e4ce28f8c5c123e14b062de92c092071dac48149018ed62402477c03711dd09660458258a70f052c9b253638862500293fc75d24fd499e2189266a25710c4895511b8072446a9b0c221072e0d5a99fc17502f23c9a1d5c3ab27b9444e15c9112a67721d43f88556a5b70a5c96d52c9a9aa19228f7c66908e218c28ded1ad06b9445625d87c291eb1dec47a4fc385660d049f24fbf8efe193a7dec4430a8d3eb610c91bc9bb3084c0e748fd843619f243ec513024d21ee1f994fd07ed207e06a80b0901310fc2a1470989f6039c08d47058dfa48a2311c87d0a65142e0e792c903a1123e0fe861b08e706840de4279846609e404b43e7819e124c91443e3887a4cfa148c62b03a5093e070813b267502760699516809f013c04e8fbd08523f0412786011f2a17d47e280cf0c59013e04e8fbd08523f0412786011f2a17d47e2804f1f0a108c9b08fbe849f013c7c2809d1f7a10a47e084231f7e10842a3853d00e6054c28593631f2909361688108833f03640ce40af81aa11dc9ab40a782a60672029c15323dd013e210809d1f7a10a47e0804f1e82053c2a3809d1f7a10a40298fc0809f02747de84291f8253fc02780538c0217d41268f94809f017402c842108e63e540278811101a20144108053096e11840cb94d10bd63b1c23b8fc280a702747de84232a4a3efa027c4731f2a02747de84231f7e10ac7e384211bb2375ca5884e91f86029c7d2804f1d8e4e1c23b87050e1212dc0488489049e)) (q (ReplayFast.packedGroup 6 0x15bc3dc4c5b8e9248da4b4c77d082a4fa4a4e852492cb16d434ac395055e1e6c262815b078a1564347c6930d1e43a4482446f855e14ac26187690e920e549578e9324c50f161ca82af02b64cea054c0a92be24bbc55541c38d821a52054c3a3078a070c2a495ef163a570489195f10386152426283c515ee57bc58e80a914f20ab44b489650e921bfc62d9555162611bcb05838d14b955562a48591098a1e643ac86d3162a55544649579093a2b52891d5f10386152426283c52bde2c740548a790e9215bcae08c5b92d2259437f95fb24b60dcc1c68b13066e29721e2c0a914f20ab44b489650f02070c26295f10e9243d458e83c5162611bc1b9838d14ba1b04b00833688df02a453c82ad038613143a487990ec6181c48488c90a9257c423795bf15aa5704afd84af893a1642237d5f10ade57ecae043c58e9257c40e184c50f0202a453c82ad21ea2c743b1879908de57fc1b9838d14ba08841ae887110ea0f1448487f10d1e155a237c15b03850f162b7925a815302a41d295f10eb60e2c8c48b170fae2c72054d5f107160acc3ad834105e651dc17881c30a920c9c2578617223611bc11382930b2243741e280a90dbb052c0ce44af8dba57c41c5875b23121f5c25795f08dbb57c41c582b30eb60d04179947722461dec58e44afa1e634ba0e1c1c30fae12bc1d28b1c895f56ccabb84af163a2bdc3bd8c5b0f9646ac261852b0f922b542cc8b150dba5432ad9c1c30fae12bc58e8781074a56cab09c08d29b156e61c19270aaef070cadc92e12aed56e60e187d72be21d6425781c30dfe2c743bd8f99242e12d2abbc7d71a6553761c590f2a8ab06e497588dd05b112be0e192e12b71070eabb9613160a070caf88b17095e0e0c55544afa3121cac9388aaa8157492c8ef94dd095e02ac23e48778d9651520e1c87703862c5aa2ac58b0f71070eaf8838d0db2462496e87230e52070a43bcb172be21b2c96e961d2bf61ecc1b9872910ed4b36156822103720d74a2a82d890ef1d8c3cb86070e9225944b48a5d14f2582c11086c103720ab42618af7218e2b543748877088a115c3f98ac111ae4b3243bd0c715aa1ba42b5856502b216641cc887706b95876af8858b0d964b743a48ac114ba29e435f81b9259a585e46b90df2c230e649df5577ac22584cb0b9577162d58663ac9216aaef57c41c18aab2be20e2c1c6838306e658642c587af162657c436587630f2e1e743a48a5d14f20ab4abb8af709860e64b0e93bf0d0e43a2b0ec3990b7656b4b0dc9350f8555de52e822115821b1c53c860f0f2e1e0426892c90e822c5415e86090dca073c807839921864efc56a957710e55866af8925b1625585eaf8961107160e343ce8d1b1a2e1b2cb0ac60f0eb2496c2c893898de211c423686352712435ab09d61325c234fab09d56116394cae268932aac2357fc589482d905a0592b07c8d721d9583636c87b8ac170dd419b56098d82580ab03c90911921542b02c6bf259a43b40da86510c861c3ab01c2ad06ea4efc0dc94a8a7af0fac9eb90ecac031d8c3cb86070cb64f62affd0f32be10cde15682210ec61e5c30386c10372209c39091dd108a215c975920104920b5432f865d018a0cdc91c55fd8eb61edaafdc6cb0f7146e63ff88d7276246e463c55f986ba57de86f88d6abeb0acc1a08328abe71ba43e155f1abe22c6a918c6690e1d43ae74990ea91f30de447c9230abe31f449708b1cabdf1dec3e487cb0df2174a84cc5930bbe4262af6c6a704c557ae3678260a9fb43dca7e85649207195448155e98d9e098aab1c6092ac5579e32a92eaaa3f115ca8f55e58e92130c29587671d06242285bc401216d578e11382932745578635a88daabbf038495e55dda1be4b52aedc0cb01715766393860f22360bc268ccd1b2ae63462ab0c77b074a478aaafc2bd2ac1070e97d86d90f42089caaf86f1052e4b5c8e9825f04c6070c17c95d7a6960a020e1d2fb0db21e843ac81c30e820afcaea438f8eb61b641c787b4abab1abc22e845f290200aaae9c6cb0f6523e68ce88f8aba30abc98984c32b5a22c2ae7d51f0d4a4572ae6c039006e0bda62dc5cf18b5572e0ac90c2a5931bac96452618b5a4982964c669259218c29e6c6bf07d61b2c3ce86f1052e4b5c113844526f6098c0da809f279a4b32ae4c60710e621c48ee89090f0a1872ae3c43907f5571630390e8ab87162c8dc55c18fae2c5aadfc5b122ed56f68aa92c6ab5b1e6c43795acab771dfc8f044bb8976452aadcc7d71a3d45ce3789172a9771bc4a5d55b78876151a0b0c16302c24532adac7792b6717343e54f998b9e3e62ad8c75b242d56be39387b4a2bb17348ae436586ca1ac2ad6d589120d56ae8d692cea0233cb47e68175202156a60ad924ca52306d43ac9290a777027c9dd503f8ed240faacfc5712b3d569e3798648a5af1b6497d92d6ab4b10ec1fd50e5a1ca502aad1c7590da218d2aabc4c52aad568601d80390c6948763a483eb243a4ec2acfc59d22ed49562629254ab3b130c2805151aa6207b48a8559b8b062b32accc6090dce112c46d55978cd24df296fc60925bd43468688632ab2b012c269851901f9564ea6a86309f373e6c23e55918d521d02493c2af0e9e249a8a9c2b722a5563e0f88d26ab1b1d3c3ca958b89865552ac4c6910e3a0d5a493c4c3124d561e0ad8b10ab0b) (q (ReplayFast.packedGroup 6 0x8be11785d5121a2c6c2ea8b65045e148c3e24b658baa08bc11886fb22b61ccc1b887dd162e08c414e83e70505244e10c911e8bab2c7411785d507061f5c58b86cb217d190620883de8a031f4458d44d782a206721a7c441296908beaf8822f15561e6c1a782af09ae1d6436886410a0246ac92d856f12262bdc5b2860916292d9629584c50ed21d243ff88a709da0f8433d84410c61244e280864115561da43a48cf28c832c141a78aab09ae140436892dd0c8246ac15787690f361d24b138af7162a29e4261852b0c12196419a89128c8356d458245018a022c7226bcaab055e1da4280822f0e9219045d1853d09ae34cc6978cfb235614ac3398d2d28ae554484e88e3122a31e4ab944d7974619042628aab055e1da4280822f0f360d3c3a48607276a24243ff88e3122a232446b8b1d235619cc26b86d725ba319c1b9838d162e1ad432d8b6515ee14ac3c9833505fa55cc5d64c67a96e1ed42b787230f9616640ad855289af19cc29e87690e92135c32d93b118ce31cc295957318f24272679c7790f9631d62cc86949747140490a8b1c8c832aac15787690a0208bc3cd874918ea33f429e8ba31a3e345c3208cf32356181c32d89070a5619cc4718915213a346463cc2fd0f252e8e589834f1746162c2b78cfd18ea2aac280865b18f246ac1ca822f0ce614f484e852b15ed31e66818c79098614ac90e4ba396260d3c68d838b071a0dcc67e8c751556140411786b50cb62c748d58673072a2d9629e82af0ed22e8c84e852b2c062d9268dccfd18ea2aac15787690a021e6c1a78749296e34cc6818607098646e267ecb050a0256d458e4c758a0208bc5558d3f1a3646acada86731a6a14f467f94570a560e5484e4c3f87f24ec260fc7290ac9140611795c089af34bc63a8c5b1a6908be0548a93045e02a41a78c3f0d964b743ce961515560abc3b4822f01520d3c61f85010f361d2460f84d72a2a190458a8b1314ba1824651c65519231b049ec44d789ae2c7260fc6cb25ba29e2117c34f09ae307c0548c3f0a0208ba60fd217163a1c8c8f144d78152135c5494be38c1e4e2226bcaab17c602a454980a9069e30fc2808ca3045f307c3ac86cb25ba1e7437891df192219bc26b9533045e073a5d1c53d0f361d245d18b41098614ac11090ea9947328c29e8aab072e0abc3b18501069e1e6c22b858b242e57ec39483730ad615940ac859906b221c48d19237127a33f437287c2994702a41a78c3f0a0213440558c1f19231d6436592dd0f3a0a7437891df2c3a19bc90395212a6615b4117900f039d307e1a78501183d30fe36592dd071a0a8c1e583c702a20d2c61ec2150c8650c260fc6cb053a477c2208679296a4a4c1e640ab8d961e7422b858b242e57ec92d8727071a02aa280d1ab0a022c725f5c2a32c0914060548a930a022fd2326c6d30b21190626284c319e5140628086eb0c220d3c36592dd0f3a2fac22d86b1043e127460f87590cd2190497e952f2b26193260fc53d15560e5c15787630f361d24ae38c1f10e621c48ee923718ce33ec1f590ed0f16423a60fc45b15560e5c157834f227a0d7c1b9815923121ca4b0f856c97d70d3c36592dd183e02a414e8bea98671afcb014c1f8a0214f45558397055e1d8c3758611069e1e6c3ce84570b16485c7a795fb0e52087c1b98565227a166443891a3246e24f4af98c9097d71bac387866b0cda2fac25b4bf9804a05925fbc397055e16c4891450181520d3c2808bf595562f8e3b1874912ca2c12280c6cb25ba0a748ef866d17d61b2c8ef866b0a022f8c25b4beb80e603641a583cc97c71bac14e92310c221b2c3ce84570b16442c0554bd587362f225e7c1491f7925a62dd93128c831b2c3ac92c88a0313442e5896921850d3e0548ca30a02190460f8bf517fa2f54054874922d646aca8a834f17ed174e22590b6869f2f8c2cc8beb0af213142e9815b0aa6232424e958d179e0d3c95c4bf599460e5428049219252248c48488c5258d19060548641183e0e545fe8be3098614ac4908bd58fba2fe2490d16b235616642e78bf717aa1b9c200950d12422fd43288c2b8d92477a45bc6e7116d307e0549625072e2c7260bc6c90cd2477a320c0a90c820e545fe4641ab6a02a41ca95fe8a03328c0548c43179234f43208c33098a30f48b595b32a2a16641838c2b0a0222c48aa958511e2307c24e8c16987b30fc62146418f2a56d46158c3f098602a45e487690e9245ac8d585990b9e30f460f86e7080222dc95783050c8222d269ed5ef188534de268856d2c4244a2651c0a921322aac2ea8a932b6a46ac749879b0e921da415796291a0234dc261890711c655dc69e92230cb2173c4888ca2ac531f74b13d5b5162e45acb0fc5992c3d5896aff8bfcac47532413045d58baa2c6ab10c4570b2d587e29e879b08de2bdab0ec27d04224922918c6c92461582e3ee8d3a9ccb0ef473256018b9e488a91bc749246d57fe3e88bfea1332c6c3e88b1d0fba2c5ca8a853d21322bdaaf8c0a9152557be3e88c44ab67310c8d58c3d2aa222c4ad98c3f8fba30faad9c4c52a2a45ac6158599255d55e634387c2aaef54548b58d010a7a55da749c53d0c123a4c2958cfcaaef166423750998a564262a21d44306bd55563cd82211e2f111c78b5237898614ac7498908a247131437487c3126a4554ad695bf06e6) (ReplayFast.packedGroup 6 0x130438d87d9061e2b9c1c5830f0b1247c492d8a731736295c374830f06e60e5c3b482af26c2132443991a32aaa24f462e899327c232ca19bc7d70fb20c3c59e8cd1167a0dcc1c587d7061e162492d8cd913fa27e45af833717392e4e5d2899317252cf61c587d9061e0dcc1cb8769055e1e6c3658b3d17322d7419a9361099221c4666890925be30cc5d68cce967b0dcc15783970ed256b449a838b061e162492d87b30e5247c459e92c1173530ce1d98e6497370c3c1b982af16a632242649360967b0abc3cd8b3d173657149b04b6f904e1e2c9364b5787d6572256bc4150a4913260dc86c129510c3e18787d9045d0d6636591de861f0c3c1ac87d109910c3e1ac830f0e921f441cb8769055e0dcc58784a1098a2b7cad686e90b62586a1acc30f0e921da41ac87d7158b259458544df8dd216c43e1435989421b2c1c5838d061e1d241b983970ed20abc3cd83590cbe4d84438887510a6216c46887f112d20cd416b82d5062206d40dc811714aa1d6491586350c66535432886690f26149c26f851d25be166456288f11611295656b8bf7160d25a65388bf714ed0d663658749072e1da4157879b06b2130cad689350cbe4d8443889090d0e1f0c2d685b715a5197e52d8bf714a90d6657a8bf715a10c3e3e8830f0e920dcc1cb8769055e1e6c2c4838d0716496c4b484c723e255b4260815906b21f5c43889090c0e2c82263c58924b60e5c26393e10fae2b1c53f8a6318662c82263c5890e920e5c3b482af0f36131c94b9361227a56240ac868d0cbe2d3e2b385690e52489a4b4c34d0b12492c1c683730d961ecc391872923e225a42df93e321fa1a9422f8165004a004400c80f3266a149429c853b08320a9c25249698b121b2c3d9872923e21d241cb8769055e1e6c263929726c244f4ac481590d1a159c32fc5990f8624dc48484c314b1131e8d1893d098e4b0456844c790e222cc4b4430f861e197c26349938dd216dc3e1465f861e1d241b983970ed20abc250865f2b5a130c580465f926a22c43b492030f861ba44b48c98861f197c18784c90b7e0dcc1cb8769055e12845418adf066a16f49609071126e24d41df885b10de404c188816d252d197e18784c927c216fc1b983970ed20abc1da83b109422a0c5658adf066a16f422392c1114a403449a816f28391296387866d23a90c3e264838906e6128456f8a6726c2430496041a38fa202a40d1830f098e0a741cb82fb094a0664673865f07720d2c03e8543094217fc2fc920322ea427a32fc65f094922e61138280881f103c0aa8602861f0c3c14e84c8861f068c45c82fb01520c3c0cc84c913260d2c10e85ff21fa265634e86a50e1d264e264819b03324f843a48e9301620abc5418a67066a0dd46998ed320aa21c412085d4861f02a445c81a3079e0c3c4ca89931d26299a4c9c1471325265617d83cf27c226541a58215041e1f5c5bb822704ba190c4ccd4c90501265e3be86f70c95265617d846f27c216fc268807b00f214ec0a3851d0a3e535489084b90e461df48618491249e4d5c3eb8b77044e0974a038280861f0bec1e7846f066616fc2688397055e1da426486f11a6621c442d8311061e045c0ec8993069608748ef869d0d3e12842b692290501264e2df84d100f614ec28e851f09421df4485900f083111be03a80730695068e0d1846e89931f5c599446f815211bc14e84c78fae131a237c7d7098e1e5c4c984a507722c0426485990bee11ba252c4a51601264e1e7865f8bf20f3c264c2fb26420abc58087970ed21d2426189690b7604644588de7120d131e1cb82af0f2e1da43a48d110b76130c4b488b1116631e2207c8090c05068e45c80a90fae068a125c77d081e146a111c24b04aa1ac20d1c1a3053a2cca0d1cf4f1666088c0cc908f1d2605649c38999132a068c177834723a9068e9f08b4f1326265c4ca8999058e0e5c15787970ed2131c5b781a3258212845ab44c783964752111c3cf06920d1c7498999132a47520d1c6070e9224e449b893523ba242443790ed26221324263835f0cbe068c0dd82232a7d3d3e1cb82af04422ccc7a7908f02b20d7c8d1893d216d3b6676c8241206542de960909989422b7a847c5bf0bfe44a27a7cb33079e0d241a3898113064752749c22721561b3c37891df04be474c69fc21723a922e63e88b0e894b0e5c1578769023225a469e88b90666129269ec29d079d34d630383eb2ad134ce1cb93bf150534b63be851e9a3f050c09340a9815208bc5494d17866a4c1261fcd170b5e48cc4584bf58e92181c61f4ac187161d6c96e90d90f6d129642f8310845f129411783a716391296117839f2b822fd428086cb045e1d248ef80ab0ca2347c36591df0de2110432892dd0f3a1da41c98aab12d6259c53c8ac1055e4b0419a8ad508b6129496b8a5d277e0dd436388712c06214c42d88d116260b5c188879321e619c407f81170a4e0ed41d8815700fd347e280822f07261d2449a886f1272477436592dd155629e456093bf21da29748a28b12983f307c3d94d1b8cd2192268cc74927ad345e3b4852b0b5e460a681c2af0f32056c1e29559288533f62e7845b2a8a3e6267dc0f5025533ce367870e98cf319c1ab4c79926e55e44834c7386f24a8c633d19d0f592eb6375923097470f14aa64b658b5e1a523e2c11100f2074a2eac85305a9))))) (q (q (q (ReplayFast.packedGroup 6 0xe345abc1a317451a563b4874903461a545ab85a115c2126c054499783d2265a318c7011ca102ae05587df0152330405587df01521f7431881a309562f02055c631150618c466180ab14ee2ebcae18d0306e61664732ccb314e902ae661863103460d345e38bab1a06570c2cc837319662ea49f0822f0fc602ac5e04cc38e921da42628cc31a6734cc1174cc38c623994619ccc3186643d2732c1a31509340e22b86d70b16307a619c72324552d4e11093d28c6339946818b53045e1f7c3f187490ed20abc3cd93bd161e2ccc37686cd22ba2c042618c331162241c3038609164a2cb43ae86690c6139965a9822f0e921da469fc4c51a6715c45c64d0396a608bc3ef81a3277a2cea5a9cb531a0633066608c790fba12ac5854d0396a633de0d187dd09562cd2660c7490ed23176262857917192d4e62e8cc1198654945a984c10986322467b4b5398ba330466195250e921da4157879b1a0616642e18cf7072a44245a94d03a4463302668cc79161d330e3a4876919861d243b485d116ae2b7a661cb651601330662e81a316751a4646488cf1212468c348835c99670e543a487692ba13266965831098e71b146394c8b94de15dc53b4c898b8646a25a9d313116221bc5a94b9380f62e4a318c7772b4e18c47cc926698f3170c9114c5d8eb648aa619c5a5255d2fde3ad93c297d71b44ad04baf8b16547a5d2c2a3071249fc0e693b311fe08b4a944ba3964e29a45cec3950ba90cde1c68336973716fc26890c70bf64fa25cbc44721c92e4e03984b8972308848de47ed90fe1fb25c6c3951a052d7e36794bb044e47ac14b91d30e1e34fc9bd4b5b8b8e4f6a5abc4c517452d4e9748906967f2c9c5fa8acc95af1df456b43f587aa0fd2562c86f22aa2b12466c6cf0de2233259ec6e91e2d2b16973855894ab2cb453382a3175927f622d85c10ad917563a382af066a06e49df83750baa21c24b4c79b04421aec46d49658afa2b1a19bd1890e4e570c3ce83372975197e91a87c28977137c2d884ba8aab12a433c43378d9e0a8c357845f268a098a0d1c3370fa2068c58787690aaa2bc2162c7470d7e187a0d1c3370fa21f64162834d0a92068c5784633869247522aac74912c913268aa855486a71b3c5ae4337858a0cdc3ad91890fae2bb419b82c50fb21f5c3ad863323121d243eb876915890cde3ec89fd0fae0d4c57682c50fae0cdc1a992ff0db21ee42c487690e922b121a9c2c5219a0cdc87983970ed21e6cafd856f0b1213245728ae91576181c35f844909422b3c37484df0b6224e449a88db22aa0d4c2aa44c9858a57ec2c4856f23121d0c36590cd21e61da4157879b0992197c4b4860714aa13145fb903f11ae229c68c84a115712956afd85890ade46243a190cd14b64f3455f49698d96128452a465fabf615bc8c48743219a43cc3cd8a7b0c0e197c2628827107e47744568d1914dd197eafd85890ade46243a190cd167e4f345c644c9858a57ec2c491890e861b2c19b876906ea12844b44337858a0cdc264875b25ba4bf48c486d70d660b1487987d714c61f5c57693610fae0abc3cd874916162c8456384c516ad13263ec89fd09920cdc16287d7072e1da415790cd167a0cd43a5865f29ca2d4c94b815b15c92d4e43891a310a624f416a8aed036a2d745ad84df09422d4a5aec2a316be097232fcb3d0e960b1486684c9066e1f5c1cb8769069a2d7494b913d043e197c9528b0a8cbf43cc3ce86cb23121bc414e87270d621284903865f298a0a025aec74b066e0b1487987d710e621c48ee88a917222c2c5908b5d158d2e463b482c521e61b2c4b28b07157e2fac52d4b3d94e60b1486684c9066e43cc3eb874914f629fc53b8a6f149a15dc9e644c9858a43cc3ec82af26c22cf49b08337058a43cc15790cd1722132457482af072e4d842648221158642d45834b9194e64d8443888a910e6477453d8a7714de2d7626285771a310cde3ec833713fb08bc57344c7844e097a19bc2c50fb21f5c319875b066e1ca42c491f12bf61ee436c84c729c918ce3db8589045e2d7219bd361234624f4438885304720b1487987d9072e0abc19b83350e96132416a89fd0b12243cafd85c1098e18ca19bc7d70fb21da45c8822f175e0cdcafd4b918b12243cafd85c10b7e2e4a5afd34704bd2d768c48cd0967b27f4264822f173127f61178ccc921f162448749f98b1257ea3c1d1a3127a21d43f884cb0b5a1f0c34585588cff1f44578430fa502041a162c7d1061e0b14578464d8cb2244231ac1a126ee06fa319c7d703723362162c30f07160b143a58a72866f16245cc42c5861e1f641c6833715ce27f41878a570ed20c3c326867f066a1b2c260838b0f3a0dcc1cb87bd055e0d3417d936110e2468c429885b11a224f416a8311036a045c57284df13f2183c3ac86330c6a48ac32886690cde53543c983f30a4e009c01482c50e821e0c28e85990b8a1f0c3728c8a93f30abc1b9936109920c3c574467f871629ca326c9fd061e1f641c589f917321da41b982af072e19fc3ec830f0f362d749b0960310e2333496f875924b6193466749f993f227f63eb830f15d927e62508373055e0e5c3b495ad126a0e2c18789f913fa137c56749fd866a1da41b982af072e19fc187879b16b64d84b0188711982242496f8c33175a330a4fccb9109be2e5a19bc38d066e) (ReplayFast.packedGroup 6 0xd5a89ec75b166d43a63cb82af21d244f2916c75b166e45d4913c7d3166147b6261852923731e6c15781190eea4a7a80dc771203546ce2d791b2a33b160c5645175a4762ce28b9c583173a47643d650c18eba4304591516b874e478a891c437042e19f2890c4570ad9445639587232ab90cc619894032159442e1d1872303e257d2876c7df015143ae1bf836aa1cb1bb49e350c1a1821d7439190f5164d43662bc8b06a1831f4486050d18b0e433a860c75b0eba2c926a3c7d71a8d23ee2d6911511f542fe32c86531a9508f611e8468a16f23c4465889b08920fac35f84648ccb50d433250b591e24f3c5d1508f886a106a806c2a32bd1049600f81249f6f1104a674f99871a46227a7c2ab0eae241a769c44124a139be26891f09ccb095c04e4d338296443a684c1851f6d340e1618370861f04ec070830e99ef19a491648f38f3223cc265925699a3132c2d5914a99831bc411382971981330e3788227052e26664cc82629983588c1404cb38d922eb433490d098db037c6364c3d8892236a14fc29f187918d60fb863499331b04af34c758e7a5762619c7a322e52fd62159582975308d4a96456380ca158a4c9c76d13252e961d195e297471d4c9884b9d8ea643b252ac6c125d523461c394aa89bb01149c944c78d964b720d7c1af283d10260fe8408866f0a4c26342d78d824bac0dc91ec845f1b3438741cd8caa3522055c0ab039a08bc3ef833681570b5c11781a30156566c3ef80a90e921da4157879b159a1b0c52a8b270d922fd43d6892b1252226c468829d23be2eb42508651165e2b8430492df0dce502caaa84dd14d21e4c5d283351509295611781a301562b3436182d72b361f7c054874918e629a436784a115c20fac8ef865128164f2487642d7845e068c3ee8b34845f0bec05581cd05ae295411786c916cf488c2e18ba8845f0b5c0e68a550dda457411780ab0e921da4157879b15962c945808607072a130c5d187ff0f1a583a52ac2d7039a02ac52a85c316af173c25a4a55a4460b5a19bcc79015108be5ab90f3071a0dcc19b86cb25ba0b5c0e686ed22ba249c117852f0e921da41578c33066a2cfc4388a550442467a5abc1cd05ae249c19b86ed22ba14f436592dd045e14bc0558769055e2d9c5ab8c33066a2e741ca8cc2973b2e7457c4c339cca169453a4b578d964b743cd837306ea57ec53d8a6f14ea15bc5ab4b6785ae073419b86ed22ba249c11780ab0ed20abc3cd8b6706e60e3452aca5514b12d9e36592dd0dda457449395fb231215bc3918f9916ce297c5298a5916af130c34a49658d7e55f2470d23b25f90cde0e682d7124e08bc3f180ab12ca14bc3a48769055e0cdc87986d106e60e341c58a6314fe088419a8c32866f02ac56382d70ed20abc3cd8b210d2a130c90a8afc85af068c16b8b3b039a238419b86cb25ba08bc297874903461da41578a85066a29a4110837516ae30ce8cf8871167f214c46882d525221e4a470c22f0fc6215e0d18b3485af068c16b8b3a8bab066474942d7839a16245fb82d72bf60e340e6858924b6068c5ab8a8485af07342c48bf70baa07342c4925b01561d240d18769055e1e6c5668b35164e2a1459f86b907d64ec419a84c111be23848f8889d10ae2b8416b84e1281517560e6858924b62fdc05581a30ed20abc3cd8373121e1ee42df86d925fe0e542ea84c3167d29562d28cb2924f170c2c489270f66307c39186a5278d249e2e186970d3a4f1c3988564839b29543ef80a918661d2405587dd0f4a3f7c63a8b0b16b61da4157879b157e2bd41ca8c730986249c52d869506e60ddc3678b5d160e073453b4bf586ee0de45428ba514d1295663a8c3301562c3c52a8b0b0d962fd42618af516b654542c883932ba61d6c6688a7697eb1e6c1578769015630cc63a8b0f14aa2c2c5fa83730d961d2496e8a77066a0e54ad68cd110b216441888b5b02322bd25fac6cb157e43cc3dc8b070ade164434a8b5b09862bd252acc75161e02ac55f8c330ed20abc3cd87e30152549457a84c30a562fd458390f324b60dcc1c6838b0ade296c53b8335072a295263acc330e921da463a92229867068c58887490ed213146198577171930ce05581a315992f8e8798b26975f0f3c319c3470c652ea637690f5074e0a748ef87772c3a1104a904ba3855e1e6c261811919312d9e151870f0882506447f826304524db22eac1a31a122d9c2ea8ba88d2b1d2434a4b6f887e12da52ac7492b5a4efc48a88710f2622a432884ed07c248b234ac6071a6a0fac35f8b6e81571a5405587df198202a2055c69501560cd43a48769055e1e6c5d18c330dda2ebc1ca8b0f22ba2c042618119062221644378907277e181c3048a5516492ebe34a8c330dda2e8c3cf80ab072a2f8c5d78d03242e570c2cc875906e60e346598af90baa29625f1c6cd058e334467b8a5b0baa2c1c3ac8be299ef1b341c692fd05461c3c23b88ff21ba06b49b64cd1a4b61ee4583838d0baa296a661c4c306ea08843a4879b277e43ac43889092bca0ec47374c33974630cc11787e3166608bc3f1869516162ebc68195c315fa16641b98cb298672e8c34a8cd10d2a02ac866858d24560e3492d872919120e5452d85d5160d2e8e3b484c50e9234cc61986958d2a1f7c67b80a88d2b068c59d869503462e8c2c58b1097471b5c055925b0f72)) (q (ReplayFast.packedGroup 6 0x3db618181de9bbf03ac95a4d51856a43aa69cc39911b534a62be89649a4f08148eb4d1d828e4c1a689d0831ede139c8434d118b92488a686c38d219933962e387ca99970e548c747838b5a132c3c18ac506be24d465ec68d0f8532ae219841a99530e9c0b54b3d8ee22cf2650c7a12b2215b264dc37306ea3cc2640c76b0f8507be0f78fbe98cb13149374c5b8c0e578261dc6110c1e19e2618c92b23ba2952613c3a5071e1dec0f3838b068257d417890f32235303635f874d17e715ec3d641c38c0e1e6c11081c297d31db42dd87c297b3083c8bf4ad7844e2b5a5e7c21703a12e6e3959188967b1b9c8a14ad78df64682520c08d005528fe3d0956494070e34b06499b87322cf244fc6e70802182444f490183ce00e401b82f48c97446c32791230c951e167b684e921011d6e373950c8c3b30340558c4c87d30fa432e861c8c67195448845d582b64b5438f855285cb132c0ad855883cf48ec2ea8af30baa079c3ad87dd166a18cc3ad858305ca2e6c2ea8ae103ce1d6c3ef84a1015118ce2ea87850c662b323c2c1e70eb61f742ea8b348ebb0de4534464981560de45a3463383ce1d6c3ef84ab0151155635f8b9d0afa1552279c6cf25b511a61c9911485d3131490f42e5979e0ba43ad86510baa079c860875d0e861c8c17284690dd64784aba864912020ff49b184f314061f7c3c2878d0f163354319819906922ebc88d899b197a14ec83a861b2059266e2a48ccb0b5e491c8d94633940607a48ea44f387d613142bd878b09da22ac44d91c288d31af432a8c8119ca15dc26283eb0f1613b445588a923ba226c4948ba324a2266c98542e5a1821d6c0f386550baa0b9462d90c103ce19542ea82e508d2128465444698eb643040f386550baa0ba41728c8119ca160c1f58a41147e349c35e86510eba1d0c223878d0f1613cc31990fd1a1a49f445588a923ba226c4948ba324a211a44cdc7ad048a2dd2319c69d0d4a0f5c387907709620d2415342e595ae319417290c10e4619448f081e70caa17543199277187518ce055958f17e50b96375927705ca170431942e5a4ee1d6c17489010b0643041f5875d0e461bac328864926c655d48f085d503ce1ca43c6878b17b213cc2b2907721421a7435782e5041e055484191d52902266a5ecc4a103ce194493b85d5184e02ac9be8bd88c671d6c17489010b0643041f5875d0e46194432493630baa079c2cc85bf0c6630c464d80ab09e62fa43c6834120ed13ce0f3878b0eb6430432d85fb09e531962ea8af2979f079c2ea86512182196c6758655179e354a174cad709560ba40f390c10cb619442ea8ceb179f4df45e742e9a182079c32a865b0ca217541748d5298b71f7c69c4bfb8156313a5e7cc0f015649dc6274ad78eb617540f390ed0fbe33523adc5d50eb62cea319c52b0ece49aa279d0c103ce1954328856f07d61afc2ea87432afa226444d8895115224ac5d184f324fa1eb40da80ff15ae0dcc177804b166a26143194b9ba1821afc2aa8b9c95af1c8c6508d132a1e3432480d23b0baa31940f39277183602ac8858bd28bab079c3e8875b03ce17542de8d1115ae347422d890095af1f5c65549018baa16643948d1d0aca2f3c0f38bfb0b5202a439192790e5217542cc8d1d1a222e6c2de85bb17f6079c860875b07fa24043eb8ad69203316c46a89009a23079c5fd85d50b5202a42de875b21312f3e5fd85d503ce16a405485bb0eb6480c3eb84a11a212e6e3ad85d50b32347439481e717f616a405491a915952b5e6888cab15ae3542480c65512012b5e97893e917362f3c56b4d1d8baa16d46ef85d503ce1d6c3e887d70f7e49dc68e8d2918720e8c255910902d23f7c2ca8ffc9bbf079c3ad92770fa230e40d18bf0996316d42dd8cb0848f092406282468c7f14bc05445d58baa1d6c31f8ddea15723c492a88cb0f1647745ce4ca18e521c8c9db463f83ce1f441cc81e7034618fa620c38904bd18fe0f3876321821d6c3918a9d0746442cafa8b2d03b21954372863f228e1f0a252c6eb0d9e42ac2524bfb83ce1f443ad8af096ab1f5c67445d58fa2079e89e81e70faa45d22aad3c92af90ba636691de83cf48ec0f38b38847b16cc8fa41e7a45a08f491a81e7093a32820f3c2e9047a48d491686cd0eba1c8c37485bd0baa2fec1d1910b2bea079c2aa91de8bab1dbc3e183970ba92cf62de87c28bab49dc620423d96322bbc860913d0d7a1d0c11e892b16aa2cf4532922d054617548ce523782d24d5c1158262a33b1d7439487270e4a1c8c36782a321560f3c16d83470692190c8ea84b10e1e55d433c4b5586e646743d64b3da27a430435e8743246e2d743d6423da3ba430489e86bd0f2a181c9258ac907d62e8c59e823d15ba12849164b3d8e86430491691dd24a20fac59e84a116a92cf644d90c1227a1af4a05423d9136111c11e8b3ca4a31b3c15183892c09493e349823ca4972d7489e42e9927224d458c87ef218244f435e922d0e860ba43d684ab16bb467457742e9a46a0dcc8ee90c1227a1af4916874324961b3c15190ab16ba06d417481c70c3e0f3c32881990e1e4754353946d04c5492e5329237a27a0de493b8ab2a46b12ac9164baf85460e245d751f5a3ea15e48994b658eea2d92918c4c3246148ce26283eb0aee13c2918c52909d9236e3cb86e9088e236c4398939251e) (ReplayFast.packedGroup 6 0x38546cd8d79028a4c849a5812301e637e48618dcc93470ca473189991bea375c7208e53040a2e2c4d1884922460a3a4d1c3291cc6390472982050542377c6db8139134e268c3078865101e38ac3fc833f1d1e10840558c3b020e01e406e81229c83183c5db829d23524c2c5e04e2b93462edc32b87f89beb26641948e6305421cf430786110c2a1c9c1818e4103e643e410882f1177a3a3a4ccc3290542184430a82c7133239040f9827721f201e46cd94891bea375c0c0910f1bf137d6075812293330ca47318335058e0a8430786150606375c4cc812300f2050c0e98e2a93330b1c1948e630c1e184430a861301d603cc7158df92882074c747807d0c763a0420c841b218634ac0ad8c528193032439e926b24e226645424dcd82b62eaa4cccb3b06ee2ada064c3290e7a1c9c17891590e7a03249388ab68ebb37346f5863b1bb90326064875d0e4e1a643da8b3a81930a84308872706521cf417890f905e61cbc350873b0d561814307869925f6071c149826327020dbc14089990116032405c8ddf1b8e2adc59d8b2715e61d340ad8b11218632848688b030b3247b458e4dc79be2371c1818df4a2b30a8430890f90d421aac307861500ce01140e8829305013a56a178e0c99e3430c0944cd38c222cba5fdce671d3e1e3c63a84431d290ec67318e8f0f1e31d42218e8486530ec48e08cf11d1e0ca41db873d0d560da439386990f6a0a4c95a4329876247046788e8f0e4e1a643da83290d421c3c72f8cd3068e356c5fd86990d56097c0aa872f0e76180421f85fb0bea48d4816840e97f7183c30a81d11c7208fc5fd8b7899a7470467883b11d1e1c9c34c87b50d561cf4307945b1c72097c9388cd299e3470434c8ceba3be07325fdcb7b0fba2df24ccc6a10d561a64149899886530ca41d886498e7a49c2194d1c122b20734150869906523aa4a1b807b00fa0d2c96e925086a3303c5988bfb19d50ca68e09159039a3adc34c832928b651ac96e8dc509ce33c49138cea865347048ac81cd1d6e1aac34c83b11d1e4b6c0a6832904be0edc9b28e9f1c120d4455b432986520ec615092f70d421aac1de83b086531c9c8e09159039a0a8434c87b51d1e0ca43248b7ca2b347048ac530b8ca63a3a6a2d30b1c3507366a2860f0c222cc40e68d52a65b109c2128eb6a62309044e9530b9c1a18ec7115305885610b475152f78c2218549ff52eb95e62cec2bf8b1ca5d313eca844e319d42186c7184daf9c66139c6d752e79afa36042738d66a5b73a3c39e872705ee4cb46e284e717414b5ea1f8dac85c70b8ca1352cb89ce3712525ca4b1c454a463a992909b6336c472c43b1876209fa769c60f0c220a7476952c79c1e17b472c4b639c9217b4706464996f62d343248b62a56b29a4194cab706f22cea150c2a122b2470419451598d421a648ac52af94aa57dc9df52a5888631d610d8c3a96e3183c3088c7516e14a7e30786152405470610e918e9a9f1a8434c91c099a7334c6a78bc699a7334c1bd837917154a4635e9172a51f35b470782411c154a066e38d8d02ea37b293fcdef1be609046b5527d888630ea93cc07700ea30ea194c2a1053a0e8c150872f0e7a0ca4350860f0d3218443878441042219e2937ce4f1c4e09046ba416b874605aa936c389079d48d601c86ab0d32098c0e380d500fd48b630886130a22106a332c63b0cc9479e712861b1c8946fe35086990e1d445e1bd91e698eb2dec32a8b7496871cbc39e832b04d64d22525d44f1c1523ce3b888f285432cd46a28b430e5e1cf4307861505420b1c8d4925125f6075491642a1a3520a84525838b1509292e15092350d421aac3078bc707122df45258e5f074609fc141911b04b238e41208d8694972d0c397873d0e4e0ecc128832b28ee0bd2150cb43291648d439e872724d6292c5e382f305e231d40e391bf222e0a840a1807f281a357c6ad8539289146fe91a86ab25ee31547478b4329164e04704835107463a7a63acb430e7a1cbc63a91bea4d71a64ad74b43a46a2cd430786990c221c9c1a086731a8a49ac5e38bc50f6a4bec5a1945b1c721c9c1de8e5f0fc609045d98d872456207a935cb351a8a18443078673068248d493592fb167549aea2d8e390c1e495e53481b9164d353e6a781b916f949468a18b34a46b48d459a524b8712074291ac7dd167148b6a1690e71bc5489e3ee8cee9b6336c42738e549a8b18446a2865b0ca6355a6a2c60f0c2235146a651178e5e1aac39e86990c22185488b42518c1e185412892038426074288bd117269147861568755044206e490091f705a9475e71a861b1d49470e079948ca37f0e8c19451b381960a0a8d4c60f0c2219ca8d0d4bf233b10fc25e4cd599aa2c628c7c441187545fe8bf8b310fc242fc6aa517f8fbe1f8caa44bbd978a2edc32a8bbca2eb2ce45938655165d451e34f86a70e1d450e59c913d8fba2cea891cbc70fba2f12885c7d1244d2d565aa8cec9ab7442c6ad8b18a22b1f6c598510b99aa582c3f18d5c9ab7356c6af45018fb2140266ac0a919a943b621f91bea1d710cc03f50d381522c62860c59f259d42863ec80a913e54266aaf90d2a10f1c8c394902c8de71bcc3bb9574a10701940348542a103172491050778072530a83ac383121d40b6023804b0a493efe1498260857b1e0415e87409edf02b405886cf0121))) (q (q (ReplayFast.packedGroup 6 0xee470c436986d21a84355839304fd2feea32828e86d30e4c39786a106d21f2406443698726391441b86ab0e7a184430987bf1d4e0ef41b48bd31da64d647548ea10c7607841cb8aae97a707e40fe8e551da63aa25d0c4f50c22184c27c84fd1d46423c7504b718432184430a81f304d60c6c1368e911bb606346cf4861878638620edce45000307ec020860f0c2a2f4c01b8bfb18922dc46698d2f1c32035c0a58ba119e20cec6ed886110ce205c41a81db000206848578e2f04264cbc6be80bd1b3e011467590ed00fe37fc75184330e123a82697cbd31892334c5b88bfb03f601043078615067a2184433883503b600040d090af1c5e030c9978d7c99e32f4c0a180471892334c5b8803703f6035c5d0833b21de2184754883503b607840d0863b1c5e3a8410990ea99a704f40998e191bb63306075939c98932f4c17d83031bbe376a5fdc33303b2183c3088b711892376c9a4830317f63aa46018657180d2fee2108c7497a70ccc5f08bd30606376c5fd8c498842301463a8ea897f70ccc5f08bd305fa3a445fd8e19189236ec71782d1027251bc0fd8041215e219c639cb71067d312605f82711b3d30162109305084e48b47504bfb86662f845e982fd07763a425f0c73d0e4e0944179934297a736ec09c81fb1c5e068416881db106a2ef6430833897430b1c9a18e2f059a0f0473e4b7196e231d4221878f1d452dc63c68ea8948f05e40ba816d1d4e367c4d4c3e71bfd269e0fd830303b5268e3df80c8920302fc0638d948ca7194c59887d91a5d194e3eb87db1a6119268858d471a950ec634c91df065308448c742a18caa194c59841cd9a9205b40b78d8a819303241c982a117f6183c06481cd1202268c324839306520a8435086ab0d3218441ca8b8b155e2e841d8829304c24b64a64934b17a612743298c4e87630a8406483930c9224040e6839517422e2c30789a306520ec45a649a3872a3122480c649039a03241c983290d561cf4307861506d20e040ea89a312022edc4d38bd2934703241c982a117f5240606481cd0d561cf41c9837106d20e04324832905421a84307861116e20bfc523890113522ef44d18deb18ce470c1414a47839a032417e82ff0d561cf41c983710c2a19243078369070207541508335148e29245bd81b91b9638946ef91c318ce334a5b8c6150c92183c0ea83290c22389c73a8bbd03722dc25d0c6a10d56184487c934304fd1926064839306520a8435086ab0e7a18443938ba104fe43e417a82a10d4203241c986ab04fe19240e68329134e39d417f8c7297432e8414e925097431a6496e8ba10c2a4bec30781d5039a03241c983290542269c5fd8bd39cea50b417f90e71bd52e860e68be117a62f140558ba097f71a84355860f0c22192413f829d0ce52f86393869907061ed25e9c7270d321ed497d81cd01920ca4150860f0c2a31245a6838b03aa2e2c1d8c1b9134e0ec25c1c30b1ba5268e73a82fd1c990ec67138e3905fa192471241cd8542183c60281cd25f62d1c3608bd307620a2434c87270f6a4b741b9838313462e0c5e68a55044247a20e6c2a1182a0ec414e81cc97a70a843088c0b0c1e301432a8c1287630ca4064839305420f1c35086ab0d3218444d3827f21f219243878e39039a268c60a40c987620a8430780c9180a0ca435086ab0e7a1a643938bd30f6a30540e6870f231e085c12f82f1168e445c5c14bd3854203246098bd3039a2fec60a4bd386e60a8430780c9180a304c3a38611181619545e949a38542183c4d18c0497a72fec60a86bd0fbe2ffc2558bd322e62f825fdc2a10c1e032460292fb07160e0c5a38b832c122f324d1d2fb07162d1c0dc8b828763032419482a107620ecc5fd8c1287630a8439386990f6a30543088c0b0c1e3014194873d0c2a304c32a83b1039a0a8c1528b4703a20dec1788b82839b0a8460987dd181d03263078611019207341d9829d134e268a5fdce670f1a2fea639cddf1bd5319e3088615041a07ca4d2ce951c21240648089a4839b1aac35081cd05421a6463382810c923732633c2a1198203240e68c671bae0e7c6fa8d4d0d561a848e981cd01920ca4150873d0c1e1c9c1c882f51bbe33ac6788ab7164e29a4ac3874d18e615bc8c84df58192319c6fa4dd79bae37d61c48a849baf1a8430786990c2a2f3c6e6c70f24a135360e68b3a9a9337240c08d8e98cf3524633839f156d35261508cc1934e3302678cceb1bf609dc6e34ceb806e1854309809301da00aa669c32905421a843558611050243e432489a72859319e16386ab0d42474c0e680c906e60a8430786990c2a184c1a68c670722334ca2086491f7e0a0401a94c901164d2c015849d2826045459d875119d64a5c8d1892f25d61eb435b86bd1a9133ae150873b0e7a0564ac38cf101f9334e0e691bf1ab5330635086ab04fe192474f4c6781920d3416381cd05420e4492886a10d321c3c25594410c9233024d3c6990ca233aa4d1c6731d3d2666157822118cd0736064838b039a0ca430792fb0c2a07547139257150907360648383150a0cd497d81cd0ca229a455b860f255e2c9a324c6110c2a08440f941cd8c1e1a648ef8c531a9a2dec0e692ae81931c9c34c8cd3019239e43da864906520a8439e87271bea375c4cc8ddf05e526664cc8df51bae0a845c58e411ca6268c06380c1018a) (ReplayFast.packedGroup 6 0x6740a28de2800718543098035148100060008dff01c2002c735813900060b1c081881310d203fc39e872705ea0bcc0028611257a0bec87c8e4518fa3a4405183b51c31028e0008dff01c2002c7358003058e001495e80ff0e7a1c9c17a861105f643e472283031bb6010409c8103102621a419f880d10422f8472a8811005e031c0cb90af0bb205cc21085311d4e52b47514003800237fc070800b1cd6001409c802f0c26000c08188111096028c70c80e51caa031c95e82fb02e605b40b78ea71bb6367c2499359019e02e4750801f00860a3c091913b215e1bfca09932c81cb002c0008dff01c239ac09c80030206204c434800518e5028e0008dff01c2002c73581390006040c4098869000a31cc0518e2f000237fc070800b1cd604e400181031022201472a80e51afa090400340e59caa028c71780d9000237fc070800b1cd604e40018103102621a4408880b000a00bc350860f0c220424526894514fa29ec40f825921f603940db84771b3e020423c87e51d4a030453b844f14e642bc2a684e507fe0f4c2174109814638bc0008dff01c2002c73581390006040c4098869102220bc0028611047207049988e4514fa03941948ea881cb002c73581392a05028e0008dff01c2002c73581390006040c4098869000a5104754878d067d001e04280c50145000e0008dff001639ac002813901fe00bc397873b0e7a1cd430786110c2a184c39382d1059e38bc73e803917c2074ca20801b03aa0be412d8e5500fa3aa411c8e451afa0314020947b10061fe49bf8c051d4251449054001801639ac07f8001058e0b447178be128820c5a000c00b01fe1cf439380071afa000471782f5000639f49c882451499000e00580ff0e7a1c9c00082f5000e000c70c83c11c5e35f435586991caa09841208a4c8003001c6be8001001639ac0028139005e183c308861501ca51040ea82f91d5208e4722936900821fd453e865714f503960728d9f00161cf407f872705e6000c70c86a9037604246ed41bb81b20514079819d27de0dfc2ff90fd02d104260c683b51d210396005873d01fe1c9c17980391cd604e402283e70126470c8a68ea71bb603745d081031016205c126811a800f000c70c80d9001603fc39e8727000e0bd488182f28003002c73580c5017a39546cf800104da3912003c0031c3203640578ea52a2e29cc97d84e515063a8c2bf860114f1000e00180c3017e35f46cf8035008a0f9c8e18ea702f2376a001c00b1cd60014307861500060b1c16882cf1c5e39f401c801b03aa096c11c8d7d000e028c040914d01e6038e5238dda800f201c42681ba800b183c30881f5041208147548e550e1a110433b4003801639ac09c80e306d23a440cb810910062124001800504d6076a002c00b01fe1cf439382f51c5e39ac09c8e55000a001ca9c8d7c800f00bc12080a326d2262c003936b0fe90016355869925f609840578ea514e615fc5414003801603fc307861517c23954072800b01fe39ac09c802f0e7a183c30a872705e6093419c92bd10ce0374001800501be42bc46c8ddb180a35f475480a304722f3a126c60f0c22185417d90f91c8a0c0c6ed80f3024601e49254109801639ac09c8865101e0ce419f810302120bec29780df1d4652746ed40e3801639ac09c80ff005e358c302860f0c2220844118825101a219442580e31c5e2f8472a820503760b1c081833f00061e343fc8ea9084244620ddc00b1cd603fc5f08e55040a183c30a80e583aa08e414540e390462194410882b101a04e4017820105a20934081833f0672000c00480e501c61da43a487f9037606fc3ff86c111ae0fa2005d1c100160c5a1b4c17f02f63a9c1f38d9e862f3aa435086990e1e50aa046c6bf2795002e40c800b101a183c30a83171afa00d4046932f1cca38bc73e82d30786386409b810301ba037c8a680471bb50c5e00591cb10c20c5c6cf8083014608e494f83691c5d0c5e430884700160c5c71783c31c3204dc9b48369848a0da2430c0c310c1211e163945b1c5e0b4c1b4481996e2386400591cb1bfe211c6be88190786395240cc0c5103251ea5b8cdff108e35f400591cb026e51f4624881917a639f2423cdff16e20f0c72a8bfb108e3126070800b101a040c16382d328b638ba5fdc15101aa00d4005882b027604bc7518ddb087e44444428e45042a38bc1df8e7d047e521a5e9c3bd1ca92dc670c8dff16e205bc6cf4b719c3237fca1e89a982e63a9a423c3bf1cf920663078615047209049a08e2e86d30ef473e4317808a086400591cb0c1e185401c945b03a24cbc16382391afa4da4a3d812f1bfe470c6ed400b8d421aac00592f706360c5c5b88ddb1d220a0c0c8818313523a9a005c369108e376c7228837111a206421f843308823a8c7508ea909f64e6c31d800b080d206672283691bb604bc5e9802f0082206442387f50e5e1cf439a86110e4e3124751944b07b63a845fd9378989339141b48ddb025e2f4c01780411032211c3fa8155189213d45d08ea70bea14fa624c0df025e046c5fdc30b1d220edc5fd8e54908f376c30886130842470475484271d42106424684911d4e063c6cf436986d23a4442383b71ca9211e1b48e91108e2fee0638c48908f39140fc83691d220104423802f17f6334c3fa4bfb8c1e18442108c0517f63aa2669c1371893)) (q (ReplayFast.packedGroup 6 0x76e1f381791b090536061809d120232ac6c380bf1aca09b46b887cf1afe18ec0ed8045238605320edc0010c1e184401c8a290c3635ba0a6c0c3013a240405f8d651ad605c41388d7a813b240405f809d029a09ac6ce8bf503b605c46c64bf59b3a05dc6c5414d817e02740a68da3199a36840008901195636a430a860f265e364430d86111b2618ec6a08cab0f1636a224ac7911a81053605f809d199a36840008901195636a430a860f265e364430d80350176184421f814d1b16334c6c9863b14563eb45a18d97060630020a6c43f029a000405f809d199a36841e88901195636a430a860f265e364430d803500b202ec3978611008e05247d6807f1b2e08346c9863b194a123c4438bf508c212e4a00917b1122369c06485b7080d123e0d0805900ae20ec418887f03be526419a8662829b02fc04e8ccd12021854307932f1b2200d435086a909320534a008035013a1854480860f265e02fc6c88ccd029a076c23f8da1000232ac6d4861b0d561cf43088cd90cae0ef46c98d9b06de125431d888d155e20aca4c8375091d336605f809d1b4600044808cab1b521854307932f1b22186c6cb87911645053623f80bf1b4200044808cab1b52186c397873b0c1e362c0a6843f1b46148427d8af8829b02fc6c5800107a224046558da90c36016405d860f0c2233646d1944b09f6100c6828a07111a18ec4278d9307e2319c10684e7168601fc0a68d8899b302fc6c580010c36240402b80bb0c1e18446698d93092a18ec4488a2b10763eb49a68d9699a701246338fad1685333605f809d1346123466980bf120202740008cab1b521854307932f1b22186c21989a3091a369c9168da30bc6368c6d48001199a139ca3b8d88999b183c3088ccd0942508c66c4cd39b4e05e46c547cf8922268a04ec7cf12020a4c04e4b8380020f84718863b23cd1f3e04589010f9e464a4d1c6110c260a123e7c90119561cbc35084931706334c13887cf13463a7a669c6151202183c997847f092612445c1817304da00046f88def1c0212540d0889110764e6a5c1c90117063812655c44118e92e0e0b882711d3524060638901170632ac0bc934b09263972655cdcf03b650f46f981731cb9327e06194b1261e534263ec60f0c2a50cc99791e498e7291c32b944c98db081c0ff82051c7251ac73a4c49843a4612602cb0d0af22cda5fdcae921b22c925e9cae315d610045674ba18c1e184432d865914552e663aa94549707031c0618d7296e313ec3fd4a47808601047234a418c0a3ab24d4c13d1ce1262e66786551999252e0548b98928b1cbc39e86110c2a07cc13b832a91b33adca478eb090cb38f45c18e6690c32a3c0d18aa69093183c30a929303a5211e580857915e920be10e911e904b124489543ff87fe2c62410c60f0c2219248858c9f1d6a3af43c582a11aa920663ec8af6902f442c56548118e5e1a841dd87c8901f07e412193de889f25fc0d1894a81cb17e4227400181ca0002402c12f18d919de3078611095619ca32bc31b25ed181675984fb1bc9176e1bc87ac8aff1eac70a43d3a8920f4a071c73b0e5e148475680e31d6515366f4854d09ee13e46ee454d9d5613f46f0453f828a4c1a0edc04701e6000a072c439286d038e75d8de50f1613ec687400181c603946ff8001293636ea072c0e301ca18042fa89a91c31038e75180e30e7600046dd94771bb6076c354853f01da15ac6ff8ea501ca1cbc5238e190bf23a9c28f950083b713d427d81da8a7f00046dd94771bb64e745238e1881c700046dd94770a7e37fc07280e31c3217cc75381851bb514fe0718e1900024e1c6dd45358e5e1cec023804b0a4102de05b8282836f01149624109887e14fa072c0011b76038c70c814b01ca06dc29a855d1bfe067406880cb0212367c0c08dda8a6b00046dd80e31c3206dc354951a81c700046dd947701c514c623b8596869f2abc6178401184506de1a780011b761a642278e19036e2c642f68ea325ba4ca2227c14b033d0d3e0008dbb069e3aa43c58ea3085f10fca3c434f8c1e1844217834f1d4510be0008dbb088651e21a7c78f069e39aa1ffc60f0c2251621b4c7d901522b9a0dbc369036e15bc126950a87d3556c87d43d3a22a2c621b4c5931d49070634c872705c61ed20dbc1b71d4a164c34c87270f6a4bec1c581c0862f11dc40f41b7836e177a126c6992821070652d860f160e185453b81d5037238ba0dbc6990ade5042072c6a90e763a9c0728ea50aca06dc6ff854b0bba2c120dbc6a90e7603942b280011b7606dc6be91ff282906de0008dbb0516367c75381b701b207020dbc0011b7606dc21f86a90d32039404f847d0516367c75386a1096e1264916818f1bb506de0728ea51d4e00046dd872f0e763a8c12685db28ee147c57b40e59d4e00046dd80e5036e526c18b41b78e7a1c9c397873b1942039475380011b7606dc2f28e18862f1784751428b808a33aa126c4f509ee076e0dd8ea0838305f470c41bb8c22184c65540e581ca3a9c0008dbb0e5e1ceca3b8ddb0a3e2e8457b40e5800236ec397873b0e7a1c9ca4d8ca101ca38640dbcce70b264ef42c840e5800236eca4d8dff02da0392084c14b006e011c075920901960672072d4771bb5028e299863f0a69002e1c1920c800b4a4c35086ab0c2218540f98005074646ca002c72f0e7a) (q (ReplayFast.packedGroup 6 0x392084d2fb0a62002207ec10900060544004803501761aac34c81db01fa51ac08782e304be006400f8219095a02b207ec72f0006002408481db0bf21cec30084030a9a148401a872f0d4217e43e380c90c024bec0a886ab0d320f0c1df83b904be03f410a89ef1976475488541db8176135a084c009103e11dc1268009103e11dc12c800302120f0c20e81a19cb603046d241098012207c05d90fb0d4211e4001872f0e76100c2fc8601093612ac29087c70cee240207ec72f0d421f1c064800107c236e43df8dc31d69039640e8a29174e2192001c09d0006042400480bb0e761cf40728019003e03f487d849508c61104417809d001204240018ded01ca1cec39e80fd0176007c87d87a503b6383c0608d8f092a382c00c846309fa38340d087cf1c3608e402b8e11134a269c9cc883b1052206c9988709058e4ca470e4463813a00041f08a4b08c513f62208211223e251224ac01f28e6387c12d857e88c70274004873b0d52007ca39856b1c3e1e943078bfa83b71cec354801f28e615ac70f800107c2183c30a932f1956292c5fd40e5813a37b400480e50399000e004809d00020f8430786110c2a076c00180e50092012c6c780c11c1e4cbc6558a4b1a8a28aa0edc09d0012183c30a80ed08c6363c0608e0f265e076a231c001013a00240578e1f01da36b427480dd01764d5c23080550f9e4e0c70d41db800202bc70f8dad09d20f843078cab14962ba2084c00901760424a8b92fb013a00040578e1f03b603b46d684e915e1076e04e8611000603940348049009628f46c78d45018231d470741098012027408480e5039a37b20dbc48d1345042604e8009017600041f0873b0d561cf434c801f01fa43eca3992fb1c3e06dc0ed9329087e04245258c751881076e0008e1d029a138c0dd8cbb09f6386a0dbc09d003e51cc70f80bb21f64bec000947529f638742718af08213183c59240e5806a185430981b680130394062810908c605340dd80091cae373c0628e5909f6027470780bb0dba031400083e11b622b8a004c0e5017a02740ed800905f6319c1e18dc91b1e383418582711c2d00260ed80e5017a0274004826d0786363a004c1db1956118c0a681bb013a015402c8057000212541e18e1d1c1a351470d83d109f6101c9c588910012527a24ac1db013a0f0c6e441db9956118c0a681bb0212027405d8b4318ce12540ed84fd1c21076e5a18c67195605340dd81db2892183c3088c03180e2f945c188d889fb184470e8e231a8a1e4460341db97c22d0c655814d037651245f281db0a9912565a18c67195605340dd89a517b6125494f9449163213f418182ff0776390a27ed2fb0c1e18446f582a322fd1256307861117ba37846f5875d09fa12525eecba714512f6e5a18c67077621925d3c00107c2183c1818e471c9a479c27d87911a0d0536397873b029a14825bfc0010c1e36bc273863f1b8a36ac30d8d06945339c41818e48903b0004307861116fe36bc514933d103a3ada5bfc73d0e4e0bd4307861117b62f745bf8b83285928a600084e70c7e36ac5f2481d8c363002231c1090176029c23144fd80020f8430d91e728360c0c6e54463887e039406280bd013a02ec00083e10c1e18446c78e0f008a1f3c655826d1c1a35142318fad0072292c51444639c4637243088e1116860c0c3c68c068213039406280bd013a00041f086a90d321844084881d0c0206ec2fd85f51b92363c7078e1b1c3e3884655826d09fa118c6a2847d18d12076397873b0c0217d46c787cf0a490426397873b0212148428f85c51345042607280c5017a027400081bb174e2fd440e8dc90bf217fc2a681091bc92fd600086111c3a368c72c85f90bfe32ac136854d1d664cf42318c68974f00041f0872f0d421aa434c847d0956126c2c685ff0be2161c70787c71956240641080c8903b176406280bd013a015402c80010c1e184440e8d8f1c1e386c655826d07a213ec6a2840718d2341444583eb117614ca40ec0010e5e1a84354873b0bf217fc2a687c70aca03240848eb91b4a0004658881d09ce0a2c6e0481d8002061465884e31c05042623184e318ad039604e8d6d01ca35fc08484038c0206ec0a6c433289504260728d7f037603946bf81091b0a36f404e8d6d22e2512a084c0e51afe02746b680bb0e5e1cec2cc8109014e147a084c72f0e7a1cd4308872722e20f6a072cd6901ca359c06f8109029a100c0c78d64880713f400083d1013a35b402a8059017648a423f84030322220c6bd881d04ee046c6b88303077235d20a6c1851ad504266c2809d1ada04246b280e500aa02ec2fc814d08c2029c6b48d6701be00041f092e7270505362fc91712a4104266c280e51ace00041e88d69013a35b402c80c11ae632ac6c38109120205346c18ba70c3635bc1e18be0974f000427483f1111220549b849019956361c6b3873d0e4e01ec0a8815328962f846ba82f51b022e9c6b7414d813a35b405d94a28213361404e8d6d0bf213d427d93271b0103966b4809d1ada052c07284f509fa13ec6c28d810bee0422072c09d1ada05346b280c11ae603946558d871aca0ff439786a10d521cec30786110b32120429284991926325432a8c96829b02746b6814d1ad1076e0a594f6829b0a2c6b5818501cb03946c2409d818602fc04e8d65029a35a40ed816d1ad5) (ReplayFast.packedGroup 6 0x154e30391ce8837132c9319298875b465c34985d4860b1b0c9204035831206047cf40159e36061477640139fba4c6c7cb4011a81e154a007c985075a004c008800f02c9004e1d68013138600544f9806d00e2151c97089b1072a00d490a89ec806b4b840368011024626c44ff852d02320e9c7e54015a5c226c415789ff0ed201b400880712a4a049c2a189ed072a046463c89f10996056c2d78f8b158a1e3caa04013a5c2004c00a89cf137a2c64a928a0f0eea00d4522874f18ba31e450f40358e4a249c5178a1f0ea62d9200ac01325c201b401b803b00e202a4a928543129e02ac4d9852b002a1d744df8927136a056c2d7925520023d2c4d684e90b1a400a00ad2e10df601ac007806f0fba26ec1d38d11053a46aca9a4013a5c201b403885d90a8e00540098035083602ac4d7830524be26e2182c5a3098614bc182441b898614bc97089c10b460e9c8d589cb060b1d6c3ef875c806b00d490a89c4806b4b8405592151365004e00a92e10ba2004c4d980ab1389004e67e80150a5e00d44e3859b25c226ac3b3806d00221744093806b00de01c41d391ab0026272c8c1811911623f2c7d583052aa100d667e852f25c201b40358035007201bc03880ab136a0e9c8d5801315ae056c4c68ecb1fca09043f18fe7053a26ea00ac9cf25c226f4036806b002200540378071074e488c87a91ab0ef2004c51c841b024e283c56b84c30a522644110882513d210048298fd306164252412c59919fa287c2b8891e8f9b100489c475d8eba02ac4e4872513a11d764db8725137d0eb64c29317130a1d741d682310df601b4035806f00e246ac3e68013050e01ac008800f263a173c05c475d8df64c0a34ac753243d114e229807f0d2a1d742de89588f0f1e040f382b3147d1a56229807f0b320ebc3c3869513091e1e229807f0b320ebc3c38984903f160c47c47878b76257a34ac69508a601fc3c384d123e22604229807f103b1f444bd47cf87d642f23c3c75d0b52259a34ac45300fe1a542da875d8b320ebc4c247258eb22faa34ac599075e288c2de85a913ca285c50f87d70942286a33bc38d0ced19ee0f382b32b9919de11386d92901114e2cc83af008e011402590ad0d2a19dc4f590e108b6114c34e8709144a27841d489d50b5e16840ad8a15144e1e042929087094249d433d8a4314922814a9e8a348cef16641d786950ced1c2602480450d5e1a9414346958d2a1c242dd85bd13c51c2602580470b321e0429284d10b6a16f44f34695809601142cc90e108b616d42d48a19094228743eb8a208cef012c02385990b6616e45128a150f0244d21fac43107e91816016803d28b915fe2488825132e499a077d32903ce03ba27ec07900fa045408781e710f51256201850108c71f5459b4403a1a62b9a1ffcb37074b068c54e41098e4604240ed42e98fba2ac2084cab302121f4455a42c9874a3392084cab30e46042455887d703b743d455b410995662a940ed80a905922adc3788759155a04245018a510d82079c53681b90f2e1b2c3038aa50e4e1c9414e870f094212ac2598651278a2a8c55095c71ede2e74374844707d6235c768902504761fca164caa51566076c0548759155a1c8c8bd90e50b322aa485584ab1541076e08486cb0f720dcc55981e714da1d6455687430e461f6455b956123c61bb41d98a03150e1c3c52882ab066a194416b41099566042455587230fb21f8c55b916b156104265598aa50eb22ab42c4858d15522a840848599215504265528759155a163455083eb0b122aa426287990f5e15bc55981e714da1d0c394872303b60ffc20182e90212146c28f936321ce42147bd878705921a52201caa5155a2a8432a865b155e2ac493984a1156e2a8c2d890aa87ff17ec5598aab0a7a0ffc3ec8ab687ff4f6c3f18ab0821315bc08441db8eb2194417481db156e15bc5598aa5155a1d0c3ec80a90b1216345548aa108920cb635f93f285d315bc5598aa50eb22ab43a18723154e130c295921f1542163455587d90fc62adc8bd8ab083b749cc9ed8672821316242c68aa905d22a82004c5972242164a002d17f07fd000e002809d00063724004810908ee4c8c97d85968213000c6f28005013a372402ac6990e4e0152002c09d00063724354873b021200146f584030bf217fc300814d0a9a15946f288471969042634c872728c103f62b28fde800b02740018dc90d521cec2fc85ff0cee15947ef8de480070024354873b0d321c9c00180fd000a100c2fc94610bfe18042b2854d0212110463a867729923f7c0d0410980021cec39785210c1e512465c8d07108e0fac07184ab18d501563d9841c800b0024002881f08ee096402a81a1017643ec350847901cb1a6439387b30bbd01560048005103e11dc23080bb21f6007ca8b80fd00060154000860f0c2a4cbc6558b4318ce029c0a6939d037620745ee8dc71cda39cca538db2800b000c05d80a702124bec07e800300121cf430786150e4e05340dd8005083a3acc756860501ca4cbc65582f11d76339c5bf8cb481cb000c00280fd01761a64355825f0e7a1c9c36e82f3109100160a681bb0212000497d80fd0006002412b825b000a177c72d8eb31d5a03043028da52992118407284e71b82052c1c4811481cb0004a7c8c62800b05340dd872f0d521cf4a8d800522e24a4c1968c3b076a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3449d835f155e1f6446f87db0bb216443d78b3107160e341ac86d317122d2c3288a55188d1a363ec8c5080770d6c3ec868d0faa13142b788df007612ec3b7871925da28f460847198faa31448798a351796311c5d2937d098e2d2c3288a55171100ee49d835b0b3e1f6434687d50ade4b3c46488b30a921c643b787c30d0e00ec62889c38b3e43cc51a8c23188e270c24e8c1880771dbc3ed859f148643cc01d858f24e249dc15489cb147100ee11886d70075290e2ec92d08e33176438c8593147b1f6c979858f8462163a38cc7190eda438c1fe90ad17951c666178c2322da2f2a346c35b1276167c1af8aaf0fb608c43ea8b291aaa163e365803a86bf1b94640435b8b3e15bc262893b10ea17642a4835b06e61c6434686e10dca1ba41af82ad055e1f543ec8a3d1652163c2638bb88b1f163c24e8ca6947b1f642ec8549147a163c598849d195928f63ec8a2f25e528e65da89c3171d28be36587b503ce2e045ca90ad03e20a741d1849104f91c662b784c50b3e24ec43a835b06e617642a487c30e321d843b587630ede1f6c1af821f044228bc2c98a351472122636587b503ce184451486eb21e60a8c9bd870f21ba110423682f9283212243274a39968a0a741d193a2946b1f6c9794a2f9652164c87986cb0f6a301c5b981e70746532a1adc01106b61c6465e43f587ea3164ad2851a94570e0c8664a298f3a1bac36586b083d707ac33695ba944f110425f4a258e8e4ebc3c946458c8a43e2511c7991879288621c84b8943f16ec08c9161143d0c2645984c32b1a0c242824a1f8b7643c250ec5bf0c05286e9e490bc94330b648fb8248801f003c84c4a17801e4eb250ac00f175d11660078458941f003ca7e4a05801e56521b1c00f06c512b600784ac93ff003c8a949f7801e27da4fdc00f23a92216007888493e7003c88949f1801e3eb211bc00f046d27b600790ee8ab7003c2ad49eb801e4cd2269c00f09a50a6e007829a86cf003c1b349e9801e482a4f3c00f239123de00788f6854f003c15349e5801e42c222ac00f08a9136600784d893c7003c88849e1801e4412015c00f005501fe007807e93ab04d45b849d1848608fc760474d8e9a432247dc15b073248fc3d588fa939f524c3da44fd801e10fc8d241c980fa11d49ca81c907f5072e27e807900fa043c08a802703960fda252c2a3094927362d291ec870b53741c249cb8f323192036c6c500d927268858b548f071db43c149c7827a065a11ec74f04792716342924e91f71db447d49c38ae242da4e0c74f23e926feac08b3a937b1b3c66149bb8d822e6211ac09904690b263bc82c893730dd48f045db8d8a176a15ec6150579266e374899a936f1d2495d49b58ea648ca4d9c6e7203526461ba8990820704bc08149b1819e53aa2eac3a90ba926be3bc8ce4935b0acc61349ab874e2b5a4d3c1e725110bc60f382f085ef079c17b42f383ce0bca3afc1e70ebd26960f3936c93430a8c1c094f0933b1d4c69a438587160e12204c427081126669708b66932f0a5c74949218f32248216bc75505ad26463aa92cc931f1a74aea498d8d924b224c4c74b207d26163a58f38930300cc92e497b98c200024bac3d526e9191e007844304364722081c0df02050f6e32383da92db079ca50496786f62a124b1d30126e5257e00781630d4a116c8a84161801e05848c8495b8fae2c624a9c4e901be04bc9c1444f889e254a4acc7d912d525560bd81771df9253e47893cf173908d60078235238d0bd60f382f49293143494a49458cda47ca003c243000d24fe04594d8897b481c05c84bd096e0254378951c8e43003c7db454f898a1dbc3708397276a1c849e9893523461f0c2a7835e924b2cdc48ccac90af62c3219cc13905a20ce2314c3d108460fc20f7c2150e820b6c9b686290cfa52d437581ee9203085417393f1271913fe20084fe8c7b18f4472848291f31d143a8892481df053c077487b85264b6413e91310c85219615583350ced190600787330e7e40b4320802a9093079c15c82f6904b0ea4378823104fd207636c825d04c606b40e94805801e011c8dd47258e9e15e489984da8cf71f848ca46778eaa4b4a229c2ab0aa501ae1f5858300d50b2e26284ba80e34abc3808873108a4802037c23107524e8a036c39706f22662035d2ab23b242f201bc03f1009003e007881d006d00e63b790e8806f00dc01c403b873e462a01cc97b001e25543eb89750956428201bc98108a625ec33b807107d601ac0368037007200ec03782cb131a02ac4c7927707060d2c4c483351ec640ac1699066859701ac4a48071001e02ac1659277098e1f5c4e642cb80e202ac1f5806b001e01b4037834b059626741cf838324861cac8c48848859700e401d83350595114e4c0872512d90b2e0dc902a80e301ac4ff89b1001e068c4e1838324e21f5c395918913f501ae4ad806f00da01ac03884530e4a003c3cb88250cf625ec3b1874900da01ac037807112da258c4a1860707d613144788577216a23244548909059613c2412c06f00da01ac038872510ca25b41f588250cf6250a412c72512da25ec0378071001e1f5c4ba91eb0d960e8c1ac893f0f6619e40dc872b06622092432c58912f64284007467b871619ea424c7d71341209601b8039007640f47aa475d807e48ba2ead31f057645b40f8877f1231) (ReplayFast.packedGroup 6 0x10c403f4c47836243e417b4c118182031475f49d5807e27525fdc17d02ea3f6a5f1c17d02ea3d1a5cdd4c1298d142e30a86990e7a142c17a4b8f81e6049a50fc42d28fd145e28b812a8d672c6433d8c1085bf1bfc6ad82df12b5192e8ef829d2811094e1e182f1265e094c01094d682a71cdc396814502a6147a317c1e705c21d022a7c62f07f51486290854f040e07e4825454f8a42410c0fe90588a4307ec1048205208912fe16782d320510ffe1ff8ab485bf17643ed8d5a85b70804a7642c58fb62c6215bc76d143d0ad63be852085533e1c7ee81751e05076e0ed818702e2060c77641db802605bc0b68ef4806b005401a816d02e63bf200ac1db006a00520edcf011f06063c7f141d18ae22e3a0dac1db05660ad40da81d11532068c59841d1871e06d416f81db0f360acc154872b0fae2a6c3ed87b521e61acc5328b23163208843038be315de2c343a9854e836b0e3c15982b503a22a7c16f81db0f36293c1108a9b1532293c35d81b50e661cac8ed87b521e62a2434b8a950c961f1c303865b152e0b1436f88d70fe6111c2248a8b0b9e2a420e8c2db16720ad416f82b7058e1ccc395838f1e62476c3da90f3179e446c0e88ac90d2e2c8c99f807d00ea1f1c5958599054212fc2c48aef129e2c3216dc2b50e721ccc39e873f05b60b7c0da81db056e1cac0558b9b0d2e1acc36b86d10db2192c0e882130f6e2fec620d293079d2fee3cd858915da2b9455d8ae914ae320c575844904420b148b788d697370b7c39587b4856b0b7c5cd41db856a1ccc0ed82b517f62ad461e84c7156130f63eb8ab297f70ad45fd8ab70fa22aca5fdc3a717f530be3eb8ab6984f1f8c5764c1995fe301e3f18afc98031f8c5864bff8fbe2ce25fdc73317eb1bec3e44beb8996491c6684be58706436a5f1c5892bf92f763ba84cb0af62e32390c15101b21c8236ac2270c1e1b5435840998126026414144b981b61c3422084b888ab06ac1378049087a18ac88d822308aa52f25edd3a927dd00d60b78034979b06e4b0b8ba2969f16245a74bc989861dd495b4bb98ea61d5c53d45298c121dc429484c30802241c4589138976b544c44f4baf8b5a23c20d8c1b103e52e9e0c18f9e973f2aac0ad8b04864f011c02483269733056c8de4a1d8b1228725cac6090ed6272a5c7c5a102b656ac96a4b898092084403f4b8397462bca5c0c2af0a9d2dfe3a990d52499286e69483eb1435128e251849f00fd2dc63a98757176d08b67ba907f207608b45b84b738b6a16f45694905855e0884482461f8ea6187a562cac5156d2b9e1cc8ae6958b0e6c56248dd8cee237485e4b7185a629325b3ca5f06ea29ea5b2c2450c36297a5b0c3992b0d2d560c88f8493a3274479082411d892b9e5738bfe969716a42d285a119f12b9e1ca8c4495af00cc018802d1da12b1654c8bcd0fb62f22524d3fd03ae0a6413f4a4583fe43fa521cf8f02ea3c2a51ed0131f9e05b47ff46678c3610ac333427584ea481c3584a3b872a2a7a51cd03320ca0b447b44a2f856e0742512c9cb1191270e1028c7092670e844d748d18b121eda160c933070643cc16043f59ee20b4481b42c185820e7c46842c18582243458883f5121a2c9a1fac9c30d8206e43038a390f3245f4160890d07ea131451d8cd5147a18fc19a8769130a2894464865b2b3e16445178b34913b22742324a3d921a2ce251dc90d14562ce40dc86071312235c5d18acc947324349778a9e945f127457049c3921a29a2320c7b70f721cac98c42c18706432c16083f5921a2bca160c2c1121a0e0c5f142c187064bd42c5890d159a0fac35f8589163a185c49987570ade0e0c9848a69217a237c44e88ad1a5211949188ae1088a2c0c86185cb02c649c439982c105860fd4320495f8b122fda499c90d24ee2a1241fc3832b850ea637b8231075207c498f85d50f5f54c404982868e33085c10e82f48e131f845e046cdaaea28ea2a9c2ad0aa51a3621e83d907ed1a2e10c821504b90cbe06f8c7e812302441974687805a0314857459f8c12100449944af8d161a1cb03448984624c7c1d4870912bd118e15982f086b700bc09b80c70fd500ee3ec87db16621f6423186cb00761ecc0f387b90fb221d4501838308d908b676e8245207500ee2cf893b0fb21f6c598822d098e0d6c365803b06be237c2ec8cb919c22e7c3be829d23be2eb43288cdb14aa2d841c6822709110d6e49d87d90fb62cc401d89930bb215242578c8c845b1f6401d87d519d900ee2ec85490b260d6c01d81590ade1f6411686cd0d1a056498a8ab28d9b13143ec876f0976455c4e1468d86b61f6451e8bca845b0d6c51a86cb0f6a079c39190f3098a15bc2cf893b0fb20d7c43a85d9069a1a343b7846d15362cac24482a3045a07aca39881c8d1b1b2c3da81e70e8624ec1af879709761f0c343883f055a0abc5178bb886b717642a4835b0d1a164c3ed838315611a361ad87db10ea152434686cd055a1b4e1c58a7e8d9b0dcc1ab8221071a298a346c5d90b250d6e2cf893b0fb20d7c2ec871910ea237c2a4859106b6164a236ca6515024efc559435b8f5e1e741b9838b071a0d64328846d06b62abc53e93bf14c10d6e37886cd0c221b4c358821f06b60d5c1568a8086b7311c5c48a55169500ee2ec85490b2600ec2a4859f06b60e0c34647198bb215248b3468d8faa)) (q (ReplayFast.packedGroup 6 0xe426fdc07f054e251245bc4c305561d5c45b4df589961d9c2d5840122962fac46588e70f1624426f9c5910f7137c649b89352b7a272a6ebc65b14a918f6200863c9b2f1bbc7cc92fb071a37341a98dd71b2d1e0e15687828d231e6c3484def8f161e348374b3d853a2cf448881d90ca209fc8ef4de98012159a4d5c1d913550fd61fa906a9bc704dc1014a3d88ae525a131c263147937865fd8fdd03223e0a407c083101d375e0d689a49b9b0a8c6794d7b9af63cb47e681811ff935ee6bd8f0903063bea403cdd7100e3f2c0c08f2a900f060c0c38ef88dab37346e581831df9090e36a822723a1001e06280070486201c426828c9bbb031410288009bb710e493a4585887216126ebcf071ff606347c54dd3a40e1c2c1394dcfa02e05c484d4dcd830e372a400c2431002001a513c9e32965098e51382629b973cbc7ff81811f9d35168048fd9030635126b9d09b1fae060c8024d13887a2e22622c2b305e52f56799816f2009289e5ea8c8d1f1e05fc7c3470d81b61c345134bfb830a062c7cb4bd582e205b47e74bb197c63ba25b6cf2f1f9e05d480949ff93fe0bca3c2c7851a252d266b98bfb20212b9e5738bd518892c6ea888b1a96832d045b6837b16912d065d88b8506f22d025b6cb6d06ea310a3c2c78509c613947b54ba7826a2e9a6e3cab3156e1f5c558452f8a5e14b45714dc394ca298c3eb8a68974f05047c9468b80d62cea131cba71fc508a615186cf11fe098c345822903a536ee3eb8ac89b732ad4541837514cd36ce5588b3306f2298a23cc47921f536c61cd8399150d36be97f8ab09b4f29a43eb8a649b47368c6d349679676259c5344dab81aa4d5a6d3d2a71531368e1cd8a989b3f079c9e04a1f8282287a16fc2df25653676118839f23690d161a2834300fd366e1bc8d409b2b0de41bd8a6c874b2ad41d28b369b2717b475946678c0e1e6c15683f92179154e3cd85528bbb17746ca85e10bca4052101c2030ccd20b6076882c8bbb17746c94d978f42458a6cad0a90bda4062463c44b118e137a6c9c5e70bd6405a6c8cf7520e20b4481d4d8f96621f6459a4d8d9e3606347cf4d7f9afe2ce26c5cb311562215c54c4d8995de15c458643a5874a2cea6c3d2af156535fe6bf8af29b0b36143ef87d91675361659b87d5167135fe55b80ab153d12f606784bc9afb3f6479a90089af7061c0c68f8c9aeb1bc4b0e870e9ae735cc0bb81751e5935ce7e6817b1df535c60a795b69adf000421584231d61059e00c8017008a011c0b381cc9ad3011c0228017003205940094d658dca1dac32f406b95e629a45428acd00d62c9a5fcc02117f1236e37486c704424efc46d91a30e2e48426b1d20504e5290e5708add1546068c54541db87a2108c20340359116101a00ac035002a290c0bc81da9ab734dc2c9495b92b635563f18d4d8fb62ce263fc49318fd352e26890ce963b352c58e85b51609352e2d085a9162118b63168f0e806b056401a4d498f32566216dc13905b52dfe2bb8b7e920b0e54482433984020ce269dc1f7269932c662c8d3a81a303446584d478872549a514c611145111ce0fb8472967f1b4459f4a05804a2812187c02f061d2d7e3788b5e8c7b1b9c31e43ad8b420eb26a2cfcd1ffa061484f4d4386c20f3262ac7e118a927ce03f89f30e31256e4ad8cd49a83299452881a3149d34d6262869498ff033c8ce45218a4231fa67ad56d240a15a2227c44f130d325ea9b8cf50b6216b464b4cf5993a16dc67a427f8d2e1a7c13f4d31826e04120dac2ef036a0bca67ec21319f934be017912e9a531ad435d8a5e821b04341954cfd945e075a678ccfd19e205cc0bc8f8c99fb3f847ce8185203132c6a29939c994f2b3c56f857915a5318e67e922280ef01dc78e4c61994e112c6924c1198c6318205ecc11017912d62fd84b498c7318c7778fae85c30b8410b936e9907320c6584d1fa5c207ca687c55d250d341e3ee8af09907320c7ad82cd1ea13416393873d0e7627a20e6c1cd250130460638c1097fb1f8c62846b398b22ff437f86b299fb17d429e46b38fc61aca67ccc59166e1f8c58d4c939e2a324c0b7816d1ded034e12b80d299e340240b68fd897f73e740c68f1880ef2fec03b8efe836343e40d882f488fb1a64354847c945f0bcc51782ee99db27cc1794ceb81d6347a641ccb105a60b3c810407782f23cda039c07700e6150a5c7c149171d31fe63f8c832042080c82c4ce5966e2acc1bb8a8099b304f489642658d321aac1324cd38d3a4a6a666c6972bd9330e37f945f285132f61109462996b06b40ea4cb1a04641541688f5c995b3ec4832830b208d329685f95471a85325636890d6990350149b78c8098ff320c63f4c7594964a3c52f42a998ea0804104904080270aa40094c939e0a05d47c441db82fa3baa009c01303b63c040c68f82991b05b40bb81791ffd320e10381ff040a14848184c7f8a4231fa640c6150e8114860fa94070a4131fe1008209204d08fe11f8a5e98eb40bc101907c98d720ac0df4c698092083403f4c6598ca3e8c1698fb098cb0b3c1688fa498bb132c5c64a1f8412287a154c1db055205ec0bb8eea817b317478680bd1d9d318e0ba81791e452e6e21c8b9a98c33c347c8818f2015317606180bf1d8531663ee87e116312e6e06a8b9a812f08cc04b828098af11d49ee44318096) (ReplayFast.packedGroup 6 0x39d499490e7289237ac08682ff1535309e34c86a10e1e50ac72f8c6d085e06dc75b8da11d6204fc2f680431c550a2e1338b43011610bc8c78079033e18443078673231e01e4263910f0c22183c339884b098e439c1454b4384ce2d0c0a5808b033d267e4cf8e3b040a38f2530caaf14c20de45964b439686022c613860f0c2219cc72983ce9687022c1338c71085e212c6878b430746377a5a1c84b051705340e684932999099e1458267168530ee3eb8a8096872d0c34c87270f6a2d0c045828b0d421a6463a843f0e1e4a8461d4c758c1e1844339942b1c460e0c63f920d1b5205bc7044267887e099a638c60f0c2219cc6134b439686319e0458c278d421a6467c870f25152d0e14584431876022c95048218002139c214809d0bda4e7a24cc6ab0e7a1a646fc428b81161a8434c828b0e1e0c3e000840328563adc6e284e7184e2bba145c08b231e01d403c84030a620674308860f0ce606dc8c782171b420ca472986ff19ae36dc6b6828b0bda0f9c700428b9ada1844307867319ae463c10b81f50652394c37f80010066368452387f5061e2034715943b258e43fc937927f0bda5294719408b8bb217fc2fd85f1011632ac06d8499051612c41518913054e4a7c4d4944902862082145c6990e4e2d0c3da828b09312d0e24c808b195617c42fd85ff0bb209441de89a9289251dc410ccab000200cc3088003029a2d0c0dd8c671a0a15348f28d0b2af64cf2290c78b192d1266045829d1bd9022e34c86a11942022c38784b1187601e424c84c702291266650808b0d321a8438784b1187601e42f884ab0d521cec2ca81c1a6ca15b2045c5ff0bf617c40458d6d0c22183c339872f0bb2000401983e10d321854393828b25f6070496e94771352044c0ea8521037631d46d0944d18e10a2e2fd86a10e5e17c43e386110c1e19cc064828b0b0e126c8d88820851717ec2f886a10d521ceca3b8595029a15b40dd828b26ca12645c9408b8d561a6418b808b04be51ac1e7408b862e51cc04580af0712439c00a4ca18be217ec2ff800100661a8434c8cd71bda12c438784ab0942394c2598c3b0652268c0fa82171b42291c6508d6d0ff2208c2fd85ff19ae17647074ca18e5e1cec39e8727194137b62fd86a10e5e17c43e380c90e3a1634308860f0ce60004a158eb71b8a37b427389ef8fae2bba38ed10b0c22183c339800113921c744f74ca1815e328471b80b09cb3442c38e4e55a856393e75e87bf1d3d19261f58648861f1cf417a8eaf061d39363e880c89c570004019809d18e1385688587d7166d0bde39e82f7168652245368a7314d602ac5404e0f832e36da3fdc4e70ff536fe128873d077a0bd46df49d589c62752503ca070001382e705820903fa38f2705ce7503f639326ffd00d253d08fe355869904be00041f0860f1d12396c75d8e3523ae08fa66cc0010066387c66c8e729bc700040198e351b82378c75d4df985ea37fa6f6c0010c1e2bb459083eb158d36fe355873d07220ecc1b84d059a0a09b4523499f83f607e4727430f9c3a36b46f68cbb133e0c3a6dbc73d05ea32eca104d9384ca00043078e0a9ad73aec2f48eb69acf2b8ca1288d88bd717ac70e85e71c3d17ae2f58d9298e717b474249d3813a000401983e118e636843fa89d3101a4b9c6b394b11ad535b604e8e0f018a35b26bcc0011c2a3a146db8df91af2139c64f4a0789c613a46df4581849a16024f7d2cb1d6d275e000860f13ae27bc1f58a069b4338ac00049a99caa26a470e4d05808600f46d046578e5e1cd4024826d0cae341266bd48519ad332667491911fbd32ee00083e125ad323e6648c8f19c626cc65d4e57842e0bc2705ce0b1c2a35b45b28e228a6314c497d83169cab050409f8e109c6f4bec2ca4e2d9c6e1efc716498b963202a44c54d75803235d223bc0d508ee3dba504c033247118ee31d8a0884af095c18b4e538d421a648e0870e9c9301a40338c3a9c0351a400080331cb2380491c4d7580ca043a425c6a10d321c3c8e083cc905b50246ba46ad853a0b7a143c299050d1a9e35386ad0d3e20b2359c6b315310a3e433884b051d391e36490d69c8b0b0c9864e439c821e3c8364e418f1a1e2c8344e3980f601f41a54e31aafe1eca717c78b0f1e41ca715c42308523aaa143cd1f050d388606b86dc9c1b38343c78e209c4f0e545c34e25a1e6207233ec21d0cfa01ec1a54e0d9eca1e2c7b34c0b8ed2302a162c7d7058932b67068cad1f760c0c826435196620d44885861c9c431e347bf4e1ba07241741208eda9c3312ac2ca4e178f222c62706ccad05fe0bf47d4409181aa0242485c4d10a3a147c3be890a9c0b3cfc7ab830b1ec1302e3b28c0a9c0307e4102904886cb1e8c1b249eb8a3a012c4f54d598e461ca428f4ce98002370470194671d65329612081bc974f04fc5d341af835e49ea25fc4bf1ea60b347b0494b8eca28920d7c1af29d1187630e8ce88ac7252c58c4113822a044c994856298a706e436082488f9b1dc43e64bc78fae0b025e2c2210f36558a512ca2522ed2486265859b12412f0e5e287d50fb22f0a5e2cbc70fbe2f12627c5d905be0b0462787e318a51c263848bc6976b1dd4229491988022ed2388c6e112311a46388869092331db42d6865e85670acc17a471d994a356238dc7d112311a4638d87170e3a1a442ab4dff84c2))) (q (q (ReplayFast.packedGroup 6 0x80e308860f0ce6022c255816701fb17d4354873b001203f20b3c6a101161cbc2fa87c70192002400080330d32387c75c8167013a1efc37f84a11d32268c75680430846080c75d870f061e09ac7398e4b1c1604f43c686648407000400489a31d5a108c02186ff1c3e027401992a52382463c72d8e7303ea04f491c41cd8c1e184462f41c18c22183c339800900023acc75d8cdf1b8106de308860f0ce600040b389c909c6396475b41678c22183c33980091cb23aea045c08b02ce1a641d891de82cf002430181b70e5e1a840e085c7278e059ca3b825082cf002430181c10e5e1a843e49199278e171c04581b70d56059c0b483ab22d209420e0c1b701921c74a3b814d038218443078673001251dc0718fdf0406553c8c8408b8012180c39786a10116171c9e391990f924a1c0b39477039a12ac7ef8e1f1c0605b46f241cd8012180c0db825082cf002430181b7000218440e684ab1fbe3ab475981671b81073600485d90d52183c34c86110c2619cc12b8f9b2696073499c944919d2281c6538cc7284a32e44d98ce084af00247ef8cc91d661e2c75d42518012183c30886732856359c07188d9108d059e2738bd28117002430181b71b42183c308808b05c651dc001814d289a070410184a10962175c8c89365288a01e416382ed0cf251240b382a919b1080e004860f0c2219cc071944902cd070600486a90c1e1a643098f9b093650548c885d682cf2d7459b408b8192002430181b70bb21aa438e86ff096612ac250808b19563414128816721fa3f7c70f8eb31d7602743c58de282cf032438e800900020f842eb8161054a0a8c6a7850b0721022e064871d19ae06dc6d08009000200cc35086990e1e394c8c7832903ea085c523808b0bae3f7c27a8e1f1d66370404e87fa811700248c8816126ae1262004c00900c6019404594ef02cd0436023804b1c9214d44eb88d90c1e0434005408b80120194034808b0a8e059e00481138a6a392402580470c1e18444b0897f12de25cc32a88d881170024045858902cd04365d0897b1461022e004804b008e1cbc350873b0be240b42fd854d0f8e28447268a12801714d4724804b008e183c3088a0b145a28dc15088d880130434004808b1c420a2c0e08265021a0024005808b0d561a6439387b50406044ca248b1904ae37fc13341138d321c9c3da80db28d6244c12b843302250a2e18b810c838332ac08641138e5e1cec28d86a10f8e032458c940d0a9a1f44680410d8d321c9c08687b50382044c132800b01161cbc35086990f8e1c3c06483bf07a507060048113011649e436e4113821a09940e080090016022c39786a10d321f1c38780c925ba439c08981bb0a9a28d458c87d719fd0996004800b01161cbc39d853d28f210d40ead4770a49070608686990e4e1ed4086800b0e5e1844307867322f6032432892fb01161a6496e838310960e4c145410d98ce022c2c9918f00f2002c00486a90e760702004c10d0d321c9c3da81d507820022086c00903aa002c045872f0d421cf41e18be105ea1f1c1e09489178604320eac6990e4e07543da826483ab0024005808b00021cbc350860f0d32185413292fb0f8e03241db870f25ba0ed40ea8e2d1c9e186c32942658016022c13283b78012022c1d9d293231d002634c872700121ed4045800b0d421cbc3e38495019100260048317801632ac1d9829d0d421cbc3e38e5501910026005808b0e5e1a8434c87270f8e00243da83170c1e184433983b1a3824712132c6990d421c3c13240098d321a84004870f0116002c39787c701920ec497d92dd070650ac14587bf1d790ec634c86a1062f1c3c16f40098c22183c339884b0726022c005918f0e7a1c6432886a10e5e1f1c064800925f60e0c145c60f05161f645898a5d14f25824555428b8c1e2c8c5328d8715010026308860f0ce6212c045800b231e085c8e0873b040612641b0800884cf1a84132c72f0f8e0b7a12bc0010c1e09946c98c730bda3adc6c08b651c65043639e8be105e652242b1400b8d321c9c00587b5021a099c9a1808b04ae0f0c00588211c425222133c10d04ae022c1e1800b0e7a1a64178929f10220a8c96e82de84af002c34c87270f6a04340db8d050a62022c217800b04ce0a2c12b929f085e06dc68282570c1e18549978cf9289213cc598428b84ce06dc0868531011610bc005872f0d421844a35828b062e364c1db87c901920b7c28083b116322cac2f6933c8a63002c34c87270f6a022c086800b0e7a14c41798be12912208653c865795061f7c5404531821a002c0458203036e099c355873d061e335c201859729c250ec230836f0cae35e45b18531253e08e44108e231c3a32ec4e9c78b15dd20864e981fd0bda3ada298c61104ca364c8f28a6110424cf2187c0db061d080e0458530801704341e0810d04a2022c133800100660f84307861100160ef421781b713523414a248b191646292c04e85ed1d6e38cc661820284af26a4000803307c2183c67c944916322c8c525809d0bda3adc1018e3280172d0c0058256861f10fc4f8425784ce043412b808b053a1cbc39d873d0e6a1c9c1878c7f295e27a25a1c10d01162d0ca708dbe96870434045828b854633e49454267995604365a1826701161a64393828b0f6a1cbc35086990e1e50ac6138e2302960ed474f83bf25ba) (ReplayFast.packedGroup 6 0x12ac0aa4477a00a1e3c7f84001800211da29ac001271d024600080908a630004353436580020d92290c0011ba51466000862e8a1700046cf40978002025a13ac00104e914060008bda88ab000422a42238002088a25ec001097907be00081ee89b300044b144cf80021e1a077c00101dd13360008f6e84e70004139400f8002003a264c001147d12be0008b5e89530004619449b80024caa24cc0011409125600093a488fb0004a5d4279800209e2175c00105d511e600093f688d7000428c446780024ea2217c001274d106e00093aa847700049c2422580021ac20d2c0010e81021e32c86df0c121ae422487991196232444d88e711a6288c48484672ae61c0c043823b034a133c266822483d707ac4fd43ed8a9216521f4c347069227ea1e9c3d325c22a421e9c0ab16190f4658883b78fa22c321d9ca6925562a121d8d2ab14c90eae002914112210cfe09089ea86530f4420343179be243c2184d2e115390bde3ee8afe85eb1f7456e42e39512068c56442a98ec61dbc54d4287850e4522152c88f2a0d0a3e011802908ba1362145c61d166109ae1bf89a6847f08fc58642678d8a1b0c52942659b2a29441bb8a4c84b72a9c1bb8a7484af0a3c19f425391aa3262128ce2f1bde4272126ce411c86422a11fc5ad15fd08be49a84490991080e15592a883ab2a442d68a8e839b2ec477241c183762c0c2d78b10837716d42dd8af4836f00040668d6283432acc1cb8a9a82cf2f7c42b8c2882c30584788817d02f23be20b0d285202d032613180c91bc232347c34155a58638548a1414d8ec61db457f411382fe3782086c3411889042e2de85bb15a103f651d8ab681cb1b843748ada81c7056436a40d38eaa199a064c17317f502a63b18c0a813b11ac2c2408b8eea106a02ac74b167d012e3ba8308806f32d452440198d1212ba005c76d11f500262d58bea800b16e45e44001800201a403280050a8e044c00040058032180400580018012000402580550031000600480371d76000402580190d421a6412680050e1e10fc15289e6800b183c3088004806f012c07e800080070314400400180123acc0258019000200cc1f0873d0c1e00dc23e80d901163aec04e939d19ce042ca3b83e9058e000c6f28389007e287c129823f28d639ca04ec0091d6600046e084e703823aec1f0847d0d42183c30a822f265e1e2c8eb8cda81170ecc00c403780123acc00c8001006600dc75d808b19ce51dc16380031bca00fc0a681bb143e39cc1e18e5301c5022e0048eb30002370427389d31d7500de004804b003249e401b86dd1b8100de00480371b06184430786730dfe00047598429027632ac8c783291cb607d406280a8806f184430780370ce5012e02580190e5e1a8434c87270c0217e4a3084ab0f8e06dc064404b80120934004804b00321aa439d8fdf0bf21592025c00900963aec0458019001202749ce938701d6380c6f285f9030a3ae204ec0091d66006439786a90e7607042fc84a122f6159475c91b10a41012e025808b8c020062025c6110c1e19cc00c80090e5e1aa439d85f909421c848bd85651d7246c40258c96806f00040048eb300321aac39e80d12c2637048c88e0309ce00dc1b9836f15ca056c5524037801253246d2803d1d6600640688dc102760004991823908521bfc0198e8901a6096c72d81a1148a38d201ac0350fd5006601b806500d200642a38112806f022c21f801928f20004072810d1c4610ac045843f013a00646d6854709d205540a48e11000637241048036821b022c00c80fda54249f2072c01902ce0434328800900020f8407e847d01aa022c21f809d00321cbc39d86ab0e7a1cd430786990e4e4a842a38155029203943dd82f30bbe32048c8816105ee1a02072c08b001203f400c809d021a0394004853d00020f84328847d01aa1a84354873b2322159423c85cb1cca33cc8d0410d81fa0064045809d08c210fc086801902cf10bc045410d80024a842a3927d029237146f5817912a63af46de8eb081fb02740458019001214f4a5f8b6f218e1602054c0091c96010472d8a09000102760048e1f013a022c00c853d297e4a8427a80a9087e01fa054c001001249f475d842b0066184430a812d029e05540a48dc11ce6379406f82090eba0bec18181f31c95022e00480190c22183c04585eb1315022e04580090032388c6b584028117002400c80010c1e1844309867301161184254849d1956470419484190bd626a44cf8b190152333c64380fd07a22604200809d07da387207eceab0f1e39b2045c0090032470412685eb16322c6c025c0091d661e3c73940198e5e1cec045800b0bea40b4841400b9c92012c02385d90012000430787270a6a059c00584ab01fa275c46c80190b060facae98a328033006400b860f13ee280432a89f48017059c0048e4900960124023800107c21cbc350810d001611f463e81cd284a2e84271933d0d9907366b78003000200cc75b8deb13aa3ac20b3c5351c92012c02480470012184475d8e4b1d5a290431d40fd8096011c724853513ae2364024861113b627640e6852b2679022e004824d0406022c0b381d5095603f20eac6110c26094424d82850bea1a8439787c70192000439d89c909d2095c0a781d51011095e30786111cb23712128c6a10e5e17d43e380c90002183c4e48649102d)) (q (ReplayFast.packedGroup 6 0x1d5c16b8b0d22ba27340f542d78eae34fa004c79b0bb218242639561121a1d940048a8d14d61d2431f82ad05ae2a442b8858713962a2c46485d103d6056ca1c42d7aac22a3430486ed121a45740f584c30b4a241c45887cd2c022a2a004c765098e1bb4ab0890d055e02ac539874b066a0024572915d0a5e07ac08c83950622216442f886f123a4efc3c98a570ca23732004c4c7015629cc3a586092ac224340048acf0ba214bc0f584cb0b3646e2004c2af098e29cc00483350ade57ec501925b06e6295c574865505ad002623f87650c6e558490a80088b0f16742b880ab14d60ab4512458596562a5c0558aea80130d3429781eb001210045e980ab152d0746156837503a1133615188ff0c8613320a6c14d16061d9c59c426584ca36e22c0c5390a760a9a2b1c5b30b6a32ba2b0d587156d11be2f7800486970d2c237820f0e09098e2fd800482271f4c95a40c984c6044c064455f87d6034a23ec47d240e46da29accc5186a2cc40558bec8a630dd446d44798ed2345a1ffc15b0e9e0ab41bb87ad0e4a248c34995dc87a72acc12bc257155d0e5e0a684c505c607ac52188f1097623240d08397115249846fa89b7152a2a5c1f08cf685c70b8c55043678e221f5c0d0427b954a2a340d18aee80ab2ebc2958055119108d626280190cbd08a635c86c714c5059e4f78aec811b059c5984005800a16241148235010e02345548ae5161a02acab08a90811b08d400282290b1a02340028229046a021c5ad856f04f60f4cad488c9119e468c263956106cd0f4e57184c72ac2132c5398a8d15de1d2c3b48b8c84f72a9455395610b5e2a1c55988f1248a4c4a043c589010e2aa41e98ae4810f1634043808d95422aec56480ab25c22a22043c56f04f6021cad488c9119e468c04692e106cf13143cc83670e9202ac53582ad25be497c54b436791c20d9a046c08d166202ac4d68a98811b4b84ad488cf23460e3c1b380ab011a537454a436794ca241454d4087956225344a88ab30e92023455694dd14da4b8454382ab0ed23444551954b010e0a7e92f8aae811b1d2422483eb0cb6023213dc44915da2a9435c815b04f629cc156923b25fa295c1ba8691197a1b7c3718aeb27a22b3a13dcaef135a53745468ae90ed21d1c5c684cb242a2b8a11ac005121a08a6002858904f60d9c11a8aa9162211e41cc85890b1a2afc263822914ee296c1ba88db09422b4a11ac00504f60d9c2c6856f0452131c11a815b053e16d41cc83ff098a4b3c46791a3241e11b41b987630e9243cc99d8b67055a42ac53743ff8b6a056c55d8a7314ae112494e9610853f2b345798a8514d20ab41ba8b90846b131c55b8aa1154a29b42da84c50eae23c41ff8235150d08a61c786cb25fa0a8c1c68759079e0d4c114829f139e0084a39447989422dca147c759051d0ffe15591ee87e729943e78b2286cf09ec00282e98706163a147c77f13190a061c393a10db208ac9929491139e01d4109923684f700142c6858904f60a041b38281051e16d4174427b8b1a162416091fb06ce0b0417482c104f62cc45768b2107db16d4855427b858216d413d436795920bb63eb8ac6851f0a3c174cb0d0fae2c2a147c28f16622bb4558839902b61d8c3a4955721560ab459086d321e50a3e3eb86e108922acc57783992b52197c46587170ed60aa44b48b2b174a2992140cacd16722c4459a8af3156e056cad4953d119e2c9c8d190f329ba0dcc1c68a8525f229a213dc2c104f623c44f7427b8582232c3eb8aef2ad62c8a13ac7d71531095e6fa8aa2846f0ba455a41eb95fe2a3c57180ab154d00162f89223000a0fb45878587159607ac56f8447046e08d40aa423796762cdc3b185bd07fe2a741cd88a5016636740aa41eb894205520b0c7710c79055e807828e815f0a8c9364005815e1f440578155000a12ac250859509a212c42f8856f15922bbc56e86c30e9e055c147890b0ada01dca3b869d0d5e1a949038a9b258224e449a889b0fde25943d6829d1b3a477c1408b2306e633945d68671188d055e2558ac90f4212842f881590ac215346ce8ab3201e0e6440f807708fa3502057c155000a12ac2ca84d10be202bc147856d00ee481c6ce8d7e815f055400284ab094216542f8854d1b3a35fc807807789a21284258878127d6147c20c811f03d500162f881550942158c3d084ab096212cc2b78077051e0fcc05787d115fe2b245778add000a055c54d4005a58224e449b889b116625940028b23182e2caa057cb0315e62b8459c8acd0a5616e480290172146373c5ea83eb04f609d43648b2680ef17c40aa8563015e15842af84a10a9a12c4259879502c205340858077068a0fa468e88f90fa22bfc5778add15362a0426192c102320aac49b8de7121101de250854d02c21e543e8816b15de2bfc26184a115ba25f42a681610216053454d916900ee4b0408c8a81126a379c7a7416196062bcc59c852b02c245a468e816a846b12c42598157868a05aa05ec237230d01de8b484a10a9a05845d38ef1095612c437f82c706ce403c20b83f31a7a01dc0ab89fb054e07d460880bd04ad01de16391691de205843d093650a620bb411a847915ae01dc05e8a1e86cf151c1bf87070e160d9c1e443df84f609d211ac56d0a6a0f7c8b482350a62055a2b1ce1902a9153606792288a8f350c1e743ed87da) (q (ReplayFast.packedGroup 6 0x18c0248017003a01140338069076a0eec1dc90f3219a25746ba896f07ee02b44ab83eb036a38944a1801b1282320c4e881b91da240d4407901e85af183c4c18009130e25ac3ec897e80270b5c0098d6885af004c30789830012113c1938049008a0f0c13e4013808a011c16b80130c2225dc8ff860f13060b0415b897f0b12256216bc60f13060194031819d17ca01542f985fd05ad1846307898305821f5c4bf460f8c1e261c3e8897e8c1f183c4bb95610dda1bcc0228067053a0e9c924460f8fba25fa2fad2f122be08443be86f52aea14ec25145f1a5e2457c10882d7023e128a2f7c669267d17ae2ba89208baf31345df837516ed17463ab958a8ad3170c2b485670d4a1cc49e345cb92da06921c2c4c508924992008c15b09960abc1ca83850f520042237c5f308dd16ce0c581851f7516b67f581851f6116062c089950bf643f2289c0cb0db900663ab84c50ede0aac00c436786ce144c94a459f81e64a0a28cc62b0d1a1462175c1451bbe048c15c82f2824f03ac093887d05d516765b98b110b662b82197c2cf29ce0cba2cac4930979090e12e8ccd19a6090a175c50905d5161e2208b888b0b11d4b094573891a499a2b8c21d13c1156e83c82cf1ef915660cd819900fd119e2c192be88a723c446488a9216a0b4c4da43f389ca14ca1d6c6fd0dee44aa1cbc11908f10e163ba8c5c86cf119c89d4317800a180a188cc5918950b5e02391fc856f0e0cafd401980320c5a14fd13712c909d63cf83a708f908fe6ce9207095108d62ba83ac83a308840e841f1954a0c4457441eb853a0e8c85693a303e208cc4d8827c80031bac1c690f30001021e1cc85b51ac901569778009029a01541c182c1145647ec3cb81d5010e2a345778ae314e62aec57481eb15ca132c2d687d708a62bb446495fb0ade46ba0f5caef05820e0c2c495fb01171f5c5764087a3f628ac1608383010e2a6c5478a89152a498454885892bf609d2043d1fb17720b043cb8a2b001205340438aff15022b2459184c30556181c5da87ff1192235c5d783f3161a16245014087a3f60b045158383001205340438a75157a2be4155808b0b1257ec3eb8afc81170fac35f86070012053457a84490aee272c44c8464810f021c04541d592be0e12045c52b098647ec51582c1070629ec4a38a6f24c229dc83a855b0b1247c4afd80e5056d021e295874905821e5c8fd8a2b055645f42b78589010e2b0c55f86070b5a022a043c52b09861d243cb899d160e16b48f78bae80ab021c004814d1afe07ac0848ab3150e2a949158aa100aa2ab49308aa90b12574c3eb8d8a80ab04249158aa1156643cca6e925b06e629b42c482ab066a01545544087801205341a68d7f03d609ec0438d8b098e075454d81a115020abc3ab829f16461d6492d922b0ade16241718b0d047e08d214fc4c30f360d340048453126e264c2508a4283ab00241a680871b16131c0f58d7f04f6130c3cd814d034614ac53582ad03aa2a5414f8d41071a280c866856f133a0b8a0eac009069a021c6c58d7f034609ec3ac925b245615bc2c48a9103aa12841cb429f869a034c1f584ab05c5021e1a681eb001235fc13d86e1053e16244af8a03010d0a7e370834d001205343eb8b0d047e06841b387c305c624d49de90cd10de0e342364087869a35041cc8be9126a21bc23693bf034629aa004d25f242a0b5c14f800915b21be447a858480130b5c0048b2918c62cac2b88b0915f61f8c58a8573163e16ac22584cb0ece0a7c486808702b62fdc2ac8a7d0aa623222b9c2d712e60a7c92d80050b0a17cc1d745719652249c3f18b1485af002416b92e3242a161c16b857125c22a2c3f18d11152515c62b886bb0dbe161c14f822105ae18243cd92e1151e193447190b9089615ca2c3c2d725c22a6a2b8c2d711c215c22b9ca91124e0f4a2b8d2e1149d0b5e14f82d721ea1c8c97e8a650156295a16bc29f04420bec48690f52446485439182d70ae215cc0f590f50e4600242c3922b1a222b1c5648ab90b1f19644d9458780122bb41e98aee8ae700245728927242e2d5a2b8d21524460a7c110879b001215c42b985871832002414f82d715da00243cd9223242a15cc2c385990b3e163c2e78c008b1f1f8c56e45878b322c5c57b8b050b3e173c56a4573a446166490a8009124e344457a8b0b0b3e2b4a2b8c6c7074e088430480090ae215cc5118873120915ce37386df15b6420458b457188924854304879b001215c45988aff0dbe44fa2b8d2230b3248540048c070ae6132c48f42d7a446166487a8723242a0e9c3b982fb0f36002448680ab03d62cc42b88ac90b3e2b7484085cf08062b0458682d7150115c60559217277a48ac5868a8105ae100a14fc009121a2acc558829f07a71f8c201429f921a0a7c5528109124e48ac5548aa10aee3444a9283d303d50a7e486810900122ac455988f50d2e1ecc3f18087080500260049561053e497c2c24001898e1b2c3ce838d14060a8c4a28001103914be2978a9501562ba2297c311015629ac9578a4e862329cc9578a56853f0024486829e8013002420190f524461c8c2f895d28013176430484c72ac22434004810915662a1c5368aa52ba61d941558311155216444e588c92b3e12745514311921a002408486cb242e2662004c609098e1bb4ab0890d00122a6c5408aef0ee6) (ReplayFast.packedGroup 6 0x2cf441688e90166121a1e6cc25074e1f8c8d58c4d155e0cc659e88e50ce90b2e68682c50593343466a87e3167109866dd81ec83e355ac45589b483d31d4c90d84ec82d7171428d40a98ab6422204dc4411b9902663c0850a81170d140b54071896218bc03a82d680cf18ec8a34017882a17142fa85f10a39003e0078071002e24cc0aa4017895601c40338b5b1676022c59c87490a4e2b34acd80991622026c00b8c2b164d026e045806716b6026458884c500e22b3459d959b0a76149c328869503e22c9a04cc06716b62b34038853b0a72003c045858104c2526c04c81f10ca22cec5938679296a4a4410b826b1342259a04cc5810a7614e433684b30091019e04c87d1015214ec29c806701321d8c0458749001e149c0f4809b0b0219443c9833304c218042a342618b7e17ec894409b8152022c038800f0a4e2c3c13085b524aa026a0f4c0a900e2022c48a915503d22c3c2da88f104c312ac56541e9923647740548071001e022c2c093e10ca22b2c5ce809b81362c92054c7bd00e2055204cc071013212ac3de8154813301c43de8099015205520d9c5b5161902a6007809b8d9208fa04ccac9011601c459b874f0f7a149c3af8b2307d6055404c8b0d0b6a447204cc00f0116160424d865115362e7446b89312582128456e4071801e022c29382c114560e0c8fd85fb056e19043dc81590d3a43f40388b2315922dfc58640718fae01b65908b0b07da2b1a007c53b0a7201b40078070810f58245904071813201b42fa93d5010e022c6c58d7f14860aa43eb81a10136280c0388d40813715bc2c482cb161901c6559822117ee496c64d8a8108da01c4591409980da4f540438154801f01fc85683a306624e8c28384130e561ce4119800e810f14ec03682d70dd619b40f492ac80db022c29d853901322d6c033806d010e12ac16b81b31afe02a404d82e3098a15dc2508a431b6212ea0d9c3a3068618041e6409b955202ac5484087813214ec2c081f10132021c2c08539288e52d403a82170bf613449f085bf0b0214ec29c8067225243dc2b2949b26ae1a74357809b04c2185430083912389021e26885bf0b0214e425084c70b122d3cae9925b140643dc2b287230e56511c9e284190d5e026c1088525036603cc015406d81322d6c5958ab31672182437284ab1592021c2df806d0942131c2c4890f169e2b74540925b14060dcc0ac8447055a2c8c53286bf197901b62558ac9166e2d7404385810ca22acc045853b00da33949488b2303e319c416b406d81161d3c3d08b5b167214ec2678a9b00da29941c484ae810f2d6c59c84ab15922acc045808716190266045809916622acc0f893e1161a1314164921502a90b263cd8b2b0c1200242c693bd24562ce492d8a0315021d0c3b58b23198629941568c9083e30264559879b16622cac36f860901162b2435c81f1059215bc2bb925b14062c345918cc314ca16fc2688565173a088422295528593022c29382c915021d5c1568b2b00122ce43b586df0c1213645868e6f0b122b7492d84471646330c19644d98f361314224899d104e25a459183f9a28a2992164cbf712be53742b78b0d1646330c69a41f196622cdc3e99215167102660458099156202ac54c82c902aa0264558879b16521d94304808b0e9207c49f0858d277a2c2c92d8a0314fe13145908a63055a328a0f8c09901162ac40558a9916521d9429c8ac703e22fdc92d8a0314fe0fec3398b2114c636bc156865513760fac85384e101a507c61648b35011616240438b0a81331f7404c8b2d00121f5c597409981161f7404c86090eca13649f080ab0f361d243eb81f1001216349de8b1124b6280c54284c5164e29a415683f91bad136636f860901161f7404c80ab0a4e1f5c0f681f10d72002426c8b1112be16fc268858922521594542890f1406056422282ad06e632f453444d980121ae436f87650c121e6c3a484c50aee112490e8b2729ba1d6454292fd055a2d4c53441f1953a0b2459d41ed959606d60048acc81332ad40048c2e81172bbc0458af316b62bb40048d0681172bbc33f808b14ae17ec501408b95de0264045853b04721f5c576835905ae17ec3288671056e07c2045c4c70115026629d8539072627bc1cc839b15da2a945468067047e1bc4412931f0f461e0436586c9013207b43af81b509b111be0a484fc84870e7c93b829310f610bc1214013802611ba2c0c0130b010c5e00983168ab3004c2ac43e980260fa20abc01302ad01de0098076800b004c00240bd802602f2131c01304c518f600989fe861f004c187463b80261c82317c0131bf518760098912868b004c1a24615802627ca309c01319d9128e00984a28c23004c62444fd802613f2307c0130c8d17ce009882e801f004c00744d38026285a252c013094912b60098a1488b3004c22c444f8026263a1c2c013141d0c9e00984ac85af004c4fd42a7802627b214dc013230906d600984d280ff004c14d4069802623da033c013054d019600989e480c7004c88f402b802600aa024c01300fd011e3c79006808b06347c7401d82f23c4a00dd0971f9e13ec84d40178d7e0e12009c0130c1e260c004801707060e8c2274017802e183c4c182d712fe00244c3801d008a011c03490f3219a25744b783f712ae0fac3eb8c9312ee27e48ff40178c1e260c16b801300ca))))) (q (q (q (ReplayFast.packedGroup 6 0xb1416c8d072446171c3ee8b0f160230fc18442d9858a341c1628cf905aa0b143ee85c32b9e2c0493983af165a2a7432c83aa858b002414fc2d905aa0bd459c82c515de0c342758b2316720fac14f8b0d09d62c8c3dc8f31121e1a7436c85bf14ca053457f84c301a60c04559429f8aee0a7cadf430d967215bc2c48b0d15de43ccadf829f16450bd616c82d50fae0bd2180c01921fa015217ac4470dc61ae48798b2715e61d1c32d832d0ade1edcafe8a0305820bd408442f78012355216cc00906021d640f382d5088e1b8c35c82d907060e3417b810885b30c043ac81e705aa111c3718383071a0b62180c4610dfe0c043d8830d0622100c0048d4c86230f4c18087b108c21bfc186c4b528c20012180c2d5088e1b8c0048383071a0e2c92d82d9185e111c37186b905ef1f5c17ac79b14d22a1459382210c0e554c6eb42d9956629945408b3916461e6c1108c5b10e6584216acadd05aa0bd40048ade85ab1f5c57042cd89ca4dc2150cb2702ba2c42032c4590026019213acf3f059a3cea11ec1d304ea08f412dc7df080508f6ab086ed14ca2c6454d82210eea08f412d8b0d0b4a0e548cf811910e621c418988e7116607641508b2b0eee193c2f783fd1646140c2f3874c8543488c1d38b3d0b9e2b7212dd5611536166c2658575123d08f649190df2545074e11e8af703a62bfa11ec2d515fa0a84580823d16062a9c16c823d16060b5457e86ed05422c043cf8aa706e6096c1bc8a590966026c25584ad099a071c2ac42d9aac22a3c1ca879f244634441d384ab0b32170c568847d157a2bd4225826710d90b5615082f716010a8611e8009160508f611e8afd154e0a8458087d115fd0a861508aff0fb2128457b42a1898e29d457f8ad1069a1e74430881909562af41d1847d14b2042c14bc3990a6108f63eb8afe83a71f643ef8b0300122c020d7c5ff000906a614b82272bd505760d781a9156e2a14156815f15e605743038b3903a629a411e8a030ade0a8211ecab7150a08f459d42a180021274597894b15c108f635e81e083a70dd42a4849d15c2112cac38280835f05740af8549093a16720d4c15f02ba12ac0d4854916761af4579815f02ba185c58e849d15c227041b989672742268415181d3282e31020d4c5490031057e2a4815f003206a455b415f83522adc0ae815f0db6185c0d7415f9676057c5428af3047a056416a82a116b10b560ac86bd06f61c942258ae0847b057c5708af316761af490c823c854315e47d087f1125a0eca0afc7a302ba1254542861715e62dc415082d90baa44f45bd8d5f02be0b5216cc4c50c0e1e6416c8b7b1abe304c0dc837b0af20aac8fc833127da19440af92f11a290b6626286070f32196c16c898911ae1f7452a8b7c85b32d1c60a82d58af20cc2150c4c50c0e1e645bc8d5d166215e495583310caa24a46a989850baa303a115c709176506be1cf8381052606bc1e341e18af20ffa0d4c15b03522a145348b35055a0dd4110835d10e647746eb8b3883532bcc0ae8a85166a1ad41658549167626fc1ff415d82ba2bca0afc2a11aad05760af8ab7159a15dc1f58449098a05745428755045606a446588c90fe24774454892d174613c41698c0d03c22cea0d4cacd062206a447841e1870e1b6490941a98ca2185c2a4859d03824bc48ba415f959a057c44b83110352186c30c844915e615dc232400d801a520a0d4c15f11ae2e0c566415f959a2314ad48af282bb0c4454287550c0e1e641f68af3098a104c4ef89dd16a2306c36081b9055a0dd4110841905aa48041238249040e057c20a80a50202200c16c899110722154428815d23ba437c3ff8621277e0f943f481a9061a078216ac375055a06e426287551086214c2a982d50f1232120afc22106ea0ab40dc86c1098a1d543fc880302be114412488431082214c2a990df05aa4efc3c483011a5d078631c81e088a31054052415f84420dd415681b90d821d544c88a1902be029220cc65d190910561ba808508a20a02209caf3150a104c3e788df0d7e11242bb83eb1139104e1f68b4d06222bcc5bd86510caa02ac5ba937d168d0fb630b854900321a2a172c5af05c90f361608ab686230c44579434f85f226f2188c31115990cc661892aa86232a143aa84490aee0cb2140c4c504420ab44c8835d10e621d48ee87f1217a13a42ab4019858201b44f782c107060c4486990cd23f60cc40ea8a810502348463d857700324bb4601428186620e0c18890d3219a0a040368b0d0c0e47ec69482c10dc20d3c2bb83eb0b6a23c485a88cb0fe2226c511893b043e271487893e716890d3e1c190cd05820e7c93b92ed17ca2a045e8856f003109fe1c1839f046249dc976918b078e0f2c5ec827e86632f1c036431185821f6c036c06d1456100c16082e925e501b616091fb05d22cc40368aec803316d400c42578012095c55983110826488c2e185cf07990c461a784130f4a095cb008c23074e488c8d585c3155e2c641988310869f1e943ef825718f22aaa12bc41325c210541a782571872307422385b90fba30d414e83a723560fb455743cd879a310a12bcab508260d3c20a857b21ea1ddc12b434f882a104c27a92e11796314461b8c230eea15ec26585ab19a2232445981190a0a497c1a74415956610546888aaa882b1f7c55a4413a42a2a9a1f6c6e70802) (ReplayFast.packedGroup 6 0x4d5209fc13f28ee36d209fc0511d0610a402d8e3f05f6183430480bf110e20ec0f1413b80b638fc0288e8305f618343048e6103f6077c41b884f28ee36d409d8e7b027b10a405f413b85f6398402d8e3f03f6183430481df106e0144741883d1126048474694771b6a311441581351c5210f4315829100520fda09ac60d0c0e0b440df413184360a6a093c43d08c6146410b862b29c5048630486070f220824216866280b70c6c73080511d060bec02686090c0e016c7468791041210b4331889310d60cf205fc60b0c0e139c1f8405b86363984192832105f63584306860700b604c419283211ac21ca40908135017e394402d8211063639840288e83084a010c0268441110a384c06381271cf63e541ec935f08c211d471493111aed048605f8e5100b6084418d8e6100a23a0c17d804d0c16182427a85151cfe010c21284071122222c434910d058e439c6da835b1c26110444240bf8242016c18d8e61064a0c8417d8d610c1a181c05f8131834a142c4b690e71c5236d416881bf1056218c19c40bf864a0c846b0872901ee02fc09881359cfe10dc1ed40bf842211044428e13017e09b46cc413180a23a0c212804300b60c6c730804d1ac2183430381271cf611542318e2921ce00c46da87f505a231aa093c0511d06109402182fb009a182c30486070066525403088671106222420383f10a56139c19d8db5058e439a02dc31b1cc20c846b081270402081407b8e291ca206ac137812100b6245c0a182a68243047c153405b8446113c1ee40518292014402d81211c7e0c6c7308c45041208041028e8d1c5239442218b89052a4ff2090c05b1ac207ec0fb81fd024239847148e8d0f0214242888315088607ba090c1fb03fa3984a6d8e8c80b701446da802f02920bec026860d0c12016c71f804103be20d40908e13026204d46cc80bf0fd610842a1413782fa3a2a09ac13105f61834304805b1c7e077c41b804100a236d4017860b091637dc07087e7010a35dc6b0842e82630bec306860900b638fc0ef883d1106182c27a850d0a1214447458e7f081611fc2408d99240e15342b683af0b39048617d860d0c12016c71f81df107a220c6b0860b024213d4286851100ba3a2c73f8e8d0816110c23f84810c0212f46cc412185f61834304805b1c7e077c41b804100a236d40178d610c1614fc6fb80e106f5016e0288db502920c940988e1300b651c473d853f1ac204843948500824337dc29e85fd0bee3a1c2b38e8b09d2152c572405b8262384c18d8e61064a0c840288db5005e0bec0268d610c16182427a85090a22069473f8043026a39ec2118407111a222c42787eb00b602ec2748120826b052421d81351d1a189c7de91a70956569209ac02f029201740998891017621a40248339041638a2099c5111cfe010c026805d084e53d2098c149064639dc0988171260e37da098c50d02fe3a2a093cd6103f608241008e3f1d1a38a419083250b95048605385fd1d0d0176305860909ea144473f8427080d016e305860707e218a42108e7f0c0214442a2405180b601447308d6103f6017202dd0e705f63584306860900b620d40ef805d9c7e0c94077405b80a20b1c73082fb009a2ef2028cd61063e03ba026c60d0c12016c0268e13026e04f40988db51cc2375402882fb0636439c71f9353028101460268e130262375409b8db5027a398409f8e83025a3584093404d824201342cf8dd5025e4e1c6da404d824201347308139026636d46ef8dd4809b37dc028804d1ac21834305805d1b6a04ec0708e83026a0c4447581cb865a1f9209ac12f1baa04ec74181211ac2079c1b3405d824201746b0860b0c12077444681351baa33ac87384f503ce0b74203846b1cfd04d6028804d00ba016c096860d0c16181c09a80e71d060c740a0882910661f944448089010a36646bb80cb299211841f78e7b087613740e58048863b077447683118242017402d86090c0e4f9474694df0cc2086431841dd80b620aca1381418c1a181c0ee412180b61834304860705f60484741813b026a05046da8dd51cc20c6c71f81df106e20ac87381dd858e0b9c0ee412185f60144026805b1ac2183430586090242375409781331b6a398418e8e3f03be20dc41583111bee039c1bdc7e7065b02240428d99085e35da188c60d0c0e34cc4778310863b04846ea81331cc204bc6da8d61063a03ba188c2c703bb06fc714412185f60144026805b0c1a182c30481211b32077406e80f301d637dc6da808902721f9c73088370636077c71f41dd85f6017402d812d1ac21834305860927de4d9c89284f50a1239fc2858407112220ec0ef81dc8243017402d812d1ac2182c30480cb02424fbc9b3912509ea142473f850b080e224441d831103bb38fc18d8e6121ce04e46da412180ba016c096860d0c161824013801f024203ac05c8db508fe04e4730831b063e38fc0ee883d1106101473f84350ae2289a188c60d0c120772186cf751e9a060c7a34309825e00bc01f842525d10bd66e582d585aa06240c28ef485ab3c0c0c78f86858b1bfc16282d502a90b662de85b916050b5616282d508c2165c009922285ab0b6457782f50fc20b6458c921505aa17e491142d585aa2bfc2dc8c630b061b8c23086ff0c062e4c2e18b0d231a02cc97083a702522d2217ac2d9058a2cda16cc2c519f2)) (q (ReplayFast.packedGroup 6 0x1872031c0bb0bd2384c9c380631bed02ee017804d018e3a3421681331cc202ec46094f2817700b40198e7b087200d46ea803f009a42bc34380bb0c3a3942063c02d006639ec01a8dd5007e18343058609018e398401e8e1301b2052c9c38d131bee38fc07380852ade34ea063c63b00c1018e0198e7b087200d46ea8d6102da384c0c281811d1636642fc8594805f13d40174031884a188c02f402f806639ec01a8dd509f213ec74585731cfd00b60198e7b005e36d40188e29005a35dc0608e8301aa11d43048971087200d46ea95050392376c1f18e7f00c60ad474684fb1cc21e4450640c181aa10e40a781c90091022601a8dd5007e013430680e7005e182c00680891b320414405888b010218240c28e8b2bb6125c05fc47f081639fa04ec0331cf60204041847b1aed017e305860909f6101a019c03300ba3a0c09e8db500be052c03040798bc63a2a02fc05d1d06181c305803308520fc42718e8700be018601e8e1280bf17fc0cf405d887e00f41348e1280a31c0433040419c2605b46fb403d806a37540b6817502f237dc6cc83e71d1500ce01980351baa221c440883b007a384c028842100be10a421584231d063a3473f805d1b6a016c067804080bb00d46ea803f0c1a182c06f87e502ea02044d88d9880b700d46ea860d0c12053c2f98b891cc23db471f4051807a384c4448033006a375401f804d02ea05dc6cc8e7704e23944063806103f209dc71f404182ea366201ec0330082014c74184e71b6a052c9b2803d1bed010e71f8e611a7638a2020c889102a00d46ea804126e236d2020c881006600d46ea803f1ac21834305939d01ba03b43f2832d1bed00f644080351baa00fc6b0860d0c16039c0e54035807a00d46608db4806b014401e8145006a39ec0268609264213d4020888d117a076c73f85111d0610a427385330bb2067a020c051007a167c6fb80e1006a39ec019860d0c16181c427813d1d06144473f804308461f9c1f78089010a11846cc893f1aed00f67098051007a0104741403d807a01446ef8db5006a39ec026842909ce02fc4278889117a205429994b109ea047201ec0511bbe36d401a8e7b0c1200f474184290bc6139c05f8e8b110222244458815296234c46fb80dd22d2145c27a83291cfd00f602889490079015e0028402806b00d474180571c26180421c8059a526221202bc0351d060144020d49d129237dc0b98e8a807b1794745403580ae394421c805d0082016402d81471cc2081470980c7009a358401e8d9900f239fc0218425006a270c27b85d90b2a3a2a03cc03d1b32017470983d526b226c4745809302e637da01ec0571ca210e402e804100b2016c0a38e61040a384c02880c7009a00f4066812b09ea00d473f83d526b204da01ac60b0c12109401a405b9c2601440249101019e37dc0b78d9880b300bc0168db51aee050c06a8048808307d403c807500ba384c21c80571ca20144306860b2202048c0948ddf1bee007c06e80f509ea36d402c802f1cc218444f18e8d1c7e10b4020805b06b6366404487e480bb10e402b8e5100a20134306860b028a22142cf80d903ea37dc99092831bbe13d400f80dd01ea36d401780591cc218444f18e8d1c7e10b4020805b1b3203040448c7680b718344d884091cfd01666da81f50c12181c02c8e8d042e161c7148e3f05a218d202ccdb5003e13d46fb84391ac2182c304842d024223ac476888b101a20ac203824f026a39fc7438e29093211c42a7405780a210e402c8e6100ae384c0a28885054e07d41098e8d1c52016c741812111da20ac09a8ddf1b69016e02d86010a89015e02c8e6100a2015c6758db5013a3a0c2378b8f03ea084c6fb805d1c510276028805719d636d40ca80590bda027474384e501d6118423a8d77193e04768b48df681d70164730805100ae33ac6da81950bda027474384e50806149c026860b0c12180c3c785731cfe109429b88c3117621fc4458121080a3a3423f84b8813b149c7308471000a1c3470b8e8c80af0164730843900b63a0c2f6805680b7036c0a4846f054e31a40fa82131d1a38fc02d8e2880b308640a04057887204ec6da84f5032a015c04e842d1d1a0a9c08e8058813b149c02680a307e60014743405980a235842128e7f0a2e0f54745939702fa02741398d9880af149c21c813b09ea013446188bb117e20c443f888b10460484746805700b2065a02bcdb5032a182c30480eb080e015c0618e7f026a35dc1ea8c571c5104ee27a80db009a050c30e82a7009231a47308e8d03ea084c71f8e2900b63a0c099c791085a0a9409040eb9d06384c0268db501d63a1c00280a3117e208c4e340eba20e0fca066ce1301e605bc6fb405d826a4d3ca52405b80621824303805d0266123c448405180b638fc09d8147063239dc09f8e7b00a207d40fe81f91d1a394414d80d7019a03ac70941418872036c40240518276014410a813f1cf60c6473b8439110a201470980cf01d705ec6cc405185f61834304805b1c7e077c41b882b027e39ec09d814700a23a0c3038e2908e608e4075842d1d1a0a9c10e8e51173609046bb40eb85f61834304805b1c7e077c303813b01d620f4449883b1b6a00bc09f8e7b028e01040288e83009a1fdc05d86111d1a1e2c33140eb8276016c71f82fb0c1a182430380eb21ce4e341638e2903ee) (q (ReplayFast.packedGroup 6 0x9b478f408385260a7401383c105be4a345a0867b17fa175a03dc39b07820a74013808300f62ecc1ca928d1709020e5e0928d1c4d01ee3f18a80809f017401383c107860a7402782cf00f609ac946839b058208aa03dc3c30782017402782cf053a009c03d90f50e660bcc5408395170a1f8c5c3407b87860f0402e804f059e0a4c14e829905f6009c5738da300f628bca6e839501031f6c62a407b87360e545c5404f85f60f04027859f2642455c1ca8078809f0f04149805d02720bfc17d83c3077632b4027826d00c23bcc0318fa5040201eca8c8ec70c0a219c16d878d0f1e3f1c3078fc080f7061c7c24079804e0a7490a8ac480bb01740a2805f804e42ea02ec07b05f60f0c1dd805d00c2018c1e0805f00f23cfc13a8f451502183c3c68f4880f30bec1e183bb00ba020403c407b85f60f0c1dd805d00c2018c03c83c100be149c03d8e0d1502020413a407b80f60a9a040c2ff031a09b4773407b804e0eec03d840307360e5414e90b32356313a03cc3c107860eec7b0806100c600fc540878d0f1e3ddc3078f7280c70a4c9fe4061841a009c1e083c307760bbc0d88293223646aca6e86ac80bf3d7c7b482ff1e810176702805d1eb20c0c7a1405d85fe0bf479e4051a0ea0062021c03f150101061b582c3250500fe25f8a38803714740e0801b03a500a61d28d9b2569009e1e1819900fe0a4c01f8299078200a402e8041094e01441dd952b053a05543cf9081135e2fd491192e10b864c849dc81691fbe35ec0e28043004e06da02ec293033201fc01f82990782129c02883bb2a560a746d9805d00be2b2c25182c480bf0de45508257022501765338a53058a344408940418776014414e804080a300fc149829903320f041e190f3005100fe149829d053206641e083bb007e43cc86681d726460454028805d0b12004c00c92211b5e017c02d8b2680bf30f41cc822d0fae06ca02ec051078200fc14990cd053a0eeca5b90db0f6e1ca46d7805d23e21e9414f826080bb1edc879810916ce016c3eb8c9b14c9016e0af8b1080a3066403f843f0782066401f811505260a6487981d7053a035c1e183bb00a252dc86d805b049a04c44f086730f0a42b457987d70119016e5408b3914720e6455940518782066401f811505320a4c87981d7053a0f0c1dd858900260064910816900a209345408b3907ea1efc51c405181ae278433990ad009a4c84941877d09aa146a01fc199054e00fa026c04d1f8a3fdc0c1907e809b16cc5aa8ff4807f0a4c14e83c1007e09949468154807f0a741dd803f07820a7414c819900fe035c1e183bb049a013469985f924420c9c2ff849f14421e144e48cee809b0a4c1e0915704ca010e14e83bb008600fe2fb803e80870a741dd83c3078201040cc8155135e15a49708129008609b46568a9915361f7454e40439af6201c7218c0515dd0106009803fa4420552014ca2f021e00949018028807b1dd418940358e5a1cdc28f40338f42159c398841a8063052c6a88e45022100be5fb8ce6805b124425e402985720bc2013c2550c4a2f3a006c0331cf6009c6da805d1d0600bc01e8e1300523a1c272800d1aee16140448df6801b017474180271b6a00a474384e5007a384c06c802f006a375406f802d007e0134306860b0c120b34006880b0102020c4458d99136202fc05c4029806639ec21c8471239a00cc73d8439006200f4709847126b61bfc06c84b708fe0174741802f006a37540138db501be00b401f8d610c1a182c304847b1aee00a473f840b111a22443f3884d013a366424985210a3a394455e80c501420a32014c48d00523a2a018c5d900ba3a0c01780271b6a00d46ea804d007a384c2fc85ff1d163a1c0c7818509ca36646fb8031012626c473f4029806a3754248818f1b31009e0198e7b087218343038029029e01040218d7708ea03540608d4707f601247148027272a54ec11c92b1037a4d4402d4043806639ec014814f087200d46ea804d0c0e014402f8e51061e036c15384fd18d2084c0218e611d1a38fc71488371076109c181882b103639fca4c8975058e13d408880dd0235017e02880331cf600a46b0805f1d1a109c73f850f01dd017e0208029029e00cc73d84390c1a181c030804900b6085c41b8e2910563292028c041005200b40198e7b087200d46ea803f009a017c41a80431ca203143fb887f00a23a3402d806181b20182028c0410c12181c02840438052053c0198e7b087200d46ea8609061e036c27e8c690426010a02fc041005200b40198e7b006a375401f804d0fd6030c70986011ae101060198e7b0052053c0fa84fd1ca2081410381ff1cc23a34714862b120100a60198e7b006a37540268e83005e01046bb80291d0e11c4a91935d1cfe009c212805f273a222c70988bb02da37dc00285910146157403c4041806639ec01a8dd508ea03446d580408053018c71480bb00c638a406380331cf600d46ea8d610c1a18247308085019a3a349af862b00520f641ea82e10f8a269473f81a5024e109402f8645112238fc41d8f6c819b00bc02681330bd24e747094085805a00cc73d80351baa00fc306860b004e0374076935f1bee3a3404287ed0241031e0198e7b1ac202ec7308209040a07ec7468e511c7e4d7c013845481770b9ca134063806639ec21c806303fe08047288e6101b6) (ReplayFast.packedGroup 6 0xdcc1c687290eb2433c5328b2302b2088430381b90d820d744c88cbd10e6040422691dd108a028430f90bd2402091c401842b040e1fe204ac4c708c20254532838d06a643cc1a7409595ba002459c85a7098e0a5c540403b898e2a0404a82ad00322b740048b0d15de2ce4acf88c90fe200ec0d081eb172a2caa04ac0191565023e55f82c51615016e07c805a810f09f42c3864a80fb01f403a8719009217cc72b406186920d1c024405b81da212410a82f280af015c02d805d17ed016e02b81e70f6a1b2c033405786d2021c0308289011243cc02d833300ce176486687d702ce2c84563808f001e287402b801914060332047c7d70f7a2bf402a92611b8e2c2c4dc85891406298a030c36900c2021e02e95fa80c30184879805b07960e4c02e87b70f721a741808109011201ce3de87d7010e370a030c0610db2097412f87b9011e51ca033c7bd00810186879805b042a075ca0b86d900c200843dc87d90806015c86680ad001e01ca02dc3690f7a006e00d834302a20b5c02d401b80ce006c012cdb101f9006e01280270772006c13e819b017202548bc80b0804b1284058401b818e066c0a8820f13c6006c9298129004a03dc007824b03e5006e0a8819b13c6036c03380c70772066c06b860100ba10cc67a801a81af017406b40db841e019c06383b9004e0544a0482f517f207cc03880b080cf0ee41df802702a202c4033912706960db2063c15101b902c61dc81550162371c5f2801300a102c61df815521e6433402d83b9004e0d346c58d7f0fae0b8c1cc816716460fac058895f02d22c34ae3815b1ff102c671c867d07f6424c380905a80b70ee40cd83bf02a20d041a18155219a43cc0638dc701620e6459a8b27159a016c16285c1121d031e0cd80da8163055419984d7219a01741a6815521e6022450180b1019a370c0eb80c71db103be11b8ab2812f08cc04b8279050503ae16a81910326062c77540e98f024ccc19540e19e12063c7c640df9fda1e2c7f940dd8bf2067a06dc0512946436a06bc1690a82024c86280fb02c903567728be31dc605e40e640d18b5a41aa066d5fb24b600243db81091b8626e45908b230fae2c9a063c0891b5e0dd46d340c385c62b32060d14f083d02feacd8b3a8177007c0128781067d02963ef8a648147361420140a1848e0294124409d8fbe2c32046c22106f216840ad8713046a0d743f88715125a176a044ca7300db0224542808514ee027453885b1098a112c04685510fe224ec0368a6d15021d8c4cd408d814229fc05180850956322a036c085014202340368a82813b027453f80a1811230ec542409d813a1284201408581122a1454087d101122a1454080851506028c8f885890e52574c05040a381122a141b48a80810b2a040448a8506d20234541808514de0b1453f8a7101122a142c495d30e461d0c3ac8a7314f60fac051845d07ae02ec9f185bf288a16f47bc90a509ca003c85140bb87d61afc3038089150a1d8c1628a7f14e2111c374879714ea16dc261852b0eb629f425884172a1e19445ce88d711be24c445787f30ffe22b44c9959d06aa0c1c07481a7056213bc409810281470214537808d150616241628a7f2ba61d6453d86bf0c0e29ccafd83730d9629c40448a8521fa38c460f8a750b32130c295875b14fa1bac5148365043e34e4536408581122a14540808501431f5c53f4085811a2a0c540858b010a574a04eca8101121f64542408d81122a143e88a808113022453f800915061f74540408980122a0c540825b15025584535808914ee170c2918a6d015629ca044c08914ea0234538956114d61274537800915062a043a28bdd0fbe29b420185c90a4502360448a751502023492f8a7c811b26cc3288655185629ea044d5250806002432b408581120214541408980122a143ec84ab0805021639487d1150a322412d40838faa100a040cacb058a2cca03dc89510a629543c6867680f30e8c23e406386ae467c1568a6a80c30e3c712405f907e006202ec5fb035d013e1e380270791010e3cc8b80804f0a7401340298fbe2a6a013c0270052010c97080090d65010e01380418806256c6c740298052052c02f403f8faa2ffa014c3c1077600a41e1826b009e009c0208063053a4a3401f82df15020da4160404180520f041dd83c300ba013c135804304620db4020803f04260a4c934404187760f0417d8041078632b40308fb3004e035c5408079014e094203cca8101be04bc1dd80270786183c837863f020e204c43c83c107764fec1a6802707860a74149928d1bb2546465890291daa09141be4061859e2a043c6878f00f20c0c7e5860f1fa1010e1e09271005101062cf804080530a7401383bb22e200a402190b323560b7a021c3c121e623f2014c0d7004e06740a280a705260a6402782fb07820f0c1dd8251008643cc03d82f300c21ccc5fa8029156501ee1e083c307762a04132803f00c632b2021ccfd145e010a03cc78d0f1e4144307904e809f013c17d83c107860eec03d839501023ec42cf932122ae01e2040c117031a32b41368f2480c30f0417d83c307760bac0308cac80f70a4c14e829905f6009c1e083c3077601ec17989a7145e1ccca6e8bf5072a2b9c0408da280f7013c02e839b00f60b4c14982fb07820f0c1ca808321e60b0403c932123023194185818d203a)))) (q (q (ReplayFast.packedGroup 6 0x18600d804e80bf16fc87b90c709a234b4142851c80af167ca4e831680ab110406c804880a30abc1ca84cb0d1e0b9426583c4808b038c17a80451e15010e0c281891df500ee79381811f7100be7f78d0920f5008e01190f906820d1433782f8804719ac334806105f100662848098802f00ec2c94009807200041b48009000200e400b838b277a075402b82e30746013a00bc00900720004044801700321634176401980120064011917d1541008e02f81092455006600080391406496c0448017073201ca00bc009000212ac1ac829d0ca209fc02e8aa124b6280c5618a5307324aba004c0010046002401d80190b120adc08483990076002401180190b120adc084803903ce022400b84b314061d641ac93c50882194429783a301160d142fc802f1b21005e0008023001200ec00c8589056e005c3658599169e307c22f8165021603cc0078d58803300e40008023003204240d180170076002436587590f7a1e742ce8359053a1bc432884410966010c1d1808b012e0664aed8086808709ec548894f152901060078602802f00ec250800980021ef4020801700461d640048b2115da0fac35f860703ce0224395872900021e5c8f8858901ca2b6c501844714c642f446b87f3044256e4084401780461d640048b210c0e2bb401c81e701121d0c00087630f2e00645858017021211242628577071a1b641568827044e484a011c03900020da4011805d24b5008e0118051008600ec97e805500ba574a02ac0010f7a0a7c23080e515b62c84558808f14c616c422381c30fe223c457640438076014400087bd00460a7c3cb803912be162497e80892ba608a46d78a6301ca2b6c5908ab10442111c30382ad008501461c1801911a200ea021c07b0ff9008e00087bd0072008c1c584c700ce075402b804f0fae0e8c6c54023800200e40118368807700e41b4800080474bf4011805d0f65005e00b8a62804700e404480010ec61a74365800916422bb453183eb002e16248f883010982034c55840178002006458580951561002601c87d700030b0401d80090086000414f8ab701122bcc0118403002e2c0c0a684c300aa4bf40288a690da2157c59340558e521d648f882a080a30024011840315e60b0455b804301120ab401d92fd0f6a1ecc53483730b12088458885612379005e004802308062bcc1608d7f156e00e40218089055a1d2c3cd800100760a7c737801705422c4459787590892131430487650dbe4bf4413896914d1008e17b800180122cd40218009007611841608039011235fc579802305422c9c02884030c7e015453480011b2e45d42aa8ae080ab15f41f586bf156e0ab411083750f9e06e450d88d703d22b8486f84c306ba572c0e9405180760fac35f82c100122adc0218089055a1b2c2c48a030f72574c53483730e521f3c46e91f111ae0ccc57090df088e2f149df8469165d008e92d805d0072002401d8461058235fc1478b2f0eca182492d856f0eb23e6455b804301120ab43cd8af30d964cdc3ce84030b2218fc0118b03098617443ff88a1114e19d42768ae107c21bbc22d95a3192a06b41124023956e29a411086c70c121e6c23084d10f020af42648e47039e0afc1f0802302ca430c57086e7172d010e00484c7166a010c26380090081010e1c5800900760b044af90f31afe2c445798b270142043201dc009036a00ec021858d24b62c9a021c03b164e00ec1e6914500860144a6e840315e629a40e8806c80a3100c0218a5f277a33740e88bb680872c44b0c8b26807700ec00483cc8077002401d81b5098e0574365808916220ab443b858b08ae0dcc1c68e3114d20564110835d10e6477442290bd18a60f8404f8a3c80771e940f68b350076010c9de815c807700ec1648a688077115c2c595b10f3600e43a3860701120ab46eb803b11ae05642b58d4b098205343ff404380720b2c5b593bd1756561c01dc2ad1bae08841ba95f8807300e402190cd1632002401d80551671010e028803900be4ef45408373071a00245598b0d1672056c02140558fb61274598404394ca2acc11082ad161a2bbc1ae88750fe2010c58c8d892181010e5598a6515de1b5c915858d0eb22c8c02184450501014601c805f277a2a0436b95c3242e162c22b8373071a1ca43ac90cf02b2010e0848a6516460884156835d10e6477442290bd2776314a01cc03900862acc02880550b7e0062021c0391566002417480408073010c01c800914ca2c345018589163200ec6cb8040808700e40048b0d0086131c4af80408087002459c8aef15922a040218bcd1645010e540837500122ce401c8b0d15921b1c110875924b6162458c83990b52584443991a3108a24f43ed835f166232cc59540398072010c564822129ba2a0415690f306e62e64577404387f200e601c854914ca0e3436c8a0300ba37ca01ccaef098a010c110800915922c8c59c86070ea600e454d809515020e2c263810d1662028607f81f0812b181c1f584490d7e0884262879b0f9e06e406988d7216a1f043f9404396462bbc1b986070ea6025411083750d822a040048ac9098e2ce4598804303e22a6c07f810c812b0254540838f14c902560048ac9167216d4229403b80760bdc598403b8d9600ec11f8ab2807700ec56e800916721ba4577897d12f2131c54082ad012a2b2443b92170b16) (ReplayFast.packedGroup 6 0xb4039801700f701c40054073a442014e005840309a62d2c6a2402d81b206740a28053076a023c8b8811102a614740168d7a80cf0444033801680e311641da84d280cf002c1cf84d280c7144c9c3939d003e03c44fe95da80a3005c2ee4043891212a2011c06722b5002e00581d28023049405c400d9afa010c070400b810a040c0058085001a0a8c01184a115c21b3c59c800109ea12ac4668acd0ca2111c0508161165e2eb40388ba5164e066454f8025095a0464008808908f21e8442e91dd0101008e00580851672096c0004011810a002c000807500222c42005c085020602140048075001a0a8c0058085094201cc011837300a21db42dd80890de20e64374899b127224dc49a88a310b621bc03195890d2601ec24280b3117207646658a8c8047003436791df0046265c0cc91c480e700341c48090801700340428075021e040c20184a100e61f4456e86e9001602745864073810a040c006810f080612843b680750072012c4cd893911ce01cc04483891f860d0405880af0c66066425280d280e70214081800d00ea0e6403980e5013b1e8403c407b89861db42dd807a8127013c00d83ca8123265c0cc84ac801b02140048091010a0034085800115e6130c0498b39074612ac56680bf08ce24ac49491dd11ce22a468c8b272b2e12845978b3d15c1024e0428102812302146bf800d810a0024048876d010a01d408184ab00a21ba404e87d104ce29945648379001a24e4049400d888e01d453282210f36211478b95670c0e00345958b230182079c659409d8b6e1ba43b6808500ea1e6c0718107019a088404986c7088e24e44518f172ace120c30380d307fa02c4375877f1a35024e4cd8074812302142508102810b00f403a80850117031cab0803901ba02ac04f4085874e008420184f50cf60e9c01084030f3e01d411e847d06f20292040c09129fe233203acab300ea100c06b87d100522ada03acab30fbe035a02fc0bf15e5008e36782a30942089c37888cd066e13cc25980232bad00a61d3802197ea00a491085c30b324b848d589af210200f40108b311532042402f8075155e308461685d3185101d6055807480430a7497092212356420441680cf017217e4010823329a632a203ac011196d019e1d08029805242043bb87330df608c4aa191650b86019c04992292a6201d45d48d1e80cf00a48b285c3175208c437d8777050d00a69118403007a00a433d80c68053166420183a101461ddc3b0802900ce173c08c8081009600e406984010a5a140c8a08b3c810349dc04282ab0b9e028c3bb87950fbe1d4456e8b2b01162bba033c40300ce02740728067805249dc20181130072100c93b802902261e64051877701da034c3a582ab0102019c066849d0095044e051873302261d843ef857515020aac3a885eb076100a6201877b00521dec06e4113874249ea051c7770e660e8437d82312a86028c91190810b8652e40898d1f0f5d044e03a82992ae1028e20180a30ef21f7c57f40a38ef2036a048c6f10d9e089c04881a8811b15d4046401d831e0072004c009014502fe00480be822300246ad410f80123612085c00925690426004828a820f00241d241058012259a081c00902a904060048de881ff002449240fd80124baa07dc0090bbd03e600489be81eb002469b40f380124422077c0091fbd03b60048a8281cb002458740e38012299a06ec0091539036e0048b0081af002455a40d380122cb2066c0091595031e0048b32818300241c840b180122c92056c0090ebd028608582d915c1027e0048af08133002401e8350812b002449284ab1661023e004841c8117168c29440818c1223ca033c4cb0ece182493184fe80bf1dec29a405195ba2b843e8804b80122b7a01ec08f01163164033879f00be488c1d392e10df634442cc85c3235602040288c9d186e2fbc6918401072a046404a8693088a111c637823b16d20de4951803d10e2012c572409580be022c62c80672446170c1d391ab00a2348c9708bef010230dc6888c9d0b32023c35b8795113e2464110885d16d226ac6654081811e13d403383a72356022c62c8d112446170c02f927715024b842cc879500a232745f78d230802046404088b715c90146045805f00ce43d43b083a72356488c2cc8c591a224b840478b2b15362b7408c8050811f019c02f921515fd022e02f803980722cda040c067074246ac02f803924464c5c8b48cf91f92170c060407b8eae4962039c15b0f0501b6267805680cf017c01c80668003000459d405f80be1f5c00080678dfe055202fc3d32a4a0f4c02f87d700021f7403380ab00da0e9c8d58ce280db488c1e9805f00ce02ac2e485c30fae00043ee86370cb2323a033c7d700021f74039405f8fae000437f805f074203ba02fc7e30fba1f5c00083d300da1bfc07790810fae00043ee86ff00be170c04087cb0e62322202fc9af18c646ac84082fb0fae00043ee922324ee4a3498b82310b3205648b494b9229e017c56f8b01083e019a039c7e300db488c90a83a725c2170c5eb8be7235630242c78bf080cf046403384011a4a31845dd879909964fd419a88c91ba22612033cfd30f1e3ed202fc3a7077a534a028c44b09961adc3ca8401123222d428240118b5e1dd43ca80110f4e014202bc067001e16fc02b805d00bd019e2df805d2251)) (q (ReplayFast.packedGroup 6 0x1e001800724461672003c03d013a005a001c007073e001c0019477003200fc1da810d018d001e00b80210022001c01f80750016056c03683d101c9001e00180510031000e008800d0306007c2938003002e008400c801b004a0114015830d1f72009c003804d010209ac04482d104623e9c9fe803d01d9009600580e9004900ae00b8021002200640318031006a01d2006c0270022000c0158045085e003400b8021003e00642ec8fcf20be039c0628199003641c4102878f005a0c34031803100ea056c586402d819632fc1849091212e10c41ea89b10afe4e5c1d68096804f009c00c400d9d92060c76e40078032000c00b837300420182001c01f0022006400b819b07720ed400180d11f8a1e3c0c08f29007a01748468cf50129000e00c83b9002e007c008800300761e3c01c87ab00ba0032001c0190772009c008802b085e000c76b9057007a001a001c019004e005c00f80030f1e017401c87ab20c5000e0088205005a00f4001402d805610bc00b801f0f1e00e43d5805d1dc1007e008802b0032005c300802720c2007c6b98fd707720ed40c0907921123ccc01e842f1bba3b7a00fc019003e0ee400b80190c02009c8309079040a51dc7be8011003e0ed484480a9005e022417d80c6803f005c00c86010022008484d8051007e01d40058025099e2d82008c019002e18040168011003e4c7c01f834101d2002a00fc02d002e008400c801f0062011c0128ffe808f007c0168047002e00640188090803f011c00b802d0042007c01e808e803f00b4008830d1f1e04bc01e8019004e3fa4015802d002201142178ecd018a3e3c7ff80170042180400d8ff108ee0bfc69340118022005c0168019004e066c0cc803d010d0046a3b802d0032014401f8011021a007a008c019005a014401f9477002e066c0cc83bf003e0acc02a8043002101563c095f5041600f405c401f8032005c941801f0086576a028d31f046202da023c02d09a6005c01f803380da002a016c019002e0ee41da802d00e200fc0f3863d00ba00ca016c051005a1ccc00c83b50772005c0cc860100ba015401e80471fde037c04a4047802e00641dc860103320ed4016873300aa00f404f805d05e651dc055800d008e03fa055c02d0e6600641da83b9002e0174300802b07be1a7c1b780ab201211dc7fb87ab007102ae00b8091801600f4a92808f813a1672016c01700ba005c0168041807a027a016c019002e03bc30083b9200640247f7878f007a02ac04e85631a5616f464e402b8f421e7c39b87a30032005c005801b0c0200b4020859d011e37f40158024811f1e8c03a87a10316056c74b8e690f1e2c32020c017003200b43d180750f421e7c74e8e07006b0e642b0402d8f46002c0a98027007e1e7c39b872d0d461a6c00d860103360ed401a851b05d6118c83b80908033006400b805d0081006600c803f046200b4028c39f007d00b6064808f06e1006693b800a802f005c01680bb00a1005e00b803f017a030400c800a80a301442014017804600b405d801701f62c7480c900902e20e7c84f4091807a0242063c3b9076a0baa060c79f0f4602ec0608e07021e2e7a060c79f01762c7205ec0bb005a005c07d8cf0817700b405d80c9073e02f42b684d1001502f601680bb240e005205dc0bb01ee040205dc0bb017a00fc267800a817b02f405dc0f50255010e01e809c803b010c00e8ef502fa3e5a022c0eb008902d605a8b6c80a7014c04440b78b3e340c941409381b2024a040c389010102d64aa8d8c8033079c00c836681030e0401f404f87120384027407986c2002a021c01d02fe064c776403f809201fc03c83d1008600fc201404380f201d4044808100fe010c1cc8af2808701d40ad808900f20ddc3a8807f007a48f48d1892f008602bc3e8809f159102be04f8acc80f301fc0248169007a01d407980390002041c06c8399074637f40578403012601e406040af8fb2000203fc03d00161de4063407780ee002a024c03d0016012403bc5bf02ae015c2df800f00ed012601e800b00121734057402b8dfa02ec3c0816b0a3e1034208811f00fe01240158233016d012603f93f903ca02d402440438d862fca014c043005101e603c8028810f021c014409b813600a2078c23f005103b68bc802881c30fa4014407780ee00a206cc29d0051035e6ce802881ab471401440cf99e600a2066c9450051031e8b58028817f2eb401440b985ae00a2057d3db005102ae8bd8028814f1bc401440a58dd600a2051c6cf005102863648028813f12ac014409d894200a204cc4b1005102463878028811f0aec67d40858b62231a00ec191003901ae035800080fb0ecc00040598aea100a027c04f00b20f3a014cb3100521f7c063402980fa00a4201408182b607841bb82ad0d0a1a0c1ae91ad09b501ee3d1807a80fb2cc406387d1166901ee1ce83810485015603e805480e703e4579406795fe2c3495c8ac880a7014c3164059874e0a741cf83a30131014e77882cf01a900be16795de805b00b48b88058805b00b400b811100f500b602983b9005a023c013800d005e032c289819d014e100c09680670bc2400c0c28fd480cf42348318fd91f0242a4102878f065d014e047806700a6100c8cd8d450b4248942d28af480a7019c04780531a8a44a458e402d811e0ed406c819d028a) (q (ReplayFast.packedGroup 5 0x240a004c00b0012003400c800b00120074001801301b6003c00080390ec6004402585bd0dd21f0c49b885b000e019400b837f01ba0e5c04440138016003c0104009801e0022008c00f007a0274004400b800600e40058003001e0004072804b0ec6004422585b5000e000c0078001007a035c05988a48023001c001800f000200f41cd80dd01ae153498f400b807a027400840078006003c000800501c601d4005804902d200e411080f301ca001c3b180130096171400440138732137c04289350e3e4b92008c003001e0da4000400f801e008c03a400f800600f4045400580f6002c90a80248007007c04180030016003c1bf80890ea20dcc01e801f013e1f44001801f000a06ec033400f807a000c00f800b0f7a0e7c0494005803e020c021800d003a000c005839f00320d8a001c01f0106000c00d8549003e1ef4008859d02d2001c009801f00ea0e640ad803d0a921ef404f800507460aa452180c3133615ec11740058e363ff2001c03d003e1f54201809d007a007c3ea840300f61f44532800f0036152406c80050006029c93b80f101ae0e7c04f80a104b20f9c01b80ff263e386c1cd8a9a800700142da803d0006005430140058b6a00f400280130336000c91480d68037007c013840300360eda013c7d5003f007c03f8023003f002400f803d004e2cbc59c80d9017e2c9c0168a69005649dc044810500fa24a4429886500de2a7a015c03d004e2cbc016802b007d00b605280d90146020403d80cf0136033401f80e10ab2035200fc03d003e2c4402c857b015d009e00f8073001200945348027164e18dc8ba8331011200ae01e8b390e8a007c58880af24ee01d4005810b0022561c2ce8304804f00f4050802701e200fa013d277004a29a43628b390e8a007c588803d00ea08842ed892b1a922b8404e808d0805009603d803f007a00940e38009013215640274025810200f40518336803f007c00e8008803f007c010c01b0011007e004801f16721d140058b030f2a003401e807b01b22bcc261804124ee0064044807d00d6005c49480bf04062a7a00fc03d01fa027c02f401d80260032008c5c50021006e2df800c803300f400c83e701ad006601f803302d1005e0349186801b010c00680070a82066c0cc803d01b24e1c00b85ff24ee02e40708bf9010e0ed4179805b0e7e0e1200bc03d001a001c01f8043002b150406b400d807a003402b806d007e126c05680a10051003600680430a9a001a006c263002e003400a8079062e005c00a949b002e005487b800b02c6103c3098052802f001c2458316802305a4003400d803a02d2003c017007a0064003807100ed) (ReplayFast.packedGroup 1 0x7a000c00280e3001e0004003800b00120e4c1cd80dd00720364118927701da0ea4014808903b2034c05080b104a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33631 : (runProg 6 (evenMask 217) (s33631,get4 s33631 0) p33631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h96 h104 h106 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33631 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z7372,(R u1 Z6 1)⟩,⟨(R u4 Z984 4),(R (R Z4580 u106 106) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,Z5494,Z1782,Z1782⟩,⟨(R u104 Z2498 104),Z6266,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z175,Z3632,Z7743,Z175⟩,⟨(R u87 Z1178 87),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1995,Z5701,Z1995,Z1995⟩,⟨(R u53 Z2723 53),Z6542,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z456,Z3829,Z456,Z456⟩,⟨Z1348,(R (R Z4874 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2212,Z5800,Z2212,Z2212⟩,⟨(R u64 Z2877 64),Z6917,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4042 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1528 96),(R Z5324 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2362,Z6010,Z2362,Z2362⟩,⟨(R u121 Z3041 121),Z7167,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,Z7501,(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R Z4640 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨Z2585,Z6338,Z2585,Z2585⟩⟩,⟨⟨Z238,Z3683,Z7808,Z238⟩,⟨(R u96 Z1222 96),(R (R Z4814 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u104 Z2064 104),(R Z5735 u124 124),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 Z2742 117),Z6602,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z535,Z3868,Z535,Z535⟩,⟨Z1381,(R (R Z4890 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2239,(R Z5825 u124 124),Z2239,Z2239⟩,⟨(R u57 Z2929 57),Z6949,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4298,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1583 96),(R Z5381 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2405 15),Z6074,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7200,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3527,Z7562,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z4708,Z1088,Z1088⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5569 u124 124),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2639,Z6410,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z340 4),Z3729,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R (R Z4842 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z5762 u106 106),Z2083,Z2083⟩,⟨(R u53 Z2760 53),Z6717,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z3980 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1421 96),Z5081,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5854 u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z2945 121),Z7043,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z890,Z4378,Z890,Z890⟩,⟨(R u96 Z1646 96),Z5414,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2429,Z6154,Z2429,Z2429⟩,⟨Z3228,Z7252,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3581,Z7679,(R u4 Z158 4)⟩,⟨Z1125,(R (R Z4763 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1924,(R (R Z5669 u106 106) u124 124),Z1924,Z1924⟩,⟨Z2689,Z6493,Z2689,Z2689⟩⟩,⟨⟨(R u1 Z392 1),Z3783,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R (R Z4858 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2143,(R (R Z5780 u106 106) u124 124),Z2143,Z2143⟩,⟨(R u53 Z2808 53),Z6878,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z644,(R (R Z4016 u14 14) u78 78),Z644,Z644⟩,⟨Z1476,(R (R Z5154 u106 106) u124 124),Z1476,Z1476⟩,⟨Z2330,Z5914,Z2330,Z2330⟩,⟨Z2999,Z7119,Z2999,Z2999⟩⟩,⟨⟨(R Z942 u23 23),Z4512,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1712,(R Z5472 u106 106),Z1712,Z1712⟩,⟨(R u64 Z2460 64),Z6214,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R u64 Z3278 64),Z7303,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z7392,(R u1 Z15 1)⟩,⟨(R u4 Z990 4),Z4604,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,Z5501,Z1790,Z1790⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6286,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3641,Z7760,(R u1 Z186 1)⟩,⟨Z1182,(R (R Z4801 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u104 Z2004 104),(R Z5711 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2727 53),Z6554,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3837,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1355,(R (R Z4878 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2219,Z5806,Z2219,Z2219⟩,⟨(R u104 Z2897 104),Z6928,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z720 15),Z4126,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1537 96),(R Z5337 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2377,Z6030,Z2377,Z2377⟩,⟨Z3061,Z7180,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,Z7513,(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z4674,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),(R Z5547 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2601,Z6361,Z2601,Z2601⟩⟩,⟨⟨Z270,Z3710,Z7843,Z270⟩,⟨Z1235,(R (R Z4818 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u104 Z2068 104),Z5746,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u117 Z2747 117),Z6622,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3876,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1389,(R (R Z4894 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2243,Z5833,Z2243,Z2243⟩,⟨(R u121 Z2933 121),Z6998,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z833,Z4312,Z833,Z833⟩,⟨(R u87 Z1590 87),Z5389,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u15 Z2411 15),Z6094,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 Z3171 64),Z7217,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3547,Z7583,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R Z4728 u124 124),Z1101,Z1101⟩,⟨(R u53 Z1879 53),Z5576,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2660,Z6430,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z361 68),Z3737,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1294,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1294,Z1294⟩,⟨(R u57 Z2093 57),(R Z5766 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2780 117),Z6761,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3990 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1432 96),Z5108,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2295,Z5859,Z2295,Z2295⟩,⟨(R u57 Z2949 57),Z7051,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z903,Z4398,Z903,Z903⟩,⟨(R (R u96 Z1655 96) u128 128),Z5424,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2435,Z6174,Z2435,Z2435⟩,⟨(R Z3259 u128 128),Z7258,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3586,Z7692,(R u68 Z163 68)⟩,⟨(R u87 Z1158 87),(R (R Z4767 u14 14) u78 78),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1949,Z5675,Z1949,Z1949⟩,⟨Z2693,Z6500,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z401 1),Z3791,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1329,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1329,Z1329⟩,⟨Z2154,(R Z5784 u106 106),Z2154,Z2154⟩,⟨(R u53 Z2820 53),Z6898,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4023 u14 14) u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1495,(R Z5169 u124 124),Z1495,Z1495⟩,⟨Z2345,Z5962,Z2345,Z2345⟩,⟨(R u57 Z3003 57),Z7128,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u87 Z950 87),(R Z4542 u124 124),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1726,Z5480,Z1726,Z1726⟩,⟨Z2467,Z6222,Z2467,Z2467⟩,⟨Z3321,Z7340,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7457,(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z4612 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,(R Z5506 u124 124),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6306,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3649,Z7773,(R u65 Z208 65)⟩,⟨(R Z1208 u32 32),(R (R Z4805 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u104 Z2010 104),Z5718,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2732 53),Z6570,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3854,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1364,(R (R Z4882 u14 14) u78 78),Z1364,Z1364⟩,⟨Z2224,Z5812,Z2224,Z2224⟩,⟨(R u57 Z2916 57),Z6936,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4178 u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1551 u78 78),(R Z5363 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6046,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3072,Z7190,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3495,Z7520,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4684 u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1848 68),Z5558,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2607,Z6374,Z2607,Z2607⟩⟩,⟨⟨(R Z280 u78 78),Z3718,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1256,(R (R Z4822 u14 14) u78 78),Z1256,Z1256⟩,⟨(R u104 Z2073 104),(R Z5753 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u117 Z2752 117),Z6646,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3880,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1393,(R (R (R Z4898 u14 14) u78 78) u124 124),Z1393,Z1393⟩,⟨Z2259,(R Z5840 u124 124),Z2259,Z2259⟩,⟨(R u121 Z2937 121),Z7017,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4330 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1633 96),Z5401,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2415,Z6122,Z2415,Z2415⟩,⟨Z3204,Z7238,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3563,Z7603,(R u4 Z149 4)⟩,⟨Z1113,(R (R Z4754 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u53 Z1891 53),(R Z5584 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2666,Z6453,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z371 68),Z3749,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R (R Z4850 u14 14) u78 78),Z1302,Z1302⟩,⟨(R u121 Z2121 121),(R Z5770 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2784 117),Z6798,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z3995 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1450,Z5137,Z1450,Z1450⟩,⟨Z2316,Z5864,Z2316,Z2316⟩,⟨(R u57 Z2953 57),Z7083,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z913,Z4414,Z913,Z913⟩,⟨(R u1 Z1663 1),(R Z5451 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z6189,Z2444,Z2444⟩,⟨(R u64 Z3265 64),Z7263,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3593,Z7702,(R u68 Z167 68)⟩,⟨(R u87 Z1163 87),(R (R Z4788 u14 14) u78 78),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u104 Z1961 104),Z5685,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2705,Z6514,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z422 65),Z3799,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1336,Z1336⟩,⟨Z2161,(R Z5788 u106 106),Z2161,Z2161⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6906,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4029 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1499,Z5182,Z1499,Z1499⟩,⟨Z2349,Z5978,Z2349,Z2349⟩,⟨(R u57 Z3013 57),Z7134,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u87 Z961 87),(R Z4558 u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1736,Z5486,Z1736,Z1736⟩,⟨(R u104 Z2482 104),Z6242,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3337,Z7350,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,Z7483,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z4624,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,(R Z5529 u124 124),Z1814,Z1814⟩,⟨Z2573,Z6318,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z218 65),Z3674,Z7787,(R u65 Z218 65)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z4809 u14 14) u78 78),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2029,Z5723,Z2029,Z2029⟩,⟨(R u117 Z2738 117),Z6586,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3861,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1373,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1373,Z1373⟩,⟨Z2235,Z5818,Z2235,Z2235⟩,⟨(R u57 Z2922 57),Z6942,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4184,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u15 Z1569 15),(R Z5375 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2401,Z6061,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7194,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3501,Z7535,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R Z4698 u124 124),Z1076,Z1076⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5564,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2622,Z6394,Z2622,Z2622⟩⟩,⟨⟨(R Z329 u79 79),Z3724,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z4838 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2079 104),(R (R Z5758 u106 106) u124 124),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u53 Z2756 53),Z6690,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3884,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1415 u32 32),(R (R (R Z4902 u14 14) u78 78) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2273,Z5846,Z2273,Z2273⟩,⟨(R u121 Z2941 121),Z7038,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z882,Z4350,Z882,Z882⟩,⟨(R u96 Z1638 96),(R Z5409 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2419 15),Z6134,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3208 u128 128),Z7245,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3574,Z7641,(R u4 Z154 4)⟩,⟨Z1118,(R (R Z4759 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u117 Z1907 117),(R Z5664 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2671,Z6474,Z2671,Z2671⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3776,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1313,(R (R Z4854 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u121 Z2128 121),(R Z5775 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2788 117),Z6839,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z599,(R (R Z4006 u14 14) u78 78),Z599,Z599⟩,⟨Z1470,Z5147,Z1470,Z1470⟩,⟨Z2321,(R Z5869 u124 124),Z2321,Z2321⟩,⟨(R u121 Z2977 121),Z7098,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z917,Z4496,Z917,Z917⟩,⟨(R u65 Z1694 65),Z5463,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6196,Z2454,Z2454⟩,⟨(R u64 Z3270 64),Z7287,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3603,Z7724,(R u68 Z171 68)⟩,⟨(R u87 Z1174 87),(R (R Z4792 u14 14) u78 78),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u104 Z1966 104),Z5692,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2716 u124 124),Z6534,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z430 65),Z3805,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R (R Z4870 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2196,Z5795,Z2196,Z2196⟩,⟨(R u117 Z2846 117),Z6912,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z4037 u14 14) u78 78) u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1509,Z5189,Z1509,Z1509⟩,⟨Z2354,Z5990,Z2354,Z2354⟩,⟨(R u121 Z3037 121),Z7149,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4573 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1763 u106 106),Z5490,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u104 Z2489 104),Z6254,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3353,Z7362,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z7388,(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R Z4586 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,(R Z5496 u124 124),Z1787,Z1787⟩,⟨(R Z2503 u128 128),Z6278,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3633,Z7744,(R u1 Z176 1)⟩,⟨(R u87 Z1179 87),(R (R Z4797 u14 14) u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1998 u40 40),(R Z5702 u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2724 53),Z6549,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3830,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1349,(R (R Z4875 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2214,Z5801,Z2214,Z2214⟩,⟨(R Z2882 u40 40),Z6923,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4044 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1530 96),Z5326,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2365,Z6014,Z2365,Z2365⟩,⟨(R Z3050 u124 124),Z7173,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,Z7502,(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),Z4646,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),(R Z5539 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2598,Z6342,Z2598,Z2598⟩⟩,⟨⟨(R Z249 u14 14),Z3684,Z7809,(R Z249 u14 14)⟩,⟨(R u96 Z1223 96),(R (R Z4815 u14 14) u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u104 Z2065 104),Z5736,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2743 117),Z6610,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3873,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1384,(R (R (R Z4891 u14 14) u78 78) u124 124),Z1384,Z1384⟩,⟨Z2240,(R Z5829 u124 124),Z2240,Z2240⟩,⟨(R u121 Z2930 121),Z6979,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4309,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5383,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2406,Z6082,Z2406,Z2406⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7204,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3530,Z7567,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z4720,Z1090,Z1090⟩,⟨(R u68 Z1864 68),Z5570,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2645,Z6414,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z345 4),Z3730,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R Z4843 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),(R Z5763 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2761 53),Z6719,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z3986 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1425 96),Z5087,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5855,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z2946,Z7044,Z2946,Z2946⟩⟩,⟨⟨Z897,(R Z4382 u106 106),Z897,Z897⟩,⟨(R u96 Z1649 96),(R Z5415 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2430,Z6158,Z2430,Z2430⟩,⟨Z3237,Z7253,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3582,Z7682,(R u68 Z160 68)⟩,⟨Z1126,(R (R Z4764 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1942,(R Z5670 u106 106),Z1942,Z1942⟩,⟨Z2690,Z6494,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z395 1),Z3786,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1326,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1326,Z1326⟩,⟨Z2147,(R Z5781 u106 106),Z2147,Z2147⟩,⟨(R u53 Z2809 53),Z6884,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z645,(R (R Z4018 u14 14) u78 78),Z645,Z645⟩,⟨Z1479,(R Z5156 u106 106),Z1479,Z1479⟩,⟨Z2334,Z5923,Z2334,Z2334⟩,⟨(R u57 Z3000 57),Z7120,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z943 u23 23),Z4520,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1714,Z5474,Z1714,Z1714⟩,⟨Z2461,Z6215,Z2461,Z2461⟩,⟨(R u64 Z3281 64),Z7304,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3412,Z7431,(R u1 Z17 1)⟩,⟨(R u68 Z999 68),Z4608,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1791,Z5502,Z1791,Z1791⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6294,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3642,Z7761,(R u65 Z202 65)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z4802 u14 14) u78 78),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u104 Z2007 104),(R Z5712 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2728 53),Z6557,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z469,Z3839,Z469,Z469⟩,⟨Z1358,(R (R Z4879 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2220,(R Z5808 u124 124),Z2220,Z2220⟩,⟨(R u104 Z2901 104),Z6929,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u15 Z721 15),Z4127,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1539 96),Z5339,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2382,Z6034,Z2382,Z2382⟩,⟨(R u64 Z3069 64),Z7183,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7514,(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),Z4676,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),Z5552,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2602,Z6362,Z2602,Z2602⟩⟩,⟨⟨(R Z275 u78 78),Z3712,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1239 57),(R (R Z4819 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2070 104),Z5748,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u117 Z2748 117),Z6634,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3877,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1390,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1390,Z1390⟩,⟨Z2245,(R Z5836 u124 124),Z2245,Z2245⟩,⟨(R u121 Z2934 121),Z7004,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4314,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1592,Z5396,Z1592,Z1592⟩,⟨Z2412,Z6102,Z2412,Z2412⟩,⟨(R u64 Z3174 64),Z7222,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3548,Z7586,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,Z4730,Z1103,Z1103⟩,⟨(R u53 Z1885 53),(R Z5581 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2661,Z6434,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z365 68),Z3738,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1296,(R (R Z4847 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u57 Z2095 57),(R Z5767 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2781 117),Z6774,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z3992 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1444 u124 124),(R Z5112 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2299,(R Z5860 u124 124),Z2299,Z2299⟩,⟨(R u57 Z2950 57),Z7063,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z905,Z4402,Z905,Z905⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5428 u124 124),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2438,Z6178,Z2438,Z2438⟩,⟨(R Z3260 u128 128),Z7260,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3587,Z7694,(R u68 Z164 68)⟩,⟨(R u87 Z1160 87),(R (R Z4784 u14 14) u78 78),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u104 Z1951 104),(R Z5677 u124 124),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2698,Z6502,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z415 65),Z3793,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1330,Z1330⟩,⟨Z2155,(R Z5785 u106 106),Z2155,Z2155⟩,⟨(R u117 Z2833 117),Z6901,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4024 u14 14) u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1496,Z5171,Z1496,Z1496⟩,⟨Z2346,Z5966,Z2346,Z2346⟩,⟨(R u57 Z3010 57),Z7129,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z952,Z4552,Z952,Z952⟩,⟨Z1729,Z5481,Z1729,Z1729⟩,⟨(R u64 Z2470 64),Z6226,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3323,Z7343,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,Z7458,(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),Z4616,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,(R Z5507 u124 124),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6309,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3651,Z7774,(R u65 Z212 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R Z4806 u14 14) u78 78),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R u104 Z2012 104),Z5719,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u53 Z2735 53),Z6581,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3858,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1367,(R (R Z4883 u14 14) u78 78),Z1367,Z1367⟩,⟨Z2225,Z5813,Z2225,Z2225⟩,⟨(R u57 Z2917 57),Z6937,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4181,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1553,Z5369,Z1553,Z1553⟩,⟨(R (R Z2397 u78 78) u106 106),Z6050,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3076,Z7191,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3496,Z7522,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4688,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5559,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2608,Z6382,Z2608,Z2608⟩⟩,⟨⟨Z281,Z3719,Z281,Z281⟩,⟨(R u121 Z1265 121),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2076 104),(R Z5755 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2753,Z6674,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z554 4),Z3881,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,(R (R Z4899 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2264,Z5842,Z2264,Z2264⟩,⟨(R u121 Z2938 121),Z7028,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z859,Z4334,Z859,Z859⟩,⟨(R u96 Z1634 96),Z5402,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u15 Z2416 15),Z6126,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3205 u128 128),Z7239,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3566,Z7613,(R u4 Z151 4)⟩,⟨Z1114,(R (R Z4756 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u117 Z1900 117),(R Z5585 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2667,Z6454,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z372 68),Z3756,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,(R (R Z4851 u14 14) u78 78),Z1305,Z1305⟩,⟨(R u121 Z2123 121),(R Z5772 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2785 117),Z6829,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z3996 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1455,(R Z5138 u106 106),Z1455,Z1455⟩,⟨Z2318,Z5865,Z2318,Z2318⟩,⟨(R u57 Z2954 57),Z7086,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z914,Z4418,Z914,Z914⟩,⟨Z1680,Z5453,Z1680,Z1680⟩,⟨(R Z2449 u79 79),Z6190,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u64 Z3266 64),Z7273,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3594,Z7703,(R u68 Z168 68)⟩,⟨(R u87 Z1165 87),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u104 Z1962 104),Z5688,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2713 u124 124),Z6518,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3800,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1337,Z1337⟩,⟨Z2162,Z5789,Z2162,Z2162⟩,⟨(R u117 Z2843 117),Z6907,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4032 u14 14) u78 78),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1500,(R Z5184 u124 124),Z1500,Z1500⟩,⟨Z2350,Z5982,Z2350,Z2350⟩,⟨(R u57 Z3014 57),Z7140,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z967,(R Z4562 u106 106),Z967,Z967⟩,⟨(R Z1760 u106 106),Z5487,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2484,Z6246,Z2484,Z2484⟩,⟨Z3341,Z7351,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3428,Z7486,(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z4634,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,Z5531,Z1815,Z1815⟩,⟨Z2576,Z6322,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z219 65),Z3675,Z7788,(R u65 Z219 65)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R (R Z4810 u14 14) u78 78) u124 124),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u104 Z2058 104),Z5724,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2739 117),Z6590,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z517,Z3862,Z517,Z517⟩,⟨Z1375,(R (R Z4887 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2236,Z5819,Z2236,Z2236⟩,⟨(R u57 Z2926 57),Z6943,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4186,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u15 Z1572 15),(R Z5376 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2402,Z6062,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7197,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3505,Z7536,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1079,(R Z4700 u124 124),Z1079,Z1079⟩,⟨(R u68 Z1859 68),Z5565,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2623,Z6402,Z2623,Z2623⟩⟩,⟨⟨Z334,Z3725,Z334,Z334⟩,⟨(R u121 Z1274 121),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2080 104),(R Z5759 u106 106),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u53 Z2757 53),Z6694,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3885,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1418,(R (R Z4903 u14 14) u78 78),Z1418,Z1418⟩,⟨Z2275,(R Z5847 u124 124),Z2275,Z2275⟩,⟨(R u121 Z2942 121),Z7039,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z885,Z4354,Z885,Z885⟩,⟨(R u96 Z1640 96),Z5410,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u15 Z2420 15),Z6138,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3209,Z7248,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3575,Z7652,(R u4 Z155 4)⟩,⟨Z1119,(R (R Z4760 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u117 Z1911 117),(R Z5665 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2677,Z6478,Z2677,Z2677⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3778,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1316,(R (R Z4855 u14 14) u78 78),Z1316,Z1316⟩,⟨(R Z2131 u106 106),(R (R Z5776 u106 106) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2789 117),Z6852,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1471,(R Z5149 u106 106),Z1471,Z1471⟩,⟨Z2322,(R Z5870 u124 124),Z2322,Z2322⟩,⟨(R u121 Z2979 121),Z7107,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z938 u23 23),(R Z4504 u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u65 Z1700 65),(R Z5467 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2455,Z6202,Z2455,Z2455⟩,⟨(R u64 Z3272 64),Z7290,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3613,Z7727,(R u68 Z172 68)⟩,⟨(R u87 Z1175 87),(R (R Z4793 u14 14) u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1968,(R Z5695 u124 124),Z1968,Z1968⟩,⟨(R Z2717 u124 124),Z6537,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z431 65),Z3806,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R (R Z4871 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2198,Z5796,Z2198,Z2198⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6913,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1518,(R Z5191 u124 124),Z1518,Z1518⟩,⟨Z2356,Z5994,Z2356,Z2356⟩,⟨(R u121 Z3038 121),Z7150,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4574 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1764 u106 106),(R Z5491 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u104 Z2491 104),Z6258,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3355,Z7365,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z7389,(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z4588 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,Z5498,Z1788,Z1788⟩,⟨Z2507,Z6282,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z180 1),Z3637,Z7746,(R u1 Z180 1)⟩,⟨(R u87 Z1180 87),(R (R Z4798 u14 14) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2001 u40 40),(R Z5706 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2725 53),Z6550,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3833,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1352,(R (R Z4876 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2215,Z5802,Z2215,Z2215⟩,⟨(R u104 Z2891 104),Z6924,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4046 u14 14) u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1533,Z5333,Z1533,Z1533⟩,⟨(R Z2370 u14 14),Z6018,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R u64 Z3057 64),Z7178,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,Z7504,(R u65 Z31 65)⟩,⟨(R Z1044 u23 23),Z4648,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u4 Z1827 4),Z5540,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2599,Z6350,Z2599,Z2599⟩⟩,⟨⟨(R Z250 u14 14),Z3686,Z7812,(R Z250 u14 14)⟩,⟨(R u96 Z1226 96),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u104 Z2066 104),Z5738,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2744 117),Z6614,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3874,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1387,(R (R Z4892 u14 14) u78 78),Z1387,Z1387⟩,⟨Z2241,Z5830,Z2241,Z2241⟩,⟨(R u121 Z2931 121),Z6982,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4310,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1586 96),Z5386,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u15 Z2408 15),Z6086,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3158,Z7205,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3531,Z7576,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R Z4722 u124 124),Z1093,Z1093⟩,⟨Z1871,Z5571,Z1871,Z1871⟩,⟨Z2648,Z6418,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z346 4),Z3733,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1282,(R (R Z4844 u14 14) u78 78),Z1282,Z1282⟩,⟨(R u57 Z2089 57),(R Z5764 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2762 53),Z6721,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z3987 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1426 96),(R Z5099 u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2293 u124 124),Z5856,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z2947 57),Z7048,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z899,Z4386,Z899,Z899⟩,⟨(R u96 Z1653 96),(R Z5416 u124 124),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2432,Z6162,Z2432,Z2432⟩,⟨Z3256,Z7254,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3583,Z7688,(R u68 Z161 68)⟩,⟨Z1127,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1127,Z1127⟩,⟨(R Z1945 u40 40),(R Z5671 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2691,Z6497,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z396 1),Z3787,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1327,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1327,Z1327⟩,⟨Z2149,(R Z5782 u106 106),Z2149,Z2149⟩,⟨(R u53 Z2817 53),Z6886,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4021 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1481,Z5158,Z1481,Z1481⟩,⟨Z2342,Z5954,Z2342,Z2342⟩,⟨(R u57 Z3001 57),Z7123,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z945,Z4522,Z945,Z945⟩,⟨Z1720,(R Z5478 u124 124),Z1720,Z1720⟩,⟨(R u64 Z2464 64),Z6218,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3317,Z7315,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,Z7441,(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z4609 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,Z5504,Z1796,Z1796⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6298,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3644,Z7763,(R u65 Z206 65)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R (R Z4803 u14 14) u78 78) u106 106),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R u104 Z2008 104),(R (R Z5714 u106 106) u124 124),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2729 53),Z6561,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3840,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1359,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1359,Z1359⟩,⟨Z2222,Z5810,Z2222,Z2222⟩,⟨(R u104 Z2904 104),Z6934,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u15 Z722 15),Z4130,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1541 96),Z5355,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2388,Z6038,Z2388,Z2388⟩,⟨(R u64 Z3070 64),Z7184,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3491,Z7517,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z4680,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),Z5555,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2605,Z6366,Z2605,Z2605⟩⟩,⟨⟨(R Z276 u78 78),Z3713,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z4820 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2071 104),(R Z5750 u124 124),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2750 117),Z6638,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z546,Z3878,Z546,Z546⟩,⟨Z1391,(R (R Z4896 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2248,Z5838,Z2248,Z2248⟩,⟨(R u121 Z2935 121),Z7005,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4322,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u87 Z1594 87),Z5398,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2413,Z6110,Z2413,Z2413⟩,⟨Z3183,Z7228,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3550,Z7588,(R u4 Z145 4)⟩,⟨Z1105,(R (R Z4752 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u53 Z1887 53),Z5582,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2662,Z6442,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z366 68),Z3739,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R (R Z4848 u14 14) u78 78),Z1299,Z1299⟩,⟨(R u57 Z2100 57),(R Z5768 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2782 117),Z6776,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z3993 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,Z5114,Z1447,Z1447⟩,⟨Z2302,(R Z5861 u124 124),Z2302,Z2302⟩,⟨(R u57 Z2951 57),Z7065,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z908,Z4406,Z908,Z908⟩,⟨(R (R u96 Z1657 96) u128 128),Z5430,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2439,Z6182,Z2439,Z2439⟩,⟨(R Z3261 u128 128),Z7261,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3589,Z7695,(R u68 Z165 68)⟩,⟨(R u87 Z1161 87),(R (R Z4785 u14 14) u78 78),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u104 Z1952 104),Z5680,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2699,Z6506,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z418 65),Z3794,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1331,Z1331⟩,⟨Z2157,(R (R Z5786 u106 106) u124 124),Z2157,Z2157⟩,⟨(R u117 Z2834 117),Z6902,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4026 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1497,Z5176,Z1497,Z1497⟩,⟨Z2347,Z5970,Z2347,Z2347⟩,⟨(R u57 Z3011 57),Z7132,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u87 Z954 87),(R Z4554 u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1734,Z5484,Z1734,Z1734⟩,⟨(R u64 Z2473 64),Z6234,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3325,Z7348,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,Z7479,(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),Z4620,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,Z5508,Z1808,Z1808⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6310,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3652,Z7777,(R u65 Z213 65)⟩,⟨(R u87 Z1211 87),(R (R Z4807 u14 14) u78 78),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u104 Z2013 104),Z5720,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2736 53),Z6582,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3859,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1370,(R (R Z4884 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2230,(R Z5815 u124 124),Z2230,Z2230⟩,⟨(R u57 Z2918 57),Z6938,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z758,Z4182,Z758,Z758⟩,⟨(R u15 Z1565 15),(R Z5370 u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6054,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7192,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3498,Z7523,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z4692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),Z5562,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2611,Z6386,Z2611,Z2611⟩⟩,⟨⟨(R u87 Z317 87),Z3721,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u121 Z1268 121),(R (R Z4824 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2077 104),(R Z5756 u106 106),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u53 Z2754 53),Z6678,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3882,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1398,(R (R Z4900 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2267,Z5843,Z2267,Z2267⟩,⟨(R u121 Z2939 121),Z7031,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z864,Z4338,Z864,Z864⟩,⟨(R u96 Z1635 96),Z5404,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u15 Z2417 15),Z6129,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3206 u128 128),Z7241,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3568,Z7633,(R u4 Z152 4)⟩,⟨Z1115,(R (R Z4757 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u117 Z1903 117),Z5586,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2668,Z6462,Z2668,Z2668⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3763,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1310,(R (R Z4852 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u121 Z2125 121),(R Z5773 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2786 117),Z6830,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4002 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1458,(R Z5145 u124 124),Z1458,Z1458⟩,⟨Z2319,(R Z5866 u124 124),Z2319,Z2319⟩,⟨(R u57 Z2955 57),Z7087,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z915,Z4420,Z915,Z915⟩,⟨(R u65 Z1689 65),Z5457,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u79 79),Z6193,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u64 Z3267 64),Z7283,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3595,Z7707,(R u68 Z169 68)⟩,⟨(R u87 Z1169 87),(R (R Z4790 u14 14) u78 78),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u104 Z1963 104),Z5689,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2714 u124 124),Z6526,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3801,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R (R Z4868 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2189,(R Z5793 u124 124),Z2189,Z2189⟩,⟨(R u117 Z2844 117),Z6908,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4034 u14 14) u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1505,Z5186,Z1505,Z1505⟩,⟨Z2351,Z5986,Z2351,Z2351⟩,⟨(R u57 Z3015 57),Z7142,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z970,(R Z4568 u106 106),Z970,Z970⟩,⟨Z1761,Z5488,Z1761,Z1761⟩,⟨(R u104 Z2485 104),Z6250,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3351,Z7353,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3430,Z7490,(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z4636,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,Z5534,Z1816,Z1816⟩,⟨Z2581,Z6330,Z2581,Z2581⟩⟩,⟨⟨Z225,Z3677,Z7789,Z225⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z4811 u14 14) u78 78),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u104 Z2059 104),(R Z5729 u124 124),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u117 Z2740 117),Z6592,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z523,Z3864,Z523,Z523⟩,⟨Z1376,(R (R Z4888 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2237,Z5821,Z2237,Z2237⟩,⟨(R u57 Z2927 57),Z6944,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4258,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1580 96),(R Z5378 u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2403,Z6066,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7198,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3506,Z7541,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,Z4704,Z1082,Z1082⟩,⟨(R u68 Z1860 68),Z5567,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2634,Z6406,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z335 4),Z3726,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),(R (R Z4840 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2081 104),(R Z5760 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u53 Z2758 53),Z6702,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3886,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1419 u32 32),(R Z5078 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5848,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z2943 121),Z7040,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z887,(R Z4358 u124 124),Z887,Z887⟩,⟨(R u96 Z1643 96),Z5411,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u15 Z2421 15),Z6142,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3211,Z7249,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3577,Z7656,(R u4 Z156 4)⟩,⟨Z1123,(R (R Z4761 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u117 Z1914 117),(R Z5666 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2680,Z6482,Z2680,Z2680⟩⟩,⟨⟨Z387,Z3780,Z387,Z387⟩,⟨Z1317,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1317,Z1317⟩,⟨Z2138,(R Z5778 u106 106),Z2138,Z2138⟩,⟨Z2806,Z6853,Z2806,Z2806⟩⟩,⟨⟨Z618,(R (R (R Z4012 u14 14) u78 78) u106 106),Z618,Z618⟩,⟨Z1472,(R Z5150 u106 106),Z1472,Z1472⟩,⟨Z2325,Z5871,Z2325,Z2325⟩,⟨(R u121 Z2981 121),Z7108,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z940 u23 23),Z4509,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u65 Z1703 65),(R Z5468 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2457 64),Z6206,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨(R u64 Z3275 64),Z7298,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3620,Z7728,(R u68 Z173 68)⟩,⟨(R u87 Z1176 87),(R (R Z4794 u14 14) u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1975,Z5698,Z1975,Z1975⟩,⟨(R Z2718 u124 124),Z6538,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z436,Z3808,Z436,Z436⟩,⟨Z1346,(R (R Z4872 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2207,Z5797,Z2207,Z2207⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6914,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1522 u32 32),Z5192,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2359,Z5998,Z2359,Z2359⟩,⟨(R u121 Z3039 121),Z7164,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4575 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨Z2493,Z6260,Z2493,Z2493⟩,⟨Z3357,Z7366,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3378,Z7390,(R u1 Z13 1)⟩,⟨(R u4 Z989 4),Z4600,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,(R Z5500 u124 124),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6284,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3639,Z7759,(R u1 Z181 1)⟩,⟨(R u87 Z1181 87),(R (R Z4799 u14 14) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2003,(R Z5710 u106 106),Z2003,Z2003⟩,⟨(R u53 Z2726 53),Z6553,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z464,Z3835,Z464,Z464⟩,⟨Z1353,(R (R Z4877 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2217,(R Z5804 u124 124),Z2217,Z2217⟩,⟨(R u104 Z2895 104),Z6927,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4048 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1535,Z5336,Z1535,Z1535⟩,⟨Z2376,Z6022,Z2376,Z2376⟩,⟨(R u64 Z3058 64),Z7179,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3477,Z7510,(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4672,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1828 4),Z5541,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2600,Z6358,Z2600,Z2600⟩⟩,⟨⟨(R Z254 u14 14),Z3707,Z7813,(R Z254 u14 14)⟩,⟨(R u96 Z1228 96),(R (R Z4817 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u104 Z2067 104),Z5745,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u117 Z2745 117),Z6618,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z543,Z3875,Z543,Z543⟩,⟨Z1388,(R (R Z4893 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2242,Z5831,Z2242,Z2242⟩,⟨(R u121 Z2932 121),Z6989,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z828 1),Z4311,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5387 u124 124),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2409,Z6090,Z2409,Z2409⟩,⟨(R u64 Z3170 64),Z7212,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3546,Z7578,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R Z4726 u124 124),Z1098,Z1098⟩,⟨(R u53 Z1874 53),(R Z5574 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2649,Z6422,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z351 4),Z3735,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,(R (R Z4845 u14 14) u78 78),Z1288,Z1288⟩,⟨(R u57 Z2091 57),(R (R Z5765 u106 106) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2763 53),Z6754,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3988 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1431 96),Z5101,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5858,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z2948 57),Z7050,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z901,Z4390,Z901,Z901⟩,⟨(R (R u96 Z1654 96) u128 128),Z5417,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2433,Z6170,Z2433,Z2433⟩,⟨(R Z3258 u128 128),Z7255,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3585,Z7689,(R u68 Z162 68)⟩,⟨Z1128,(R (R Z4766 u14 14) u78 78),Z1128,Z1128⟩,⟨(R Z1948 u40 40),Z5673,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2692,Z6498,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z398 1),Z3789,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1328,Z1328⟩,⟨Z2151,(R (R Z5783 u106 106) u124 124),Z2151,Z2151⟩,⟨(R u53 Z2818 53),Z6890,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4022 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1487,Z5164,Z1487,Z1487⟩,⟨Z2344,Z5958,Z2344,Z2344⟩,⟨(R u57 Z3002 57),Z7126,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u87 Z948 87),Z4524,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1723,Z5479,Z1723,Z1723⟩,⟨(R u64 Z2466 64),Z6221,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3319,Z7338,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,Z7450,(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z4610 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,Z5505,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6302,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3647,Z7771,(R u65 Z207 65)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z4804 u14 14) u78 78),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u104 Z2009 104),(R Z5715 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2731 53),Z6562,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3841,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1363,(R (R Z4881 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2223,(R Z5811 u124 124),Z2223,Z2223⟩,⟨(R Z2907 u128 128),Z6935,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z723 15),Z4134,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1544,Z5359,Z1544,Z1544⟩,⟨(R Z2395 u106 106),Z6042,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u64 Z3071 64),Z7185,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3493,Z7518,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4682 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1839 u40 40),(R Z5556 u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2606,Z6370,Z2606,Z2606⟩⟩,⟨⟨Z277,Z3716,Z277,Z277⟩,⟨(R u57 Z1248 57),(R (R Z4821 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2072 104),(R Z5751 u124 124),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2751 117),Z6642,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3879,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1392,(R (R Z4897 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2254,Z5839,Z2254,Z2254⟩,⟨(R u121 Z2936 121),Z7006,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4326,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u87 Z1597 87),Z5399,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u15 Z2414 15),Z6114,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3203,Z7235,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3560,Z7600,(R u4 Z147 4)⟩,⟨Z1108,(R (R Z4753 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u53 Z1888 53),Z5583,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2665,Z6450,Z2665,Z2665⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3741,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1300,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1300,Z1300⟩,⟨(R u57 Z2102 57),(R Z5769 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2783 117),Z6781,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z3994 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1448,Z5136,Z1448,Z1448⟩,⟨Z2310,Z5862,Z2310,Z2310⟩,⟨(R u57 Z2952 57),Z7079,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z911,(R Z4410 u124 124),Z911,Z911⟩,⟨(R (R u96 Z1658 96) u128 128),Z5447,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2441,Z6186,Z2441,Z2441⟩,⟨Z3263,Z7262,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3591,Z7700,(R u68 Z166 68)⟩,⟨(R u87 Z1162 87),(R (R Z4787 u14 14) u78 78),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u104 Z1954 104),(R Z5684 u124 124),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2704,Z6513,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z421 65),Z3797,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),Z1335,Z1335⟩,⟨Z2160,(R (R Z5787 u106 106) u124 124),Z2160,Z2160⟩,⟨(R u117 Z2835 117),Z6905,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4028 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1498,Z5181,Z1498,Z1498⟩,⟨Z2348,Z5974,Z2348,Z2348⟩,⟨(R u57 Z3012 57),Z7133,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z958,(R Z4556 u106 106),Z958,Z958⟩,⟨Z1735,(R Z5485 u124 124),Z1735,Z1735⟩,⟨Z2481,Z6238,Z2481,Z2481⟩,⟨Z3331,Z7349,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z7480,(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z4622,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,Z5525,Z1813,Z1813⟩,⟨Z2560,Z6314,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z214 65),Z3671,Z7779,(R u65 Z214 65)⟩,⟨(R u87 Z1212 87),(R (R Z4808 u14 14) u78 78),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2021,(R Z5722 u124 124),Z2021,Z2021⟩,⟨(R u117 Z2737 117),Z6584,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z493,Z3860,Z493,Z493⟩,⟨Z1372,(R (R Z4885 u14 14) u78 78),Z1372,Z1372⟩,⟨Z2233,Z5817,Z2233,Z2233⟩,⟨(R u57 Z2920 57),Z6941,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4183,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1566,(R Z5374 u106 106),Z1566,Z1566⟩,⟨(R (R Z2400 u78 78) u106 106),Z6058,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7193,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3500,Z7528,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z4696,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),(R Z5563 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2613,Z6390,Z2613,Z2613⟩⟩,⟨⟨(R u87 Z323 87),Z3722,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u121 Z1270 121),(R (R Z4825 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2078 104),(R Z5757 u106 106),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u53 Z2755 53),Z6682,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3883,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1410,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1410,Z1410⟩,⟨Z2268,Z5845,Z2268,Z2268⟩,⟨(R u121 Z2940 121),Z7034,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z871,Z4346,Z871,Z871⟩,⟨(R u96 Z1637 96),Z5407,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2418,Z6130,Z2418,Z2418⟩,⟨(R Z3207 u128 128),Z7244,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3570,Z7640,(R u4 Z153 4)⟩,⟨Z1116,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1116,Z1116⟩,⟨(R u117 Z1905 117),(R Z5663 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2669,Z6466,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z377 68),Z3775,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1311,(R (R Z4853 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u121 Z2126 121),(R Z5774 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2787 117),Z6836,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z595,(R (R Z4004 u14 14) u78 78),Z595,Z595⟩,⟨Z1469,Z5146,Z1469,Z1469⟩,⟨Z2320,(R Z5867 u124 124),Z2320,Z2320⟩,⟨(R u57 Z2956 57),Z7096,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z916,Z4480,Z916,Z916⟩,⟨(R u65 Z1692 65),Z5462,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u79 79),Z6194,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R u64 Z3269 64),Z7284,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3596,Z7708,(R u68 Z170 68)⟩,⟨(R u87 Z1172 87),(R (R Z4791 u14 14) u78 78),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u104 Z1965 104),Z5691,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2715,Z6533,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z428 65),Z3803,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R (R Z4869 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2194,Z5794,Z2194,Z2194⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6909,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4036 u14 14) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1507,Z5188,Z1507,Z1507⟩,⟨Z2353,Z5989,Z2353,Z2353⟩,⟨(R u121 Z3036 121),Z7143,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4572 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1762 u106 106),Z5489,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2487,Z6253,Z2487,Z2487⟩,⟨Z3352,Z7359,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3469,Z7493,(R u65 Z28 65)⟩,⟨Z1023,(R Z4638 u124 124),Z1023,Z1023⟩,⟨Z1817,Z5535,Z1817,Z1817⟩,⟨Z2582,Z6334,Z2582,Z2582⟩⟩,⟨⟨Z228,Z3682,Z7791,Z228⟩,⟨Z1221,(R (R Z4812 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u104 Z2061 104),Z5730,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2741 117),Z6594,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,⟨Z1377,(R (R Z4889 u14 14) u78 78),Z1377,Z1377⟩,⟨Z2238,Z5822,Z2238,Z2238⟩,⟨(R u57 Z2928 57),Z6948,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z811,(R Z4275 u106 106),Z811,Z811⟩,⟨(R u96 (R u87 Z1581 87) 96),(R (R Z5379 u106 106) u124 124),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2404,Z6070,Z2404,Z2404⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7199,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3524,Z7542,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,Z4706,Z1087,Z1087⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5568,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2635,Z6409,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z339 4),Z3727,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),(R (R Z4841 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2082 104),(R Z5761 u106 106),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u53 Z2759 53),Z6716,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z3978 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1420 u32 32),Z5080,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2290 u106 106),Z5849,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2944 121),Z7042,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z888,Z4362,Z888,Z888⟩,⟨(R u96 Z1644 96),Z5413,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2428,Z6150,Z2428,Z2428⟩,⟨(R u64 Z3221 64),Z7250,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3579,Z7657,(R u4 Z157 4)⟩,⟨Z1124,(R (R Z4762 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u117 Z1917 117),(R Z5667 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2681,Z6486,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z389 1),Z3782,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1319,(R (R Z4857 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2140,(R Z5779 u106 106),Z2140,Z2140⟩,⟨(R u53 Z2807 53),Z6875,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z619,(R (R Z4014 u14 14) u78 78),Z619,Z619⟩,⟨Z1473,(R Z5153 u106 106),Z1473,Z1473⟩,⟨Z2328,(R Z5872 u124 124),Z2328,Z2328⟩,⟨(R (R Z2998 u106 106) u124 124),Z7118,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z941,Z4511,Z941,Z941⟩,⟨Z1706,(R Z5469 u106 106),Z1706,Z1706⟩,⟨Z2458,Z6213,Z2458,Z2458⟩,⟨(R u64 Z3276 64),Z7299,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3621,Z7738,(R u68 Z174 68)⟩,⟨(R u87 Z1177 87),(R (R Z4795 u14 14) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1977,(R Z5699 u124 124),Z1977,Z1977⟩,⟨(R u53 Z2722 53),Z6541,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z440,Z3823,Z440,Z440⟩,⟨Z1347,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1347,Z1347⟩,⟨Z2210,Z5798,Z2210,Z2210⟩,⟨Z2859,Z6915,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1527 96),(R Z5317 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2360,Z6002,Z2360,Z2360⟩,⟨(R u121 Z3040 121),Z7165,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4578 u106 106) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1768,Z5493,Z1768,Z1768⟩,⟨(R u104 Z2495 104),Z6262,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3359,Z7367,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33631 ok33631)
