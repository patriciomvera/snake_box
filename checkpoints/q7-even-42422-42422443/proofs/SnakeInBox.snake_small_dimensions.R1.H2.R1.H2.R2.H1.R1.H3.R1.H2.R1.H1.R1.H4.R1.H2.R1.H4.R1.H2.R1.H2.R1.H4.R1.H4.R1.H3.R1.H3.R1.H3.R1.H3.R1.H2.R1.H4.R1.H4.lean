import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s38125 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1148555360443678910) (lf 6936651393026784149524) (lf 155653)) (node (lf 15369281699) (lf 112159246417996) (lf 747687701855387684) (lf 15369281699)) (node (lf 5973352521) (lf 9298122885732774887482) (lf 5973352521) (lf 5973352521)) (node (lf 69825364418639) (lf 1130517866417356832) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1253521) (lf 3359035) (lf 8117504222524730900500) (lf 1253521)) (node (lf 103915728511117) (lf 1026938369496236037) (lf 8117540273311982485564) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 1144027563506171982) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 128108474179749) (lf 1044959923018727518) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812127763) (lf 3424615) (lf 8191237156723686408214) (lf 1812127763)) (node (lf 12617924772) (lf 7600878308063751618604) (lf 12617924772) (lf 12617924772)) (node (lf 14430134467) (lf 8855446081551400173658) (lf 14430134467) (lf 14430134467)) (node (lf 2056363) (lf 8560009903114404757516) (lf 2056363) (lf 2056363))) (node (node (lf 4093861909) (lf 1135001673023848492) (lf 8560226083593100328986) (lf 4093861909)) (node (lf 12819325111) (lf 8855355989767643299894) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 1022431474152505358) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974931) (lf 6125012664882062114830) (lf 974931) (lf 974931)))) (node (node (node (lf 1335431) (lf 3211529) (lf 7969687075554907602964) (lf 1335431)) (node (lf 15503646887) (lf 1135019265344110668) (lf 8117504232420335550502) (lf 15503646887)) (node (lf 13893214411) (lf 8855473085556978401338) (lf 13893214411) (lf 13893214411)) (node (lf 1144037465621479638) (lf 1130506872374657072) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 11476787339) (lf 3260743) (lf 7969687076654419230742) (lf 11476787339)) (node (lf 11879637135) (lf 1035947767908483077) (lf 8191291225207982391364) (lf 11879637135)) (node (lf 122609439662223) (lf 9371954909019137376334) (lf 122609439662223) (lf 122609439662223)) (node (lf 9076870068535266394278) (lf 6493920523659648335884) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1237015) (lf 3506547) (lf 7010483408616565243930) (lf 1237015)) (node (lf 135802505322663) (lf 8265060173910305767468) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 9298194964217533874272) (lf 1761367) (lf 1761367)) (node (lf 16175177933) (lf 855760899175546892) (lf 16175177933) (lf 16175177933))) (node (node (lf 10478164982626674442252) (lf 1026920777309929477) (lf 7010510433512864399392) (lf 10478164982626674442252)) (node (lf 12752126112) (lf 8412679167994082541622) (lf 12752126112) (lf 12752126112)) (node (lf 1810525) (lf 1130524462681915412) (lf 1810525) (lf 1810525)) (node (lf 8389566549) (lf 7231844330904412749838) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1613957) (lf 3490077) (lf 738671706507608084) (lf 1613957)) (node (lf 11879653541) (lf 1080977169327194190) (lf 8191210149419573297200) (lf 11879653541)) (node (lf 100344237589254090412032012) (lf 1035940071327039564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6510223393) (lf 1022438074309378108) (lf 6510223393) (lf 6510223393))) (node (node (lf 918828891648401540) (lf 3342673) (lf 8117306065240637866006) (lf 918828891648401540)) (node (lf 1450033) (lf 1135030260326170720) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1008926169741606996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15638257865) (lf 6936651388628737638412) (lf 15638257865) (lf 15638257865))) (node (node (lf 5972893719) (lf 3473791) (lf 6936768489915630878746) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 8412679162496524402732) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881943) (lf 1022399588180606988) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194343) (lf 8191237151226128269324) (lf 16175194343) (lf 16175194343))) (node (node (lf 4228079639) (lf 927843786745823290) (lf 990879885126205472) (lf 4228079639)) (node (lf 918844288368394372) (lf 9298185933928534933558) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389402717) (lf 999881587292880918) (lf 8389402717) (lf 8389402717)) (node (lf 16577781975) (lf 8117360104038119899150) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598021) (lf 3457325) (lf 7010609506107596963860) (lf 598021)) (node (lf 33538393350181) (lf 125353386082388) (lf 999903577189630008) (lf 33538393350181)) (node (lf 130306960629957) (lf 9371954907919625748556) (lf 130306960629957) (lf 130306960629957)) (node (lf 1013431976446263456) (lf 1022431477910601798) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 3288604689) (lf 3391835) (lf 990874387568066582) (lf 3288604689)) (node (lf 16174686377) (lf 1080990363466727526) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353741) (lf 8265123247394833252438) (lf 132506252353741) (lf 132506252353741)) (node (lf 811083) (lf 7674539165976971395084) (lf 811083) (lf 811083))) (node (node (lf 745499) (lf 963864887183458348) (lf 8560136011600552755226) (lf 745499)) (node (lf 8389107757) (lf 9298194935630231552044) (lf 8389107757) (lf 8389107757)) (node (lf 48934106603593) (lf 1130524462145044492) (lf 48934106603593) (lf 48934106603593)) (node (lf 7583965233) (lf 8191020979543525720078) (lf 7583965233) (lf 7583965233))) (node (node (lf 15100813465) (lf 1035930177802911802) (lf 7969876233336327274528) (lf 15100813465)) (node (lf 127007486173379) (lf 8412643141396086767674) (lf 127007486173379) (lf 127007486173379)) (node (lf 53332690034775) (lf 1022438072027676698) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056411) (lf 7674728318260832927758) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 286731) (lf 8523849841) (lf 7969669061156398088212) (lf 286731)) (node (lf 8412490009117514285188) (lf 981896877879017548) (lf 8117504231320823922724) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 8855419042361449857082) (lf 14027399367) (lf 14027399367)) (node (lf 123710025195735) (lf 999887084851019808) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1646745) (lf 3506491) (lf 8191327227616722354196) (lf 1646745)) (node (lf 130303739076749) (lf 1035945571099918422) (lf 7674737351848366751806) (lf 130303739076749)) (node (lf 122609573945547) (lf 8486466157483194499150) (lf 122609573945547) (lf 122609573945547)) (node (lf 1062975421309026468) (lf 5903597691702104670220) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14161191059) (lf 3211625) (lf 8117504223624242528278) (lf 14161191059)) (node (lf 12617810068) (lf 8412535047308448284716) (lf 12617810068) (lf 12617810068)) (node (lf 981902380672499858) (lf 9371972930014716657754) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584194661) (lf 7010510422517748121612) (lf 7584194661) (lf 7584194661))) (node (node (lf 6241624091) (lf 1144008871808172039) (lf 8560280126788628873242) (lf 6241624091)) (node (lf 17114325175) (lf 8265069186607118663734) (lf 17114325175) (lf 17114325175)) (node (lf 122610379350227) (lf 1022439170734014478) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056439) (lf 7010456380421731205134) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597579) (lf 3326217) (lf 6125039689778361270292) (lf 1597579)) (node (lf 3288670247) (lf 113258623828046) (lf 990888681219227696) (lf 3288670247)) (node (lf 13893198019) (lf 9372026955618059157562) (lf 13893198019) (lf 13893198019)) (node (lf 1843297) (lf 1022438073504071728) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3440973) (lf 6125039690877872898070) (lf 7453250302387237781643)) (node (lf 11476983951) (lf 1135026961791287386) (lf 8117540278809540624454) (lf 11476983951)) (node (lf 8191291231262545068174) (lf 9371972923417646891086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1908841) (lf 7231790286609372577804) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 3219847) (lf 7969714100451206758426) (lf 118207768879251)) (node (lf 1107989974220161174) (lf 9371864818334892130348) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232641470535) (lf 9372081019704308629600) (lf 52232641470535) (lf 52232641470535)) (node (lf 15906676909) (lf 999876089398886412) (lf 15906676909) (lf 15906676909))) (node (node (lf 10478164998020239884300) (lf 1080963975053443126) (lf 7010555469509138186272) (lf 10478164998020239884300)) (node (lf 5033746499) (lf 9371909859828724056118) (lf 5033746499) (lf 5033746499)) (node (lf 6510321755) (lf 1022401787874983958) (lf 6510321755) (lf 6510321755)) (node (lf 8523800663) (lf 8117288046444081840142) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 581639) (lf 3490079) (lf 792714902036152340) (lf 581639)) (node (lf 3020251171) (lf 1144027563506122757) (lf 8560172052492199690288) (lf 3020251171)) (node (lf 100344827939109294114897932) (lf 8265105227498765598796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 123710025212065) (lf 1022431477373730878) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9731956875) (lf 3473749) (lf 8117315072439892623382) (lf 9731956875)) (node (lf 1450157) (lf 1035953265466703877) (lf 1450157) (lf 1450157)) (node (lf 101553901350691461164236816) (lf 1144034160575987796) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132506789388457) (lf 7674521151578461880332) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3825475609) (lf 112159246352389) (lf 8191147086930162090010) (lf 3825475609)) (node (lf 103916399648923) (lf 8412697176895033917484) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976631447) (lf 1130491476795719692) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114718439) (lf 8117504218126684389388) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375858203) (lf 963872583764852794) (lf 7969840204539308245024) (lf 6375858203)) (node (lf 1026932878649892996) (lf 9371981917422762115126) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8389369933) (lf 1130491477735243802) (lf 8389369933) (lf 8389369933)) (node (lf 16510681304) (lf 999877188910514190) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 598041) (lf 3211569) (lf 8191201126827155750932) (lf 598041)) (node (lf 90673421184014633310388236) (lf 131950321729620) (lf 972891874627551288) (lf 90673421184014633310388236)) (node (lf 8117504253868195217548) (lf 9298194953222417596492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1876195) (lf 1130525565549002822) (lf 1876195) (lf 1876195))) (node (node (lf 10805715087) (lf 3539291) (lf 7674692293861860409366) (lf 10805715087)) (node (lf 1499315) (lf 1144040757645852677) (lf 1499315) (lf 1499315)) (node (lf 132506252353681) (lf 8412724221582542372950) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958125) (lf 8559982881516640485388) (lf 1958125) (lf 1958125))) (node (node (lf 120409073868939) (lf 1008900880973791237) (lf 7969849208440028119066) (lf 120409073868939)) (node (lf 12685107373) (lf 8043618185729653817398) (lf 12685107373) (lf 12685107373)) (node (lf 12691792317210304249880) (lf 1022399588314824718) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 132507057856689) (lf 6493929531958414721038) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422871587) (lf 1080966174076698682) (lf 8117459193125526880288) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 9371873833230728282170) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332690001999) (lf 1044959918455324698) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389566525) (lf 8191246159524894654478) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 548899) (lf 211114554949728) (lf 5903651739295679725588) (lf 548899)) (node (lf 10847144904496058220550) (lf 1026932871938015237) (lf 6936768496512700645414) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 8486511182484352008250) (lf 14564270277) (lf 14564270277)) (node (lf 140202833862871) (lf 1022424878559035428) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1006739467) (lf 3178821) (lf 6125012669280108625942) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 1135024762768031830) (lf 8117540274411494113342) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 8265123242996786741326) (lf 114912858267791) (lf 114912858267791)) (node (lf 108203214782563847118798886) (lf 7305550241306580729868) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013756563) (lf 3506539) (lf 8191327228716233981974) (lf 12013756563)) (node (lf 34638441930791) (lf 9371765739143089799212) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972254741) (lf 9298239996915272777818) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389501029) (lf 6936768482219049484300) (lf 8389501029) (lf 8389501029))) (node (node (lf 4093911053) (lf 100061195714565) (lf 738678303577374752) (lf 4093911053)) (node (lf 17114325175) (lf 9371873831031705026614) (lf 17114325175) (lf 17114325175)) (node (lf 121510733373595) (lf 1130488178797658132) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056419) (lf 7969687072256372719630) (lf 2056419) (lf 2056419)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 7010483405318030360596) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 981897974504865797) (lf 7231970450385677025328) (lf 3825541157)) (node (lf 14698504331) (lf 8486430127586663841868) (lf 14698504331) (lf 14698504331)) (node (lf 6510338081) (lf 1044959919931719728) (lf 6510338081) (lf 6510338081))) (node (node (lf 5167751181) (lf 3359055) (lf 7010483406417541988374) (lf 5167751181)) (node (lf 16040386703) (lf 1026943869269082208) (lf 8191327260602071187536) (lf 16040386703)) (node (lf 8781650092016033906830) (lf 9372026966613175435342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13282160193960348811304) (lf 8117234002149041668108) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 963853893275631750) (lf 3441021) (lf 738675005042491418) (lf 963853893275631750)) (node (lf 1405154423445192728) (lf 981879282807242796) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 103367511405016791359471638) (lf 9372026978707803340900) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9298240007367613317292) (lf 8117414146134136815628) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6375612443) (lf 1135007170581987382) (lf 8117360113933724549152) (lf 6375612443)) (node (lf 13624729795) (lf 9298140897932261146678) (lf 13624729795) (lf 13624729795)) (node (lf 68725718605901) (lf 1022413882503069718) (lf 68725718605901) (lf 68725718605901)) (node (lf 7986667575) (lf 8191093037137563779086) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1630343) (lf 3260709) (lf 8117360107336654782484) (lf 1630343)) (node (lf 12550774955) (lf 119852807913477) (lf 8117504237917893689392) (lf 12550774955)) (node (lf 121509793849541) (lf 9371909871923351961676) (lf 121509793849541) (lf 121509793849541)) (node (lf 123709890961617) (lf 1044959920871243838) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1187857) (lf 3424599) (lf 7674638250666331865110) (lf 1187857)) (node (lf 1450129) (lf 1080989263820882020) (lf 1450129) (lf 1450129)) (node (lf 114912858316945) (lf 1135030259721961556) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175145129) (lf 8559964867118130970636) (lf 16175145129) (lf 16175145129))) (node (node (lf 10805780631) (lf 819749699107340332) (lf 936833390257569818) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 8855446056262632734764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061571270) (lf 124803965452300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089199) (lf 8191327223218675843084) (lf 2089199) (lf 2089199))) (node (node (lf 6375858191) (lf 981886982408585274) (lf 7231979448788838760480) (lf 6375858191)) (node (lf 56630687948871) (lf 918836584202731578) (lf 56630687948871) (lf 56630687948871)) (node (lf 139103322218701) (lf 124804904976410) (lf 139103322218701) (lf 139103322218701)) (node (lf 1900760) (lf 8191201123528620867598) (lf 1900760) (lf 1900760)))) (node (node (node (lf 1187975) (lf 3326257) (lf 8117423157731438084116) (lf 1187975)) (node (lf 103915728511147) (lf 138547525812308) (lf 999920069864292408) (lf 103915728511147)) (node (lf 8707854109071898083468) (lf 9372081008709192351820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1876069) (lf 1022439175163199568) (lf 1876069) (lf 1876069))) (node (node (lf 11879456909) (lf 3375461) (lf 7231979443291280621590) (lf 11879456909)) (node (lf 12550856883) (lf 1135039056553410672) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906966672) (lf 8486529212276024311894) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1941675) (lf 6936696424625011425292) (lf 1941675) (lf 1941675))) (node (node (lf 119859250946186) (lf 1026915281966759980) (lf 7674728324857902694426) (lf 119859250946186)) (node (lf 2072765) (lf 8855274924974350483510) (lf 2072765) (lf 2072765)) (node (lf 14564384969) (lf 1022405085873045518) (lf 14564384969) (lf 14564384969)) (node (lf 1085498367919587504) (lf 7231799294908138962958) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013854883) (lf 1135009369739460666) (lf 8117504229121800667168) (lf 12013854883)) (node (lf 1646665) (lf 1035930175722389562) (lf 1646665) (lf 1646665)) (node (lf 6510338127) (lf 124805307629600) (lf 6510338127) (lf 6510338127)) (node (lf 139105000063164) (lf 8117540248023215046670) (lf 139105000063164) (lf 139105000063164))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 6936669407425293664276) (lf 1335429)) (node (lf 15503532199) (lf 1080976069681348684) (lf 936839987327336486) (lf 15503532199)) (node (lf 15638143177) (lf 8486529196882861523002) (lf 15638143177) (lf 15638143177)) (node (lf 140202699612367) (lf 1022431475763118118) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 10403029131) (lf 3342661) (lf 7010456384819777716246) (lf 10403029131)) (node (lf 11879669927) (lf 1008926172358901850) (lf 8117459212916736180292) (lf 11879669927)) (node (lf 122609439695047) (lf 8412724217184495861838) (lf 122609439695047) (lf 122609439695047)) (node (lf 135805324288167) (lf 5682263784414951669772) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5704458261) (lf 3359091) (lf 6125039693076896153626) (lf 5704458261)) (node (lf 30239992635415) (lf 8486340038001930223660) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 8855464099248444571744) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389500973) (lf 8117360102938608271372) (lf 8389500973) (lf 8389500973))) (node (node (lf 6241296397) (lf 963870384875814966) (lf 7969732118148251156512) (lf 6241296397)) (node (lf 12685025441) (lf 1080963973643927606) (lf 12685025441) (lf 12685025441)) (node (lf 9224371956933029675162) (lf 1022424877485293588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1859763) (lf 6493974567954688507918) (lf 1859763) (lf 1859763)))) (node (node (node (lf 565253) (lf 3326231) (lf 7969714097152671875092) (lf 565253)) (node (lf 7046897705) (lf 1026933973664432206) (lf 8117414165925346115632) (lf 7046897705)) (node (lf 59929625501773) (lf 963882476215369804) (lf 59929625501773) (lf 59929625501773)) (node (lf 6510321697) (lf 124809334456376) (lf 6510321697) (lf 6510321697))) (node (node (lf 774698310208405636) (lf 3211601) (lf 7969714098252183502870) (lf 774698310208405636)) (node (lf 1071953479747289230) (lf 1080987063388209157) (lf 8191345279398627213400) (lf 1071953479747289230)) (node (lf 62127843434573) (lf 1026938369496236116) (lf 62127843434573) (lf 62127843434573)) (node (lf 128108608659625) (lf 5903633720499123699724) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1253401) (lf 3359103) (lf 747682204297248794) (lf 1253401)) (node (lf 34638576115739) (lf 1135001672419541036) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441748167) (lf 9372081023002843512934) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584211023) (lf 8117423153333391573004) (lf 7584211023) (lf 7584211023))) (node (node (lf 4228128783) (lf 1144014369970962486) (lf 855771894291824672) (lf 4228128783)) (node (lf 55531042086981) (lf 9298167919530025418806) (lf 55531042086981) (lf 55531042086981)) (node (lf 68725987057749) (lf 1022425977131155478) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023607) (lf 8191102044336818536462) (lf 2023607) (lf 2023607)))) (node (node (node (lf 598023) (lf 3260711) (lf 855765297222058004) (lf 598023)) (node (lf 1400971) (lf 123154228576340) (lf 8560289146082511536176) (lf 1400971)) (node (lf 114912724033677) (lf 8412724216084984234060) (lf 114912724033677) (lf 114912724033677)) (node (lf 1013431976714764496) (lf 1022435875822960708) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5435957263) (lf 3227993) (lf 846759197344727062) (lf 5435957263)) (node (lf 132503030833321) (lf 1144039658134208517) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085573265) (lf 1135033558256894036) (lf 123709085573265) (lf 123709085573265)) (node (lf 892971) (lf 693631312187310092) (lf 892971) (lf 892971))) (node (node (lf 14563942553) (lf 918828890909671468) (lf 7674692296060883664922) (lf 14563942553)) (node (lf 1548349) (lf 8855464070661142249516) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061472918) (lf 1022425976460066828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7584194609) (lf 5903624714399380570126) (lf 7584194609) (lf 7584194609))) (node (node (lf 1318945) (lf 1026922976333217797) (lf 8117423164328507850784) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 8855355991966666555450) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1135030266232520908) (lf 1130507970409906202) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007707) (lf 7969849201842958352398) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187973) (lf 3211577) (lf 8191237155624174780436) (lf 1187973)) (node (lf 103915460059277) (lf 981902372551442437) (lf 7969885255928744820796) (lf 103915460059277)) (node (lf 52232238784527) (lf 1026933971449708622) (lf 52232238784527) (lf 52232238784527)) (node (lf 107598382910851810972958756) (lf 1044959922616074328) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 14027202705) (lf 3506533) (lf 8117423158830949711894) (lf 14027202705)) (node (lf 12550824083) (lf 1144052852273938437) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 9372026971011221946454) (lf 5839167571) (lf 5839167571)) (node (lf 1958059) (lf 7674566187574735667212) (lf 1958059) (lf 1958059))) (node (node (lf 2214813709) (lf 1035922481221517356) (lf 8191246166121964421146) (lf 2214813709)) (node (lf 4228341815) (lf 7896125297933001785398) (lf 4228341815) (lf 4228341815)) (node (lf 1008925627905540248) (lf 1022413881966198798) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1085497268139327664) (lf 8117243010447808053262) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88255274378863047984037892) (lf 927853678659469317) (lf 8191327234213792120864) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 8265105217603160948794) (lf 7047028807) (lf 7047028807)) (node (lf 6376087639) (lf 1130507970812559392) (lf 6376087639) (lf 6376087639)) (node (lf 8523604031) (lf 5682272796012252938260) (lf 8523604031) (lf 8523604031)))))) (node (node (node (node (node (lf 286725) (lf 1148555360443547838) (lf 7010438369321756573716) (lf 286725)) (node (lf 11611218085) (lf 963882476215304197) (lf 6936768495413189017636) (lf 11611218085)) (node (lf 7047094345) (lf 9371909862027747311674) (lf 7047094345) (lf 7047094345)) (node (lf 6376054863) (lf 1022435873407041568) (lf 6376054863) (lf 6376054863))) (node (node (lf 1384593) (lf 3391803) (lf 8191291198819703324692) (lf 1384593)) (node (lf 130304812916909) (lf 1026938371710943318) (lf 8191327249606954909756) (lf 130304812916909)) (node (lf 100949364644900102929432590) (lf 8043744299713359953998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497435301) (lf 5460875833932270125068) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10134659219) (lf 3457383) (lf 8117459187627968741398) (lf 10134659219)) (node (lf 12617924756) (lf 819749695819005996) (lf 12617924756) (lf 12617924756)) (node (lf 14430134419) (lf 9298167939321234718810) (lf 14430134419) (lf 14430134419)) (node (lf 1663147) (lf 7231862344203410636812) (lf 1663147) (lf 1663147))) (node (node (lf 6241345557) (lf 1135001673158066220) (lf 8117540254620284813338) (lf 6241345557)) (node (lf 1564859) (lf 9298077847537477845046) (lf 1564859) (lf 1564859)) (node (lf 104576584825608357357895706) (lf 1022435872199081998) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974899) (lf 6493947546356924235790) (lf 974899) (lf 974899)))) (node (node (node (lf 1597575) (lf 3227913) (lf 8117261028144852451348) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1144026463994478597) (lf 8191291208715307974694) (lf 8486322021408760414342)) (node (lf 13758980291) (lf 9298194943326812946490) (lf 13758980291) (lf 13758980291)) (node (lf 1144037465621479630) (lf 1022424879364341808) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 13624270987) (lf 3293511) (lf 8117261029244364079126) (lf 13624270987)) (node (lf 12819243151) (lf 1080983764853276677) (lf 8191345268403510935620) (lf 12819243151)) (node (lf 131405532684431) (lf 8486529207877977800782) (lf 131405532684431) (lf 131405532684431)) (node (lf 8781695141208057757862) (lf 666609714423037964) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5838675991) (lf 3252619) (lf 7231844337501482516506) (lf 5838675991)) (node (lf 135802505322647) (lf 8412634126500250615852) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775721031) (lf 9371981940512506298464) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175177901) (lf 936825693676175372) (lf 16175177901) (lf 16175177901))) (node (node (lf 10478164998020239933460) (lf 1026920779524898870) (lf 8117315077937450762272) (lf 10478164998020239933460)) (node (lf 12617908384) (lf 8486466144289054965814) (lf 12617908384) (lf 12617908384)) (node (lf 53332555817045) (lf 1022439171136667668) (lf 53332555817045) (lf 53332555817045)) (node (lf 7852564565) (lf 7305631307199385174030) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 122887) (lf 3522845) (lf 747678905762365460) (lf 122887)) (node (lf 15637749925) (lf 1135020364117164037) (lf 7305793455477668479024) (lf 15637749925)) (node (lf 100344827885064449117683724) (lf 1080976068271833164) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 106389051217826615441096736) (lf 1130524465366270012) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 1171471) (lf 3375445) (lf 8191093041535610290198) (lf 1171471)) (node (lf 1369121227708629008) (lf 1135030260460388448) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 101553901283135817486237712) (lf 1026940568519524436) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15638257833) (lf 7010438364923710062604) (lf 15638257833) (lf 15638257833))) (node (node (lf 2214797333) (lf 3506559) (lf 7010555466210603302938) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 8855401020266358947884) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804250415303) (lf 1022401787203895308) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114734831) (lf 8117459182130410602508) (lf 17114734831) (lf 17114734831))) (node (node (lf 6375563287) (lf 927843786880041018) (lf 999887084515164192) (lf 6375563287)) (node (lf 8412634141899923931268) (lf 9371972910223507357750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68725718556749) (lf 1022439171270885398) (lf 68725718556749) (lf 68725718556749)) (node (lf 16577781943) (lf 8191147080333092323342) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 204817) (lf 3506477) (lf 7674692292762348781588) (lf 204817)) (node (lf 26941055082509) (lf 126450682986501) (lf 891820483057057848) (lf 26941055082509)) (node (lf 121509793800333) (lf 9298185946023162839116) (lf 121509793800333) (lf 121509793800333)) (node (lf 1013430876934635680) (lf 1022435875957178438) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 5436088337) (lf 3440987) (lf 999881586957025302) (lf 5436088337)) (node (lf 16174686353) (lf 1135033558256893957) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556881) (lf 8855419057754612645974) (lf 123709085556881) (lf 123709085556881)) (node (lf 811051) (lf 7969687071156861091852) (lf 811051) (lf 811051))) (node (node (lf 6107389979) (lf 963864887317676076) (lf 7231979445490303877146) (lf 6107389979)) (node (lf 1548475) (lf 9298239971626505338924) (lf 1548475) (lf 1548475)) (node (lf 48934106603545) (lf 1022439170599796748) (lf 48934106603545) (lf 48934106603545)) (node (lf 132507192074449) (lf 5682272792713718054926) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15100813457) (lf 1035930175722176519) (lf 8117450185926272122912) (lf 15100813457)) (node (lf 127008023044291) (lf 8486430117691059191866) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690034767) (lf 1130524463084568602) (lf 53332690034767) (lf 53332690034767)) (node (lf 2056379) (lf 8117450176030667472910) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 548875) (lf 8523849825) (lf 8117243013746342936596) (lf 548875)) (node (lf 1368103) (lf 981896878013235276) (lf 8191291207615796346916) (lf 1368103)) (node (lf 14564270279) (lf 9298140900131284402234) (lf 14564270279) (lf 14564270279)) (node (lf 123710025195727) (lf 1022439171941974048) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1646761) (lf 3522875) (lf 8191345242015231868948) (lf 1646761)) (node (lf 130304812884109) (lf 1080981565829988357) (lf 8191246185913173721150) (lf 130304812884109)) (node (lf 114912858300559) (lf 8855401038958056620110) (lf 114912858300559) (lf 114912858300559)) (node (lf 1892455) (lf 6493893502061884063756) (lf 1892455) (lf 1892455))) (node (node (lf 10403111059) (lf 3309929) (lf 8191291199919214952470) (lf 10403111059)) (node (lf 1499191) (lf 8486322023603420708908) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 8855473103149164445786) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389533805) (lf 7969741114352389636108) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214764557) (lf 1144008872412823596) (lf 8560289133987883630618) (lf 2214764557)) (node (lf 2089151) (lf 8412643139197063512118) (lf 2089151) (lf 2089151)) (node (lf 122610379350219) (lf 1130525561790906382) (lf 122610379350219) (lf 122610379350219)) (node (lf 2023651) (lf 7231817309306648477710) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335443) (lf 3195149) (lf 6493974571253223391252) (lf 1335443)) (node (lf 3825541159) (lf 113258758045774) (lf 999895880608186416) (lf 3825541159)) (node (lf 14698537163) (lf 9372080998813587701818) (lf 14698537163) (lf 14698537163)) (node (lf 6510338141) (lf 1130524464560963632) (lf 6510338141) (lf 6510338141))) (node (node (lf 1155085) (lf 3457357) (lf 6493974572352735019030) (lf 1155085)) (node (lf 12819193999) (lf 1135026961925505114) (lf 8191327255104513048646) (lf 12819193999)) (node (lf 8781587041621250719886) (lf 9298194954321929224270) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129454243941) (lf 7305577262904345001996) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 118209782161559) (lf 3375485) (lf 8117288053041151606810) (lf 118209782161559)) (node (lf 1107986125593821334) (lf 8412643133699505373228) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232641372183) (lf 9298194966416557129828) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980484301) (lf 7010609501709550452748) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214813719) (lf 1080963973643681799) (lf 7305703374689027883040) (lf 2214813719)) (node (lf 13356277955) (lf 8265123229802647207990) (lf 13356277955) (lf 13356277955)) (node (lf 51133398294605) (lf 1130488178931875862) (lf 51133398294605) (lf 51133398294605)) (node (lf 8523800631) (lf 8191075022739054264334) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1171591) (lf 3522847) (lf 6936768486617095995412) (lf 1171591)) (node (lf 3959791659) (lf 1144027564110495822) (lf 8191246178216592326704) (lf 3959791659)) (node (lf 114912724082885) (lf 8486466156383682871372) (lf 114912724082885) (lf 114912724082885)) (node (lf 123710025179345) (lf 1130524465500487742) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13892722831) (lf 3490133) (lf 8191102048734865047574) (lf 13892722831)) (node (lf 11879686289) (lf 1035953267547095140) (lf 11879686289) (lf 11879686289)) (node (lf 114912858317001) (lf 1026943867054456916) (lf 114912858317001) (lf 114912858317001)) (node (lf 15638241481) (lf 7969669056758351577100) (lf 15638241481) (lf 15638241481))) (node (node (lf 5972959257) (lf 9060384773) (lf 8560081968405024210970) (lf 5972959257)) (node (lf 103916399583387) (lf 9298140892434703007788) (lf 103916399583387) (lf 103916399583387)) (node (lf 118211661586583) (lf 1022407284762116108) (lf 118211661586583) (lf 118211661586583)) (node (lf 16040911055) (lf 8191291194421656813580) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228046863) (lf 963872583899070522) (lf 8117414157129253093408) (lf 4228046863)) (node (lf 1630279) (lf 9298239977124063477814) (lf 1630279) (lf 1630279)) (node (lf 123709890977997) (lf 1022407285701640218) (lf 123709890977997) (lf 123709890977997)) (node (lf 2015464) (lf 7010609502809062080526) (lf 2015464) (lf 2015464)))) (node (node (node (lf 598057) (lf 3244337) (lf 8560136008302017871892) (lf 598057)) (node (lf 90673421238059478307651596) (lf 131950455947348) (lf 990906273405468728) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 9371981929517390020684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1892579) (lf 1022435876628267088) (lf 1892579) (lf 1892579))) (node (node (lf 11879456911) (lf 3318163) (lf 7969840199041750106134) (lf 11879456911)) (node (lf 1532083) (lf 1144040758250029158) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906966728) (lf 8855446079352376918102) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1941731) (lf 6125039685380314759180) (lf 1941731) (lf 1941731))) (node (node (lf 102264984453258) (lf 1008900883457245228) (lf 8117423161029972967450) (lf 102264984453258)) (node (lf 16980091067) (lf 8264979114614571089974) (lf 16980091067) (lf 16980091067)) (node (lf 123709622509769) (lf 1130485979371716622) (lf 123709622509769) (lf 123709622509769)) (node (lf 132507057660081) (lf 675618013189423118) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11208532131) (lf 1080966174210916410) (lf 8191246169420499304480) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 981886979388637242) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69825498701911) (lf 1022407286104293408) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389369917) (lf 8560181040999756775438) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 6125012668180596998164) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1026932874152804428) (lf 8117360117232259432486) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 8855446063959214129210) (lf 15638012101) (lf 15638012101)) (node (lf 140202833862863) (lf 1022431475628900388) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1812062219) (lf 3195205) (lf 6493947550754970746902) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 1135024762902249558) (lf 8191327250706466537534) (lf 8707709976289488486540)) (node (lf 131406606508239) (lf 8855419053356566134862) (lf 131406606508239) (lf 131406606508239)) (node (lf 108203214782563297027211302) (lf 7674485122781442850828) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14161240211) (lf 3539307) (lf 8191345243114743496726) (lf 14161240211)) (node (lf 34638441930775) (lf 8043618180232095678508) (lf 34638441930775) (lf 34638441930775)) (node (lf 51132995510293) (lf 9372026973210245202010) (lf 51132995510293) (lf 51132995510293)) (node (lf 7315693645) (lf 7010555458514021908492) (lf 7315693645) (lf 7315693645))) (node (node (lf 6241394701) (lf 100064484294710) (lf 7010501426313609642016) (lf 6241394701)) (node (lf 12819341489) (lf 981884780365381686) (lf 12819341489) (lf 12819341489)) (node (lf 122610245066907) (lf 1022405086275698708) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056403) (lf 8117261024846317568014) (lf 2056403) (lf 2056403)))) (node (node (node (lf 106501) (lf 3162391) (lf 7231844334202947633172) (lf 106501)) (node (lf 7046766629) (lf 981897977524863054) (lf 7305757426680649449520) (lf 7046766629)) (node (lf 1679437) (lf 8855365009061525962828) (lf 1679437) (lf 1679437)) (node (lf 53332555800657) (lf 124807186710584) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 81000834017446539126980612) (lf 3440975) (lf 7231844335302459260950) (lf 81000834017446539126980612)) (node (lf 16040583311) (lf 1026943869403299936) (lf 8191345275000580702288) (lf 16040583311)) (node (lf 1712209) (lf 9372081009808703979598) (lf 1712209) (lf 1712209)) (node (lf 13282160193960214593576) (lf 8191020978444014092300) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7896026202252887867526) (lf 3473789) (lf 7010501423015074758682) (lf 7896026202252887867526)) (node (lf 1405154423445192728) (lf 1008900880974118956) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 103367511432038939215052822) (lf 9372081021903331885156) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1957999) (lf 8191201122429109239820) (lf 1957999) (lf 1957999))) (node (node (lf 2214780943) (lf 1135007170716205110) (lf 8191147090228696973344) (lf 2214780943)) (node (lf 14161600707) (lf 9371927874227233570870) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 1022420479572934678) (lf 6241869901) (lf 6241869901)) (node (lf 2089207) (lf 747675607227482126) (lf 2089207) (lf 2089207)))) (node (node (node (lf 139271) (lf 3309861) (lf 8191147083631627206676) (lf 139271)) (node (lf 11611234443) (lf 119855693643860) (lf 8191291214212866113584) (lf 11611234443)) (node (lf 121509793849485) (lf 8265123241897275113548) (lf 121509793849485) (lf 121509793849485)) (node (lf 123709890961569) (lf 891820485003231300) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1140973581) (lf 3473751) (lf 8117360108436166410262) (lf 1140973581)) (node (lf 1974449) (lf 1135032458745249797) (lf 1974449) (lf 1974449)) (node (lf 123709085573321) (lf 1144037459110920276) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855486620552901755048) (lf 5903651734897633214476) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14563877015) (lf 819749693805658119) (lf 990876586591322138) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 9298167914032467279916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191327264458147414166) (lf 1022420478901846028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1958095) (lf 8191345237617185357836) (lf 1958095) (lf 1958095))) (node (node (lf 10551960982613844508694) (lf 1008908577555300357) (lf 7305766425083811184672) (lf 10551960982613844508694)) (node (lf 98530627489893313900199942) (lf 7896125300132025040954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135030266232520908) (lf 1022420479841370138) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056315) (lf 7231979438893234110478) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1253511) (lf 3408183) (lf 8191210134026410508308) (lf 1253511)) (node (lf 97318390292621) (lf 139646433132549) (lf 8117423179721670639676) (lf 97318390292621)) (node (lf 1695823) (lf 963883575726997582) (lf 1695823) (lf 1695823)) (node (lf 57731139018789) (lf 1044959922079203408) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940557) (lf 3391845) (lf 7305766419586253045782) (lf 14026940557)) (node (lf 12282388643) (lf 1144046255204073477) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609906933904) (lf 9371972927815693402198) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1958115) (lf 7010483400919983849484) (lf 1958115) (lf 1958115))) (node (node (lf 981886983751221386) (lf 1026915279751708679) (lf 8117450182627737239578) (lf 981886983751221386)) (node (lf 16980091053) (lf 9297996782744185028662) (lf 16980091053) (lf 16980091053)) (node (lf 14564384921) (lf 1130491476929937422) (lf 14564384921) (lf 14564384921)) (node (lf 8892402629997261095088) (lf 7305586271203111387150) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351717) (lf 1144016568389681157) (lf 8191291205416773091360) (lf 1351717)) (node (lf 4899528773) (lf 1080966172667183162) (lf 4899528773) (lf 4899528773)) (node (lf 8523620447) (lf 1022420480244023328) (lf 8523620447) (lf 8523620447)) (node (lf 139104999932092) (lf 8191327224318187470862) (lf 139104999932092) (lf 139104999932092))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 7010456383720266088468) (lf 1597573)) (node (lf 127005875314855) (lf 1080976069815566412) (lf 990883183661088806) (lf 127005875314855)) (node (lf 5302231115) (lf 8855464078357723643962) (lf 5302231115) (lf 5302231115)) (node (lf 140202699579599) (lf 1022435873809694758) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 11476770955) (lf 3162439) (lf 7231817313704694988822) (lf 11476770955)) (node (lf 12819243179) (lf 1026940568519524357) (lf 8191246189211708604484) (lf 12819243179)) (node (lf 113813078204559) (lf 8486511193479468286030) (lf 113813078204559) (lf 113813078204559)) (node (lf 128108608413863) (lf 5903624713299868942348) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182981044251920580612) (lf 3391859) (lf 6493974574551758274586) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 8855274919476792344620) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974708232082422267924) (lf 9298185957018279116896) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7315497005) (lf 8191147079233580695564) (lf 7315497005) (lf 7315497005))) (node (node (lf 6241624085) (lf 981884783251111990) (lf 8117306070738196004896) (lf 6241624085)) (node (lf 12752224432) (lf 1135007169977679926) (lf 12752224432) (lf 12752224432)) (node (lf 9224371956933029609626) (lf 1130511268542185492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1728691) (lf 720654009463209998) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1155205) (lf 3375389) (lf 8117288049742616723476) (lf 1155205)) (node (lf 11342766245) (lf 1035941170838618117) (lf 8191201142220318539824) (lf 11342766245)) (node (lf 51132727140365) (lf 981896874993287244) (lf 51132727140365) (lf 51132727140365)) (node (lf 6510288977) (lf 138003473989688) (lf 6510288977) (lf 6510288977))) (node (node (lf 918813498284261508) (lf 3244369) (lf 8117288050842128351254) (lf 918813498284261508)) (node (lf 1071961176731369614) (lf 1080987064797626464) (lf 8560289170271767347292) (lf 1071961176731369614)) (node (lf 62128917192783) (lf 1080981565829988436) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175145191) (lf 6124994649384040972300) (lf 16175145191) (lf 16175145191))) (node (node (lf 1677910037) (lf 3383707) (lf 7010510430214329516058) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 1144008871808499756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748119) (lf 9372081028500401651824) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523735143) (lf 8191210129628363997196) (lf 8523735143) (lf 8523735143))) (node (node (lf 6375612431) (lf 918836583665713157) (lf 891800691847659552) (lf 6375612431)) (node (lf 97926090784102505085681668) (lf 9371954895824997842998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321749) (lf 1022431474689376278) (lf 6510321749) (lf 6510321749)) (node (lf 17114783975) (lf 6936768483318561112078) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 139269) (lf 3309863) (lf 972858889278521364) (lf 139269)) (node (lf 12550758563) (lf 123154362794068) (lf 990895278289027128) (lf 12550758563)) (node (lf 130306960662733) (lf 8486511192379956658252) (lf 130306960662733) (lf 130306960662733)) (node (lf 8302034753247350751392) (lf 1022438074846249028) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 2214731789) (lf 3277145) (lf 855766396733685782) (lf 2214731789)) (node (lf 11879686289) (lf 1144039658604183652) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595473) (lf 1135039055815114836) (lf 132505178595473) (lf 132505178595473)) (node (lf 909411) (lf 6936669403027247153164) (lf 909411) (lf 909411))) (node (node (lf 972865490711134356) (lf 927836090298646572) (lf 7969840201240773361690) (lf 972865490711134356)) (node (lf 4094124077) (lf 9298185928430976794668) (lf 4094124077) (lf 4094124077)) (node (lf 9076798001593970114710) (lf 1022431474018287628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7584161873) (lf 7010429358823966933006) (lf 7584161873) (lf 7584161873))) (node (node (lf 270361) (lf 1026922978548154426) (lf 8191210140623480274976) (lf 270361)) (node (lf 98531217821735768159698950) (lf 9298077849736501100602) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 138553297944780) (lf 1022424877887946778) (lf 138553297944780) (lf 138553297944780)) (node (lf 1007675) (lf 8117423154432903200782) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253509) (lf 3227961) (lf 8117459186528457113620) (lf 1253509)) (node (lf 103915728511141) (lf 981902375571374166) (lf 8117459208518689669180) (lf 103915728511141)) (node (lf 52232104534087) (lf 1035941170838667342) (lf 52232104534087) (lf 52232104534087)) (node (lf 107598678076771388835266596) (lf 1022439175968505948) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7674638256168252850316) (lf 3539301) (lf 8191210135125922136086) (lf 7674638256168252850316)) (node (lf 12685041829) (lf 1144052852743716988) (lf 12685041829) (lf 12685041829)) (node (lf 6107603027) (lf 9372081014206750490710) (lf 6107603027) (lf 6107603027)) (node (lf 1859787) (lf 7969714092754625363980) (lf 1859787) (lf 1859787))) (node (node (lf 4093911067) (lf 1080958476085460997) (lf 7969930273233320935450) (lf 4093911067)) (node (lf 69823216705591) (lf 8265060179407863906358) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794139) (lf 124804099670030) (lf 1794139) (lf 1794139)) (node (lf 974965) (lf 8191029986742780477454) (lf 974965) (lf 974965))) (node (node (lf 10773348921001831055364) (lf 927853682484691020) (lf 8191345248612301635616) (lf 10773348921001831055364)) (node (lf 5436416069) (lf 8412679170193105797178) (lf 5436416069) (lf 5436416069)) (node (lf 69825364451407) (lf 1022424878290599968) (lf 69825364451407) (lf 69825364451407)) (node (lf 115457101795695841518534718) (lf 5903633724897170210836) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 548869) (lf 1148555359906676926) (lf 7305586274501646270484) (lf 548869)) (node (lf 15369314469) (lf 963882479503720524) (lf 7305703376888051138596) (lf 15369314469)) (node (lf 7047159881) (lf 8265123232001670463546) (lf 7047159881) (lf 7047159881)) (node (lf 8523604055) (lf 1022438072430329888) (lf 8523604055) (lf 8523604055))) (node (node (lf 1646737) (lf 3440955) (lf 8560226080294565445652) (lf 1646737)) (node (lf 130304007577741) (lf 1026938371845161046) (lf 8191345264005464424508) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 8265105228598277226574) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1062977070778040516) (lf 5534662810227242549260) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10403094675) (lf 3506535) (lf 8191246163922941165590) (lf 10403094675)) (node (lf 11946721428) (lf 7896026213243641315372) (lf 11946721428) (lf 11946721428)) (node (lf 14698569923) (lf 9371954915616207143002) (lf 14698569923) (lf 14698569923)) (node (lf 9224444023323630321834) (lf 7969732107153134878732) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 4093861901) (lf 1144008871808172037) (lf 8191327230915257237530) (lf 4093861901)) (node (lf 17114325179) (lf 9371864823832450269238) (lf 17114325179) (lf 17114325179)) (node (lf 104576584816600607743361050) (lf 1022438071222370318) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 679987) (lf 693632411698937870) (lf 679987) (lf 679987)))) (node (node (node (lf 1204363) (lf 3260681) (lf 8191048004439824875540) (lf 1204363)) (node (lf 1384489) (lf 1144026464598868044) (lf 8191345251910836518950) (lf 1384489)) (node (lf 14698520779) (lf 9371981919621785370682) (lf 14698520779) (lf 14698520779)) (node (lf 1144037465621446862) (lf 1022431476434206768) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 11476885643) (lf 3342663) (lf 8191048005539336503318) (lf 11476885643)) (node (lf 16040583345) (lf 1080983766262743130) (lf 8117504250012521594950) (lf 16040583345)) (node (lf 131406606491791) (lf 8855464089352839921742) (lf 131406606491791) (lf 131406606491791)) (node (lf 9076843046387410583718) (lf 6936642381429482881036) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5838921751) (lf 3449251) (lf 7305631313796454940698) (lf 5838921751)) (node (lf 855784546461073558) (lf 8855355984270085161004) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232775720983) (lf 9298240000213807661152) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980484325) (lf 972854491232010252) (lf 16980484325) (lf 16980484325))) (node (node (lf 10478164998020239933452) (lf 1035927976698888197) (lf 792721499105919008) (lf 10478164998020239933452)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 53332555817037) (lf 1130525562193559572) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023543) (lf 7674566188674247294990) (lf 2023543) (lf 2023543)))) (node (node (node (lf 188423) (lf 3408159) (lf 7010510426915794632724) (lf 188423)) (node (lf 15637815465) (lf 1135020364721520718) (lf 7674728336952530599984) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 1135019264605585484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 123710025212121) (lf 1130525564877914172) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 5301739535) (lf 3391829) (lf 747680005273993238) (lf 5301739535)) (node (lf 1369155862660448272) (lf 1144037459110920197) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 101553901350691461298487312) (lf 1080983764853276756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175145189) (lf 7231799293808627335180) (lf 16175145189) (lf 16175145189))) (node (node (lf 3825410069) (lf 3539327) (lf 7674638252865355120666) (lf 3825410069)) (node (lf 105016045559979) (lf 9298122878036193493036) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311441649815) (lf 1130488178260787212) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194319) (lf 8191246158425383026700) (lf 16175194319) (lf 16175194319))) (node (node (lf 4228079631) (lf 102263507550266) (lf 7010609512704666730528) (lf 4228079631)) (node (lf 1026930679425286276) (lf 8855473083357955145782) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6241820749) (lf 1130525562327777302) (lf 6241820749) (lf 6241820749)) (node (lf 16577650871) (lf 855761998687174670) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 335889) (lf 3522861) (lf 7969840197942238478356) (lf 335889)) (node (lf 33538393350157) (lf 126452897726548) (lf 999906875724562488) (lf 33538393350157)) (node (lf 130306960629901) (lf 9371972922318135263308) (lf 130306960629901) (lf 130306960629901)) (node (lf 827491) (lf 1022438074980466758) (lf 827491) (lf 827491))) (node (node (lf 5436219409) (lf 3473755) (lf 7010609507207108591638) (lf 5436219409)) (node (lf 1466419) (lf 1135033558861054054) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 9298140915524447191126) (lf 132505178579089) (lf 132505178579089)) (node (lf 614443) (lf 8117261023746805940236) (lf 614443) (lf 614443))) (node (node (lf 6107389979) (lf 981879282806915077) (lf 7305766421785276301338) (lf 6107389979)) (node (lf 12685107373) (lf 9372026947921477763116) (lf 12685107373) (lf 12685107373)) (node (lf 103971162662587912732344344) (lf 1130525561656688652) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 132507191877809) (lf 5903633721598635327502) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 123156108083344) (lf 1035930177937129530) (lf 8191237162221244547104) (lf 123156108083344)) (node (lf 127008023109831) (lf 8855364999165921312826) (lf 127008023109831) (lf 127008023109831)) (node (lf 69825498701915) (lf 1022439171539320858) (lf 69825498701915) (lf 69825498701915)) (node (lf 2072701) (lf 8560172033800502018062) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286739) (lf 8523751521) (lf 8191029990041315360788) (lf 286739)) (node (lf 56628540137507) (lf 1008918473160097797) (lf 8191345250811324891172) (lf 56628540137507)) (node (lf 15638012103) (lf 9371927876426256826426) (lf 15638012103) (lf 15638012103)) (node (lf 140202833862875) (lf 1130525562998865952) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 7379454317793767374980) (lf 3350935) (lf 5903651740395191353366) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 1080981567373705302) (lf 8117504245614475083838) (lf 6936768500368374268044)) (node (lf 122609573945543) (lf 9298122896727891165262) (lf 122609573945543) (lf 122609573945543)) (node (lf 57731273252903) (lf 639588116658765836) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013723795) (lf 3342697) (lf 8560226081394077073430) (lf 12013723795)) (node (lf 31339772796967) (lf 8855256905078282829868) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076869) (lf 9298194960918998990938) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584194637) (lf 8117315066942334484492) (lf 7584194637) (lf 7584194637))) (node (node (lf 4093911061) (lf 918834384642424837) (lf 6125057710773940551712) (lf 4093911061)) (node (lf 12819325111) (lf 8855364996966898057270) (lf 12819325111) (lf 12819325111)) (node (lf 122610379350171) (lf 1044959917650018318) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023635) (lf 7305604285601620901902) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597587) (lf 3162383) (lf 720657307998093332) (lf 1597587)) (node (lf 7046766631) (lf 963883575726948357) (lf 1044931877552980016) (lf 7046766631)) (node (lf 13893197963) (lf 7896134317226884448332) (lf 13893197963) (lf 13893197963)) (node (lf 6510338137) (lf 1022439173015715888) (lf 6510338137) (lf 6510338137))) (node (node (lf 3020038157) (lf 3490125) (lf 720658407509721110) (lf 3020038157)) (node (lf 12819161231) (lf 1144034160575987717) (lf 8191345269503022563398) (lf 12819161231)) (node (lf 8781650092566125297806) (lf 9371981930616901648462) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 57731273498665) (lf 7674512144379207122956) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 118209782145171) (lf 3391869) (lf 8191075029336124031002) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 9298086849239174463532) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038939215151174) (lf 9371981942711529554020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980484269) (lf 7674692288364302270476) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214813711) (lf 1080963975187660854) (lf 7674638256163890004000) (lf 2214813711)) (node (lf 13624713411) (lf 8412697182392592056374) (lf 13624713411) (lf 13624713411)) (node (lf 68725718605909) (lf 1022405086409916438) (lf 68725718605909) (lf 68725718605909)) (node (lf 7986798679) (lf 8560009904213916385294) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1237127) (lf 3178789) (lf 7010555462912068419604) (lf 1237127)) (node (lf 1417387) (lf 117653516222469) (lf 8560181059691454447664) (lf 1417387)) (node (lf 121510062301387) (lf 8855401037858544992332) (lf 121510062301387) (lf 121510062301387)) (node (lf 123710025179297) (lf 1022439173955239998) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 13892706443) (lf 3359063) (lf 6936768487716607623190) (lf 13892706443)) (node (lf 16174686381) (lf 1035953267681312868) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573325) (lf 1035951066443415636) (lf 123709085573325) (lf 123709085573325)) (node (lf 15638241449) (lf 8117243009348296425484) (lf 15638241449) (lf 15638241449))) (node (node (lf 5973155865) (lf 138547525812229) (lf 846761396367982618) (lf 5973155865)) (node (lf 105015911211163) (lf 9371927868729675431980) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976533143) (lf 1022408384273760268) (lf 122609976533143) (lf 122609976533143)) (node (lf 1958119) (lf 8560226075896518934540) (lf 1958119) (lf 1958119))) (node (node (lf 6375530511) (lf 981886979388424197) (lf 8191201133424225517600) (lf 6375530511)) (node (lf 47834058006599) (lf 9372026953419035902006) (lf 47834058006599) (lf 47834058006599)) (node (lf 139103322218715) (lf 1022408385213284378) (lf 139103322218715) (lf 139103322218715)) (node (lf 2015448) (lf 7674692289463813898254) (lf 2015448) (lf 2015448)))) (node (node (node (lf 79791760605869320014184452) (lf 3260721) (lf 7674701299961603538964) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 138546787287045) (lf 999913472794427448) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 9298239989218691383372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859779) (lf 1022438075651555408) (lf 1859779) (lf 1859779))) (node (node (lf 14026940559) (lf 3473761) (lf 8117414151631694954518) (lf 14026940559)) (node (lf 1466531) (lf 1135039055815114757) (lf 1466531) (lf 1466531)) (node (lf 8265082710607389065360) (lf 9298167937122211463254) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056429) (lf 6493974566855176880140) (lf 2056429) (lf 2056429))) (node (node (lf 119857170497674) (lf 1008900883591462956) (lf 8191210137324945391642) (lf 119857170497674)) (node (lf 139100906021037) (lf 8412553067204515938358) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272279) (lf 1022401787338113038) (lf 15101272279) (lf 15101272279)) (node (lf 132506789224625) (lf 6936651389728249266190) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476967587) (lf 1135009369000722437) (lf 8560181050895361425440) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 1008908577555513402) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338135) (lf 1022408385615937568) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 8117504219226196017166) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 6493947549655459119124) (lf 1138821)) (node (lf 10847144912192706764806) (lf 1035940071326973957) (lf 8191147093527231856678) (lf 10847144912192706764806)) (node (lf 14564335817) (lf 9298167921729048674362) (lf 14564335817) (lf 14564335817)) (node (lf 122610245099727) (lf 1022420480646676518) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5033287691) (lf 3260741) (lf 693636809745448982) (lf 5033287691)) (node (lf 8707709974640019669132) (lf 1144031961552699397) (lf 8191345265104976052286) (lf 8707709974640019669132)) (node (lf 122609573945487) (lf 9298140911126400680014) (lf 122609573945487) (lf 122609573945487)) (node (lf 131407277777095) (lf 8117206980551277395980) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 8560289131788860375062) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 8264979109117012951084) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 9372081016405773746266) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7315693613) (lf 7231916387398939181068) (lf 7315693613) (lf 7315693613))) (node (node (lf 6241624097) (lf 100064618512438) (lf 7305649331493499338784) (lf 6241624097)) (node (lf 12819341473) (lf 1008906378532257846) (lf 12819341473) (lf 12819341473)) (node (lf 122610245001371) (lf 1022413882368851988) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056371) (lf 8191048001141289992206) (lf 2056371) (lf 2056371)))) (node (node (node (lf 172037) (lf 3277079) (lf 7305631310497920057364) (lf 172037)) (node (lf 3825606697) (lf 1008919575289135182) (lf 7674692308155511570480) (lf 3825606697)) (node (lf 51132727140421) (lf 9298086866831360507980) (lf 51132727140421) (lf 51132727140421)) (node (lf 6510321753) (lf 124807723647032) (lf 6510321753) (lf 6510321753))) (node (node (lf 112711552835723) (lf 3457359) (lf 7305631311597431685142) (lf 112711552835723)) (node (lf 855780697633505422) (lf 1035951066443415557) (lf 8560280156475442823248) (lf 855780697633505422)) (node (lf 44535523156041) (lf 981902372551442516) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789404901) (lf 8559955859918876213260) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 963870386017198214) (lf 3506557) (lf 8117306067439661121562) (lf 963870386017198214)) (node (lf 171527639466008) (lf 1026915279752036396) (lf 171527639466008) (lf 171527639466008)) (node (lf 103367511432038389123694614) (lf 9298240003512342544486) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584211047) (lf 7674701295563557027852) (lf 7584211047) (lf 7584211047))) (node (node (lf 4228128791) (lf 1144014369366392837) (lf 8560081971703559094304) (lf 4228128791)) (node (lf 8338874188302428700867) (lf 8412724203990356328502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389369947) (lf 1130507970141470742) (lf 8389369947) (lf 8389369947)) (node (lf 2023655) (lf 6936723447322287325198) (lf 2023655) (lf 2023655)))) (node (node (node (lf 204807) (lf 3162407) (lf 8560081965106489327636) (lf 204807)) (node (lf 1400995) (lf 119855827861588) (lf 8191345257408394657840) (lf 1400995)) (node (lf 121510062301381) (lf 9298140910026889052236) (lf 121510062301381) (lf 121510062301381)) (node (lf 123709890896033) (lf 1022425980218163268) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 2214731791) (lf 3490135) (lf 8191147084731138834454) (lf 2214731791)) (node (lf 16174686353) (lf 1135032459349426276) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595529) (lf 1135032458745249876) (lf 132505178595529) (lf 132505178595529)) (node (lf 893027) (lf 6125012663782550487052) (lf 893027) (lf 893027))) (node (node (lf 10805780629) (lf 837764097616855084) (lf 999883785980280858) (lf 10805780629)) (node (lf 9224218816401005428890) (lf 9371954890327439704108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076798002144061571222) (lf 1022421578413490188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1974385) (lf 5534689832924518449166) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613844508686) (lf 1008908580038639674) (lf 7674701306558673305632) (lf 10551960982613844508686)) (node (lf 98531217785703672605851654) (lf 8265060181606887161914) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123160135155916) (lf 1130506870898262042) (lf 123160135155916) (lf 123160135155916)) (node (lf 1024123) (lf 7305766415188206534670) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384583) (lf 3424567) (lf 7674728321559367811092) (lf 1384583)) (node (lf 103915460059301) (lf 139646903238740) (lf 8191210156016643063868) (lf 103915460059301)) (node (lf 52232238784583) (lf 981897974504915022) (lf 52232238784583) (lf 52232238784583)) (node (lf 107598678076773038304280644) (lf 1022438076188426328) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11879587985) (lf 3424613) (lf 7674701301061115166742) (lf 11879587985)) (node (lf 12282388627) (lf 1144046255204073479) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609772716176) (lf 9298194958719975735382) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056431) (lf 7231844329804901122060) (lf 2056431) (lf 2056431))) (node (node (lf 981886983751221386) (lf 1026915282100977708) (lf 8191237158922709663770) (lf 981886983751221386)) (node (lf 16980091053) (lf 9371783759039157452854) (lf 16980091053) (lf 16980091053)) (node (lf 15101272265) (lf 1022407284896333838) (lf 15101272265) (lf 15101272265)) (node (lf 1085498367919390896) (lf 7674521152677973508110) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 55528357437477) (lf 1144016568860000314) (lf 8560226086891635212320) (lf 55528357437477)) (node (lf 5436416071) (lf 1135009369000935482) (lf 5436416071) (lf 5436416071)) (node (lf 52232909938767) (lf 1130506871300915232) (lf 52232909938767) (lf 52232909938767)) (node (lf 1139548160517701820) (lf 8191345238716696985614) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 7305604288900155785236) (lf 1138823)) (node (lf 12282290339) (lf 1135019264605519877) (lf 1044926379994841126) (lf 12282290339)) (node (lf 6107537483) (lf 9298185936127558189114) (lf 6107537483) (lf 6107537483)) (node (lf 9371954918371161194702) (lf 1130525563401519142) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 13624254603) (lf 3211591) (lf 7305604289999667413014) (lf 13624254603)) (node (lf 11879669903) (lf 1026940570734198874) (lf 7969930296323065118788) (lf 11879669903)) (node (lf 122609439694991) (lf 8855446074954330406990) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10268876947) (lf 3424627) (lf 720660606532976666) (lf 10268876947)) (node (lf 93696104730988573316399126) (lf 9371783753541599313964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 9371972933313251541088) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175177957) (lf 8560081960708442816524) (lf 16175177957) (lf 16175177957))) (node (node (lf 6241624077) (lf 1008906381015384118) (lf 6494001599448057430048) (lf 6241624077)) (node (lf 12752224416) (lf 1144014369366638646) (lf 12752224416) (lf 12752224416)) (node (lf 9224362949183415074970) (lf 1022431474555158548) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1126035161941164210) (lf 6936696425724523053070) (lf 1126035161941164210) (lf 1126035161941164210)))) (node (node (node (lf 1220741) (lf 3440925) (lf 8191075026037589147668) (lf 1220741)) (node (lf 11879653543) (lf 1080977167783411717) (lf 8560136023695180660784) (lf 11879653543)) (node (lf 51132458639373) (lf 1008918473160163404) (lf 51132458639373) (lf 51132458639373)) (node (lf 53332287299617) (lf 138003608223800) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046280383705464964) (lf 3260753) (lf 8191075027137100775446) (lf 7527046280383705464964)) (node (lf 1071961176731336846) (lf 1080987064931844192) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192781) (lf 1135024762163740756) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789404873) (lf 6493929530858903093260) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214797335) (lf 3408255) (lf 8117315074638915878938) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 8043744281021662281772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110881991) (lf 1022395190134030348) (lf 122610110881991) (lf 122610110881991)) (node (lf 7449927759) (lf 7305793435686459179020) (lf 7449927759) (lf 7449927759))) (node (node (lf 6375858209) (lf 918836587491065914) (lf 936836688792453152) (lf 6375858209)) (node (lf 97926681079912863791333380) (lf 8486529194683838267446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68725987057741) (lf 1022435872735952918) (lf 68725987057741) (lf 68725987057741)) (node (lf 17114783959) (lf 7010555459613533536270) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 204805) (lf 3375405) (lf 990873288056438804) (lf 204805)) (node (lf 12550758539) (lf 125351037140997) (lf 999902477677985848) (lf 12550758539)) (node (lf 121510062301325) (lf 8855446073854818779212) (lf 121510062301325) (lf 121510062301325)) (node (lf 1013431976714764448) (lf 1022439174357893188) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 3288473613) (lf 3293529) (lf 891795194289520662) (lf 3288473613)) (node (lf 16174686381) (lf 1144039658738401380) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 1144046255204073556) (lf 123709085556937) (lf 123709085556937)) (node (lf 909387) (lf 7010456379322219577356) (lf 909387) (lf 909387))) (node (node (lf 1269787) (lf 94563637493765) (lf 8117414153830718210074) (lf 1269787)) (node (lf 68723570860077) (lf 9371972904725949218860) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777753) (lf 1022435872064864268) (lf 1777753) (lf 1777753)) (node (lf 7584161841) (lf 7674512145478718750734) (lf 7584161841) (lf 7584161841))) (node (node (lf 270353) (lf 1026922978682372154) (lf 8560145022098342395936) (lf 270353)) (node (lf 118211393167559) (lf 9371864826031473524794) (lf 118211393167559) (lf 118211393167559)) (node (lf 138553499295948) (lf 1022425977399590938) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 8191210130727875624974) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384581) (lf 3277113) (lf 8191246162823429537812) (lf 1384581)) (node (lf 97318390243469) (lf 1008923970718318597) (lf 8191246184813662093372) (lf 97318390243469)) (node (lf 52232104501263) (lf 1080977167783460942) (lf 52232104501263) (lf 52232104501263)) (node (lf 130307766132933) (lf 1130525567025397852) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1204243) (lf 3359079) (lf 7674728322658879438870) (lf 1204243)) (node (lf 12685041813) (lf 1144052852877934716) (lf 12685041813) (lf 12685041813)) (node (lf 6107619411) (lf 8412724223781565628506) (lf 6107619411) (lf 6107619411)) (node (lf 1859755) (lf 8117288045344570212364) (lf 1859755) (lf 1859755))) (node (node (lf 6241394715) (lf 1080958477495304236) (lf 8117504225823265783834) (lf 6241394715)) (node (lf 8523341883) (lf 8412634131997808754742) (lf 8523341883) (lf 8523341883)) (node (lf 52233044189211) (lf 1022424877082640398) (lf 52233044189211) (lf 52233044189211)) (node (lf 958547) (lf 8559964868217642598414) (lf 958547) (lf 958547))) (node (node (lf 10773348923201055662084) (lf 112155823800325) (lf 8560280130087163756576) (lf 10773348923201055662084)) (node (lf 5973286981) (lf 8486466146488078221370) (lf 5973286981) (lf 5973286981)) (node (lf 6376087631) (lf 1022425977802244128) (lf 6376087631) (lf 6376087631)) (node (lf 140204310257855) (lf 6124994653782087483412) (lf 140204310257855) (lf 140204310257855)))))) (node (node (node (node (node (lf 548871) (lf 9408965512754617893054) (lf 7674521155976508391444) (lf 548871)) (node (lf 15369347237) (lf 981896874993221637) (lf 8117423166527531106340) (lf 15369347237)) (node (lf 13490512069) (lf 8486484160886587736122) (lf 13490512069) (lf 13490512069)) (node (lf 8523604047) (lf 1130524463487221792) (lf 8523604047) (lf 8523604047))) (node (node (lf 1384601) (lf 3473723) (lf 8117540251321749930004) (lf 1384601)) (node (lf 103915460010125) (lf 1035945568885194757) (lf 8117450202418946539582) (lf 103915460010125)) (node (lf 114912858300615) (lf 8412679181188222074958) (lf 114912858300615) (lf 114912858300615)) (node (lf 1062977070778040484) (lf 5682236762817187397644) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 12013707411) (lf 3178857) (lf 7969930271034297679894) (lf 12013707411)) (node (lf 103366039732372) (lf 8264961094718503436332) (lf 103366039732372) (lf 103366039732372)) (node (lf 14698569875) (lf 9298185953719744233562) (lf 14698569875) (lf 14698569875)) (node (lf 1941613) (lf 8117306059743079727116) (lf 1941613) (lf 1941613))) (node (node (lf 6241345549) (lf 1144008872278605868) (lf 8191345245313766752282) (lf 6241345549)) (node (lf 1564855) (lf 7896134305132256542774) (lf 1564855) (lf 1564855)) (node (lf 104576584825607806998102042) (lf 1130524462279262222) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 111830139851395718072385586) (lf 6936669404126758780942) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1335435) (lf 3293449) (lf 8559982885914686996500) (lf 1335435)) (node (lf 2751782949) (lf 113255335444485) (lf 846773490995888176) (lf 2751782949)) (node (lf 13758980235) (lf 9298239979323086733370) (lf 13758980235) (lf 13758980235)) (node (lf 1144036915530088654) (lf 1022435874480783408) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 13624369291) (lf 3375437) (lf 8559982887014198624278) (lf 13624369291)) (node (lf 16040468623) (lf 1135026961187028997) (lf 8191291226307494019142) (lf 16040468623)) (node (lf 8781650092566125297862) (lf 9298185947122674466894) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9076870067985174806694) (lf 7010429357724455305228) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 7674566195271317061658) (lf 84023517546404981246148614)) (node (lf 1107989974220161190) (lf 9298077842039919706156) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106488855) (lf 9372026976508780085344) (lf 48934106488855) (lf 48934106488855)) (node (lf 15906676941) (lf 990868890009927692) (lf 15906676941) (lf 15906676941))) (node (node (lf 10478164998019837231116) (lf 1080963973643681797) (lf 6936768493214165762080) (lf 10478164998019837231116)) (node (lf 4765294659) (lf 9298122883533751631926) (lf 4765294659) (lf 4765294659)) (node (lf 68725987057755) (lf 1044959918052671508) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523800679) (lf 7969714093854136991758) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 319495) (lf 3440927) (lf 8117315071340380995604) (lf 319495)) (node (lf 1400875) (lf 1135020364855738446) (lf 8117450194722365145136) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 1144026463994544204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 123710025212113) (lf 1022424880303865918) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 9961593089371192508422) (lf 3424597) (lf 7305658333195195957270) (lf 9961593089371192508422)) (node (lf 11216124826914660876304) (lf 1144037459715145824) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461298454544) (lf 1135026961187029076) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132506789388489) (lf 7305586270103599759372) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5972893717) (lf 3178881) (lf 8117360110635189665818) (lf 5972893717)) (node (lf 105016045559963) (lf 9371909854331165917228) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804250415255) (lf 1022405085738827788) (lf 135804250415255) (lf 135804250415255)) (node (lf 1974511) (lf 7969930265536739541004) (lf 1974511) (lf 1974511))) (node (node (lf 6375563279) (lf 102263641767994) (lf 7674692299359418548256) (lf 6375563279)) (node (lf 1026932878448541828) (lf 9298194941127789690934) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8389369941) (lf 1022405086678351898) (lf 8389369941) (lf 8389369941)) (node (lf 16577798361) (lf 990869989521555470) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 598033) (lf 3178801) (lf 8117414150532183326740) (lf 598033)) (node (lf 90671650296583557193433100) (lf 131948912214021) (lf 999907975236206648) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 8855473095452583051340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 843875) (lf 1022439174492110918) (lf 843875) (lf 843875))) (node (node (lf 9731956877) (lf 3490139) (lf 7305757412386998288406) (lf 9731956877)) (node (lf 3959873587) (lf 1135033558995271782) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353737) (lf 9371927891819419615318) (lf 132506252353737) (lf 132506252353737)) (node (lf 109412288176133264657432618) (lf 8191048000041778364428) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 120409073868947) (lf 981879285692973100) (lf 7674701303260138422298) (lf 120409073868947)) (node (lf 16980091067) (lf 9372080991117006307372) (lf 16980091067) (lf 16980091067)) (node (lf 12691792317210438467608) (lf 1044959917515800588) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 132507057856721) (lf 6124994650483552600078) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2617548835) (lf 1080966172666970117) (lf 8560172043696106668064) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 9298086856935755857978) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510338139) (lf 1130525562596212762) (lf 6510338139) (lf 6510338139)) (node (lf 8389566557) (lf 8117459183229922230286) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 548883) (lf 8389533793) (lf 8559964871516177481748) (lf 548883)) (node (lf 10846928731713944436742) (lf 1008918475777507404) (lf 792724797640802342) (lf 10846928731713944436742)) (node (lf 14027399365) (lf 8412724206189379584058) (lf 14027399365) (lf 14027399365)) (node (lf 123710025162959) (lf 1044959918857977888) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1138699) (lf 3547567) (lf 6051225692985136201750) (lf 1138699)) (node (lf 8707709976289488486564) (lf 1135024762163740677) (lf 8191291221909447508030) (lf 8707709976289488486564)) (node (lf 131405666967751) (lf 9371909873022863589454) (lf 131405666967751) (lf 131405666967751)) (node (lf 108203214782563847118798918) (lf 7010402336126691033100) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161207443) (lf 3457387) (lf 8117540252421261557782) (lf 14161207443)) (node (lf 31339772796951) (lf 9297978762848117375020) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133264076821) (lf 9371981937213971415130) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584194605) (lf 792710503989641228) (lf 7584194605) (lf 7584194605))) (node (node (lf 6241394709) (lf 918834388467810358) (lf 6493992592248802672672) (lf 6241394709)) (node (lf 17114325179) (lf 9298086854736732602422) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 1022401787740766228) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023603) (lf 7674539167076483022862) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597603) (lf 3211535) (lf 6936696429023057936404) (lf 1597603)) (node (lf 3288670245) (lf 963883579015348302) (lf 7010609521500759752752) (lf 3288670245)) (node (lf 14698504387) (lf 8265069198701746569292) (lf 14698504387) (lf 14698504387)) (node (lf 6510338129) (lf 1130525564072607792) (lf 6510338129) (lf 6510338129))) (node (node (lf 5167521805) (lf 3539277) (lf 6936696430122569564182) (lf 5167521805)) (node (lf 16040583335) (lf 1144034161180262490) (lf 8117540284307098763344) (lf 16040583335)) (node (lf 8781650092566125265038) (lf 9298239990318203011150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13282128667113555558440) (lf 7969660049559096819724) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 819738705199775878) (lf 3416479) (lf 8560009910810986151962) (lf 819738705199775878)) (node (lf 1405154423445192728) (lf 9371873825534146887724) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 103367511432038939215151126) (lf 9298240002412830916708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15906480301) (lf 7969840193544191967244) (lf 15906480301) (lf 15906480301))) (node (node (lf 4228128795) (lf 1135007169977434117) (lf 7969786161343779700768) (lf 4228128795)) (node (lf 14161584323) (lf 8855419040162426601526) (lf 14161584323) (lf 14161584323)) (node (lf 6241869909) (lf 1130491477466808342) (lf 6241869909) (lf 6241869909)) (node (lf 7986798647) (lf 8117306060842591354894) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1368199) (lf 3195173) (lf 7674638249566820237332) (lf 1368199)) (node (lf 11611234467) (lf 117656804573268) (lf 7969930285327948841008) (lf 11611234467)) (node (lf 114912724082829) (lf 9298122895628379537484) (lf 114912724082829) (lf 114912724082829)) (node (lf 123710025113761) (lf 1130525565012131902) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 927820697673220230) (lf 3408215) (lf 7010555464011580047382) (lf 927820697673220230)) (node (lf 1450153) (lf 1080989262411497477) (lf 1450153) (lf 1450153)) (node (lf 132505178595533) (lf 1080987063388209236) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175145161) (lf 8191029985643268849676) (lf 16175145161) (lf 16175145161))) (node (node (lf 10268893333) (lf 139647037456389) (lf 855768595756941338) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 8412724198492798189612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804653068439) (lf 1022413881831981068) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114718415) (lf 8117540246923703418892) (lf 17114718415) (lf 17114718415))) (node (node (lf 6375858199) (lf 981886982274367546) (lf 8560136014899087638560) (lf 6375858199)) (node (lf 56630687899719) (lf 9372080996614564446262) (lf 56630687899719) (lf 56630687899719)) (node (lf 139103053766861) (lf 1022413882771505178) (lf 139103053766861) (lf 139103053766861)) (node (lf 16510681304) (lf 8117414147233648443406) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 1106053) (lf 3309873) (lf 7969849205141493235732) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 138547391594580) (lf 990910671452045368) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 9372026965513663807564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859747) (lf 1130524466708447312) (lf 1859747) (lf 1859747))) (node (node (lf 10805715085) (lf 3514795) (lf 8191201127926667378710) (lf 10805715085)) (node (lf 1466515) (lf 1135039056419192944) (lf 1466515) (lf 1466515)) (node (lf 8855378520966094717072) (lf 9371954913417183887446) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1941707) (lf 720652909951582220) (lf 1941707) (lf 1941707))) (node (node (lf 119859250946194) (lf 1026915279751708677) (lf 8560145018799807512602) (lf 119859250946194)) (node (lf 1548461) (lf 8486340043499488362550) (lf 1548461) (lf 1548461)) (node (lf 123709622509721) (lf 1130488178395004942) (lf 123709622509721) (lf 123709622509721)) (node (lf 1085498367919587536) (lf 7010438366023221690382) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013838499) (lf 1135009369605242938) (lf 7969930276531855818784) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 1026922976333430842) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69825498701903) (lf 1022413883174158368) (lf 69825498701903) (lf 69825498701903)) (node (lf 139105000063196) (lf 8191291195521168441358) (lf 139105000063196) (lf 139105000063196))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 693635710233821204) (lf 1204357)) (node (lf 12282306727) (lf 1080976068271767557) (lf 8560081975002093977638) (lf 12282306727)) (node (lf 15638077641) (lf 9371954898024021098554) (lf 15638077641) (lf 15638077641)) (node (lf 140202699612375) (lf 1022424878693253158) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9597722763) (lf 3293509) (lf 6936669408524805292054) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1144031962157006934) (lf 7674737355146901635140) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 9371927887421373104206) (lf 131405666967695) (lf 131405666967695)) (node (lf 135805324288199) (lf 8190993956846249820172) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1220629) (lf 3482023) (lf 6051252716781923729434) (lf 1220629)) (node (lf 34638307680279) (lf 8412553061706957799468) (lf 34638307680279) (lf 34638307680279)) (node (lf 102762089264516544363790356) (lf 8486529217773582450784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389501005) (lf 7674638245168773726220) (lf 8389501005) (lf 8389501005))) (node (node (lf 4093812749) (lf 963870384741597238) (lf 7674584212968361459744) (lf 4093812749)) (node (lf 12819243169) (lf 1026920777310175286) (lf 12819243169) (lf 12819243169)) (node (lf 9224371956933029675210) (lf 1022420479438716948) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1859795) (lf 6125039686479826386958) (lf 1859795) (lf 1859795)))) (node (node (node (lf 303109) (lf 3293463) (lf 7674566191972782178324) (lf 303109)) (node (lf 7046832169) (lf 1026933971449659397) (lf 7969840213335401267248) (lf 7046832169)) (node (lf 44535388872717) (lf 9371873843126332932172) (lf 44535388872717) (lf 44535388872717)) (node (lf 6510321745) (lf 124808529051704) (lf 6510321745) (lf 6510321745))) (node (node (lf 112711552868493) (lf 3490127) (lf 7674566193072293806102) (lf 112711552868493)) (node (lf 1071961176731369638) (lf 1035951068658057312) (lf 8560289163674697580624) (lf 1071961176731369638)) (node (lf 53331750412365) (lf 1008923970718318676) (lf 53331750412365) (lf 53331750412365)) (node (lf 15638257893) (lf 5682272791614206427148) (lf 15638257893) (lf 15638257893))) (node (node (lf 963870385950048390) (lf 3539325) (lf 8191093043734633545754) (lf 963870385950048390)) (node (lf 1531963) (lf 1080958476085788716) (lf 1531963) (lf 1531963)) (node (lf 122610110882003) (lf 9372026979807314968678) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523751535) (lf 7969849200743446724620) (lf 8523751535) (lf 8523751535))) (node (node (lf 6375612439) (lf 1144014369836744758) (lf 846764694902865952) (lf 6375612439)) (node (lf 1613893) (lf 8855446061760190873654) (lf 1613893) (lf 1613893)) (node (lf 53332555767885) (lf 1022424877619511318) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023639) (lf 7305658328797149446158) (lf 2023639) (lf 2023639)))) (node (node (node (lf 335879) (lf 3211559) (lf 846758097833099284) (lf 335879)) (node (lf 1532075) (lf 123151745449989) (lf 8560280138883256778800) (lf 1532075)) (node (lf 130306155323589) (lf 9371927886321861476428) (lf 130306155323589) (lf 130306155323589)) (node (lf 123709622460577) (lf 1022431477776384068) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 3288473615) (lf 3178841) (lf 8560081966206000955414) (lf 3288473615)) (node (lf 11879686313) (lf 1135032459483644004) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353743) (lf 1144039658134208596) (lf 132506252353743) (lf 132506252353743)) (node (lf 893003) (lf 6493947545257412608012) (lf 893003) (lf 893003))) (node (node (lf 14563877013) (lf 918828887084204037) (lf 7010609509406131847194) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 8486529189186280128556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076770979996205891734) (lf 1022424876948422668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7584210993) (lf 5682263785514463297550) (lf 7584210993) (lf 7584210993))) (node (node (lf 10551960982613441822734) (lf 1008908580172857402) (lf 7969849211738563002400) (lf 10551960982613441822734)) (node (lf 98531217821732469624815622) (lf 8486421110491804434490) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138553499295962) (lf 1022421579353014298) (lf 138553499295962) (lf 138553499295962)) (node (lf 1040507) (lf 7674701296663068655630) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646727) (lf 3178809) (lf 8117450179329202356244) (lf 1646727)) (node (lf 95119232770189) (lf 139647037456468) (lf 7674728343549600366652) (lf 95119232770189)) (node (lf 44535523106831) (lf 1008919572671791182) (lf 44535523106831) (lf 44535523106831)) (node (lf 107598678076773038304280612) (lf 1022439175700070488) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14027071633) (lf 3457381) (lf 7969849206241004863510) (lf 14027071633)) (node (lf 12550824099) (lf 1144046255808168048) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 9298239994716249522262) (lf 1728595) (lf 1728595)) (node (lf 1958091) (lf 7305631306099873546252) (lf 1958091) (lf 1958091))) (node (node (lf 2214813717) (lf 1035922479140667397) (lf 8117459189826991996954) (lf 2214813717)) (node (lf 1564735) (lf 918834385179476022) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 1022408384407977998) (lf 15101272217) (lf 15101272217)) (node (lf 1085498367650955440) (lf 7969669057857863204878) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10773096719422698307588) (lf 1144016568994218042) (lf 8117540257918819696672) (lf 10773096719422698307588)) (node (lf 5973286983) (lf 1144016568389894202) (lf 5973286983) (lf 5973286983)) (node (lf 69825364451415) (lf 1022421579755667488) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 8560289127390813863950) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 7674539170375017906196) (lf 1204359)) (node (lf 127005875298467) (lf 1135019265209892940) (lf 8191210143922015158310) (lf 127005875298467)) (node (lf 6107553867) (lf 9371972912422530613306) (lf 6107553867) (lf 6107553867)) (node (lf 1008928926708973774) (lf 1022420481317765168) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 10403045515) (lf 3227975) (lf 7674539171474529533974) (lf 10403045515)) (node (lf 12819243175) (lf 1026940570868416602) (lf 8117504248913009967172) (lf 12819243175)) (node (lf 131406606491847) (lf 9298167932724164952142) (lf 131406606491847) (lf 131406606491847)) (node (lf 9076870068535266394310) (lf 6124985642184786214924) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83572884127876) (lf 3473779) (lf 6936696432321592819738) (lf 83572884127876)) (node (lf 105015642841239) (lf 918828887621337132) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400518164) (lf 8855473106447699329120) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980517101) (lf 846753699786588172) (lf 16980517101) (lf 16980517101))) (node (node (lf 10478020867438598586380) (lf 1008906381149601846) (lf 747685502832132128) (lf 10478020867438598586380)) (node (lf 104466222547104) (lf 8265105215404137693238) (lf 104466222547104) (lf 104466222547104)) (node (lf 9224371956382669815962) (lf 1022438071625023508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389566565) (lf 7010483402019495477262) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1351813) (lf 3473693) (lf 8560009907512451268628) (lf 1351813)) (node (lf 15637749927) (lf 1080977169192976462) (lf 8117423173124600873008) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 1026932871938080844) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 6510288929) (lf 1022424880169648188) (lf 6510288929) (lf 6510288929))) (node (node (lf 918828891447050372) (lf 3293521) (lf 8560009908611962896406) (lf 918828891447050372)) (node (lf 1071961176328683662) (lf 1135030259721961477) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 101553901350691461298487368) (lf 1144031961552699476) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132506789404841) (lf 675616913677795340) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3825410071) (lf 3441023) (lf 8191102050933888303130) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 8265105209906579554348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804653084887) (lf 1022398488668962828) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523735119) (lf 8117450174931155845132) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812127759) (lf 918836587625283642) (lf 972865486348288032) (lf 1812127759)) (node (lf 125907840344261) (lf 8855464076158700388406) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321741) (lf 1022438071759241238) (lf 6510321741) (lf 6510321741)) (node (lf 17114783927) (lf 7674638246268285353998) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 335877) (lf 3440941) (lf 999880487445397524) (lf 335877)) (node (lf 1417261) (lf 125353251864660) (lf 990896377800671288) (lf 1417261)) (node (lf 130306155323533) (lf 9298167931624653324364) (lf 130306155323533) (lf 130306155323533)) (node (lf 1013431976714698912) (lf 1044959921273897028) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5435957261) (lf 3359067) (lf 972859988790149142) (lf 5435957261)) (node (lf 132503030833297) (lf 1080990361923141637) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579145) (lf 1144052852273938516) (lf 132505178579145) (lf 132505178579145)) (node (lf 909355) (lf 7305604284502109274124) (lf 909355) (lf 909355))) (node (node (lf 483355) (lf 94566926155820) (lf 8191201130125690634266) (lf 483355)) (node (lf 8389107771) (lf 8855473077860397006892) (lf 8389107771) (lf 8389107771)) (node (lf 53332287348821) (lf 1022438071088152588) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129454063665) (lf 8117234003248553295886) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 794657) (lf 1035930175722176517) (lf 7305793446681575456800) (lf 794657)) (node (lf 118211393151171) (lf 8265069188806141919290) (lf 118211393151171) (lf 118211393151171)) (node (lf 1826911) (lf 1022431474957811738) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 7305793436785970806798) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646725) (lf 3309881) (lf 7969930269934786052116) (lf 1646725)) (node (lf 130304007577765) (lf 1008923973335646294) (lf 8117504244514963456060) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 1135020364117213262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307766132901) (lf 1044959922884509788) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1543675923) (lf 3408231) (lf 8117450180428713984022) (lf 1543675923)) (node (lf 12684927125) (lf 7527091331768779194412) (lf 12684927125) (lf 12684927125)) (node (lf 14698602707) (lf 8486511200076538052698) (lf 14698602707) (lf 14698602707)) (node (lf 2056395) (lf 8191075021639542636556) (lf 2056395) (lf 2056395))) (node (node (lf 1812111373) (lf 1135001672419213317) (lf 8191291202118238208026) (lf 1812111373)) (node (lf 8523341879) (lf 8486421108292781178934) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608357357961290) (lf 1022425976594284558) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 958515) (lf 5903651735997144842254) (lf 958515) (lf 958515))) (node (node (lf 11611185315) (lf 112159112200268) (lf 8560289137286418513952) (lf 11611185315)) (node (lf 7047028805) (lf 8855401027962940342330) (lf 7047028805) (lf 7047028805)) (node (lf 8523604059) (lf 1022431475360464928) (lf 8523604059) (lf 8523604059)) (node (lf 1148555360443678942) (lf 675621311724306452) (lf 1148555360443678942) (lf 1148555360443678942)))))))
set_option maxRecDepth 524288 in
private def p38125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e249fac6c50f954fce076808ca64b0b4c1d04c6391ce1f8468387e3183a058c3ef8d3318c60df46ec4c638fc2341c3f18c1d02c6239c63187df1a661bd42ff8de7264a346c32393ef87261dd2992c7e11a0e1f8c60e816303be0e546e448e78fc21f8c0b741718f5217dc27e858111ce23bc4448943067e1b7c3fd416f82de05c2725c7e10bad318e3f08d070fc630743ef8d3318c6346c2d4932506fa392a992c7e11a0e16a41ca81df1c0d318e3f08d070fc630740b18ad715aa4fbc63185b31bc64c940b7c02502dd4fc62fd8c8ca64b1e543c887890fc64c929f7c7890dfe1bd427087750ede11b412286cf01e202342bb87cca7db0b8c170808ca7d7092c1ae833ea7d30b349f3c74705754f9627f83b307cd4f8e11781f6a7c34f142ce87050a0e1414129824f00610e3e3ef8751071d4f7e3ec82e702ca4bb42c093dd9116223c47453db8fbe1eec3a48800a7871ec49e153aba7562002468c92511a122de47788b6a7b303e4046530f8fb6058c2d9930ea7af223c44553d585920ada9e9c91712054dae3ed837b26d54f463ed82e706f20cea9e7c3e50d3d4f3697b892aa79713f42f0857ea7931f6c0b285e70b0522c649d88b0a6df199c9b753c781d6033a9e2c6fb0f2e16729e1c12506394f061e8868ea77f1c7c3f852f58b7e1c6c05892f4a77b05f40c7901aa7771f8c178838106ad4ee626784aaa76f108423352cd88260232963c7e3258e0d5496682f705f24e129dac82500d94b1e3f1870304b6097496353b3924621ea9d8c8dd10ff23ac43f53af89fa14ba9d6c7210edd4eae3c7834ea7531d1c3ba53a7921e1b9a9d2c7430ffd4e5e2159396a7471d1c15b53838e8e1c12496c7e30f360bdc17c93830b3d205e40b892ca5d31f8c12b92e8a743095c3825395a72a234246fc93b11bd4e7e042939d811207929cdc3e525854ce63a29338a6ab01b49aa8334a733042c09b45598abe14ba2a9c5590f1a154a9cbc7450e094e56492893ea72710b421480308d27199c34953918cd61d2c1f287c10d4d4e3e2109376a71b1ef43ff438f871e20029c5c2d30ee14b3e47392cf26114e2616e87709037206c4735387925e23829c2c431270710bc0185381884e108c01844f189e223829bfc02d02d94df63558690a6f74dcc49f53798cda19bc01848ab922e22aa5afc5d116bd4dde3979338a6eb13ec2d5857ea6bf4d7c49c5373924a24029b8c37326194dbe1e8869291a7240c48b88d2a6db1b9c4728917121d4dae173833aa6d3054c097536789f214b292cc7610eb649629b2c4ff0ab54d8e8d490cf0356450a9b0c8df26bf24ec495535d81d203ac1d0535b8e9a088a9acc74d26354d5e199806d26ab21f4412c91510494d4e1d583e8817300ec14080b8a6a313fc2cc534f8212041c3ce534d85d60d3a9a5c747018202e43909349813a0964382534785d20ca2961c7c325854d163c7879b0aa14d0e29b853f0f394d0631d8761098d4cfe34d840d26551a76335869d0e0907ae0f58208a67b01441d8842107cd4cee334866d078547b68e983f923b9479e39387210da5477e8ef91ed07e6479a8efc3f907fe477a24cc49925820fb41f5848d0756119a960c4070812119a24cc49925814ce63f182510e094cde2108704a31b08a4117918ca657013c9955335846a0cba1a6c16b02da0d342ca8704a6671f8498e80bb26630934397932f884a1c12996c085010601c4995c223005e0faa994c409091a13ca993c051081a02328fac75d0ec247d2992c16b02e2044c3f0879ca6470a1c98e5321a63a02ec397828ea63f0d1c0b5531d807602e2434c869109f24a44274019809e006298dc23b009e07ac111401984460064046489b924e226a98cc7df0f664c4298bc4dd01194c561a181d71107220c4978844903b1f549898583067a237c3bf881d12561fb2989c7d51102222440e881b1256239c2c085830efa1b5c3f653118ea20e2c400530f86821e142c2530d8fba1c943f8530b870e0e72984c7d70f560dfc3fd5307882e0232982c7a10fae1ea427c86d58daa1fb4495881d1102246419d86e30f0d1b5636a86d90f0e0cec981c91d124a2212972c7e10c164b92980c7d706fa4bc496f87fa903317141dc87a30162199433d88f510324bfe42f88a925b61b9422352fd810215e297dc75309614be627f87e125b2167c21783e8a5ef24ec44044f1902e24f2275c4eb010a13c297ac4b708361112962d2c50b3d4bce3f1825106ca0d4a96dc71b25b54b8639585d49a6f19a43424c678fc210942ce4b5f8e561fd20d0cd3725c2202c69a87dd0fe21bc439681a1103a22045af87dd25e2319c61052f18fae0df40af835b04960cfa633c2eb07060d3a0d0c7dd0fe21cb45af872b18ce1bc43f985a11076077c05881a102ba057c61092e985d60d520d0c1a503424ba408b8c2125df0bac18152ed82ca0d0a974c7dd25d14bae09281d2a5d30d6c5af872d0fe14b9e3f084ff0c2a4b962158596a5c71f8427f86150856167a970cd3706e2202c69a52df927a4b764978882a5b702c413652d9885613fc2cf52d785ce0d0296ac7d909f616b42bf52d38fb2059419f52d1927624e2967c81b12854b362ce879b06a94b2e05881a4a59316dc28a52c78b3a4b16282850700614b0e335874d04421a9a960c3b107dd4afe3df8806a57b17a420d83d108fd) (ReplayFast.packedGroup 6 0x50660bf8dc6a82f446c815817f1dd950563a284d7095d40a688c8eeb02fe40a2a09c6bb0f6a36ba89cd139208605dc8cf427184e21c12a05c74509ae1dd2a03c6bb0e821dc2a02c4fd0bee160245ac91711694fee9fc8ef102fe447a9fcc17703163b6a9c5c03d007e0c12572c65703c929166d286bb15ca05c496c898126322bec3d3873b26322bec01e8017002a00fc184836313de05ac5229300a5b300ec01f82cd049a0a42554c8f5124a217a522c5df0bfe18143038aa915224b6452253058df21dd2981d3030f0d39a601e803f1c7b0ba41824e3b853a0a8c1ab4e2f8e8a135c3b74e1d8e8620026d7c7410d4136ae3db856d0f9136963a3938a9ad71ee43e546858cd21a12480c901124a22ca342c6c50d0905c60b8803d007e1e5418248f7922e23da4b5c987101625aa687c73b0d1d208e491882300d933fe2638c9ba7f601b2410c06d104207da542c8f5124a24c20b8c171280d2a0e5418d8b1ade15340d58d6a950706cc0d68dab0a9a379a48dca9d0f9921ee7068dc91ae615340df8dae9067249c419481d8aee023230ec92f12361e1a187c527145d05c63c48a8302e22a1470e830f0f99110e20d8442861f1f8418780f709d203b426d84e50ba621ec40e861d1b0e06ec703487b8fc21f7c311481d9cfa187643d85e18b4e1782187c76d0d761b4438086f5061e4ff4a0143cf95d6202c55b430f8e221f843aa830f0ba60f3c046813902b2207430e887b8fc221ec5efccc10b86314a43dc7e10fbe16f44058c56903b20742d3861c903b178430ece2b1c76381c07085eb846a0b142f4c86b124621ec19a45e18b6216b461e43cf8e021bd49fe430f8e021bd426793fd0fc21f7c04681390ae605640a981570c3a0fb42f08e3d1c5e38346e28da51cd20f3c1d083a306ee0c3a1e7c3cf1016339c68783d1192d0f3e67f8c9107a23382187c359006a011407082350bc21f843ef861d0fc617a42f5830f18ee321464d8bdf0b5a4c141e782e726ad0c3e01a841f061e32dc5fc85ad03562072187c04507a20f346088ccd26ae16b418793048bd7328467783d11a4517a63f085a70bae39f22f0c7df0bd217ac2f085e30bca323a2f5c5eb194217d467745eb8bee17ec64245e98fc21f7c2f48d051922180467045e98fc21f7c2f58ce70bd2325a2f5c5eb0bde320a70eca850d761b4454186f505a638743ba537ba6f64fe462f85ab19a14fe62d185a518894dee6818c550b6e331a70ec7890f9a1bd438087df0fc24ff4a0193f90f261bfc3f183871c3a0ae4111802f004e00aca0583e902ea188c9b494049c3b1e243e694030fc21f7c3aa80ed055a023409c857302b2054c310937b1c7a38bc6e28e0d1c3a08d4070831528230b14a07c333281b4ecc435537b8fc24dec26785d3281a18c43158e06a81b1f843ef8d291a0617dc6765405a80a156c9bd540ba806136c04685730c4250261f584b0a80b1f843ef86231b1637140df8de6a80715dc9ffc4e901194ff6025804f05714fe63c487cd0e021bd41d0815901ee023402582baa7ef1e9c3d78bce90eb249443a53f1924a24743c3482d924e20b29bdc7e10fbe391468a8cb30bea33ea722ce4527e23392722c5f70c02325268ec7a70e7612b425585df07961fec9bd868e98c71eb429688d30d1d20ae494882a953f03ac2564a9d82b203d40464a858dea4e2a0b8c78927ea05c2541c7890dea1b3c3b784150f91298607b808c82e334740b88a9f0f121f2c36886cf0f9a2a745308ad515ae4fb2530c7e10fbe0b8c9ff93f9101650042b68a610b5a390c3228e450bee2a14541808c953b34740b88a9f0f121f2c36886cf0dea1dd46318a9d03b20e8a631cad515ae318c0464d1d82e22a7c3c487cb0da21b3c9fb86f50fc627744ed93fd1a3a02329fbc7950dea0c0c01e835f15ae02349f68d1d8eea318e07b83a2953f05c43ca87890f9a055c18147d38eda0e8a0b8c7e10fbe1e249fb8c630f961f3436886bb02e22a7c2bb857302b2501c3b687d3101633f46748ccb0bee16b47068e070c3a133c2e947d38f121f340ac85770fc21f7c6848d2d1a3a169c3e98c5986ee0e8254fc17127ee318c1ac86f5187e2a763c487cb0d9e1b443e687e10fbe1db454e80f709d213941d08a9f1a1234742d385d31c0d2a7e4058c58953b1f843ef93f9153a202ca00856d0cae192c70684d7280905c60ec87890f961aec36786d10f9a4fdc63183590fc21f7c3f181711a12307c6968a9f1a3a169c31894070eda0e841bb87d327f2136c2728ca918ca107c38b94028fa71f8c3ef8c1f15b60d643e987950f1215cc0a9815719e6335c27c87ad0f421b541738bc306de0c140f5832aa80f1bd461fc2d30ee92a7e3ef8add15b61bd42bb93f927da13a43ba417183b21e243e586cf0da21f341ac87e10dea202c169877507420ddc0b88c590ada192c26b865109d22a74a028e7d0b5a30fa54eca9f153a0232a02c5f70bf6321a62cc3770fc21f8c6078ab1156633f404684db09ca326462c85fb083e1c5c2d8940382ca20720b8c7e10fa61f8c2bb8573181e33f46748ccb0b5a05940b8540195622acc04653ff953e2a749f64a6194c2297c9f653fd93ba276c9f64821909e2082439d2dd10e520962b4806d104a236a61fccc3199616c42708c3ea7f74fec41148d991b24fee49188baa7f32b6c56e808ca7ef)) (q (ReplayFast.packedGroup 6 0x1c6c40c4adb8fb64bb2522c73d257924ee226943c925f199ca1d49298f1a508a493c18f15b524963f18e3a924706349fc49218cce343a48fc7d7280924663db8a44922f1f6c9f549158fb24f2a489c03727c524363ec937491fb026498f433f8fb60cfa33ac6650ce91a3e333868e83f300dc0fc41fb806e07ea0fbc03703ed0ef601c83bc877700e41dd40b3806602ca093c045024d046e01a811a818f010c0634211808e0842109c0470425083e023820e83fb00dc0fe4215808e0852479c7db25ad0f5602483d487af01241eb43d380920f4a1edc04907b50f6602483d88d23199c34848c5925e2312477c92f11e520a649d8828919b24ec47e48bd9276233244ac9151129216648a885890a32454428486d922a21b2450c9151179227e48a88a0911f248c44f4865911e2192425c88f1095210e447884291ab23bc46a48cb91de232a456c8ef115921264778848908323bc42048f5922e4e9a463c925118d226649288f4911b223444c490b911a2432460c88d1181229644688a491d723ac485486f91d621ba42dc8eb10b5214e4758852802724a400948939252224a409c9271025215649388548f0f24843c34911923e1e1a414c9190f0d1b9e48986e6904f2444373406d905201b240fc82700d9205640f806c80272054009488b9116223c4a287faa6fb1cd4333937c91c317fc1be8165067a1e143eb833f0dca1e0c36f87fb127a24bc470858686771f6c19d43438fb60d0a19ec7db06790d063ed83408fdb1f543f647fb8fae1fea2c1c7d90b05161e3ec85868aff1f642bf45818fb216022c2c7d90b0919de33286768cf3199433c467b8cca19ea1d8c051076150de0289436a867012ca1954258e4650929b4c04d26d1507e3ef941e9c3b1f7c70e53c780964f1a6d7c66b1b5d275626789d48a171c8428541718fba05c29f2c05127c94fa612693e8a77f1f749df53a58fbe4e929c6c7df27194d6e027935a817303c405c535380a24d4a9ccc04d27312d7e3ee8b5ea6a31f849a8534d8fc64d320f5c23b03d54cfe11f933ea8ab026499153118fbe4c42111c04f04450fae02883ea87df01441f743e980a20fa21f3c05107cd0fb602883ec90071f7c40148018fbe2002402c7df10091ffe3ef87fe900f1f7c40352bf8fbe4afa104c03f0411166e3f0859a8b331f842cc43578fc60d5a2cfc7e10b3d165e3f085968b3b1f842ce47f38fba1fca05fc03b017d02ee01d80ba876b19b41da411f807a047a353c66b0d4d04c60268130826701340994137809a04da09ac04d0269033e02580ce817b00ec05e40c180760302097c04d025d1a1e33486868d4b19ac35246a38cd61a8a350c66b0d411a7e335869e878701041e143c180820f021e3c041078d0f1602083c4879301041e4434f8fc60d3a1a8c7e306a10d4e3f1835286ab1f8c1aa46898cd21a223fac7dd0fe91fc63ee87f08fdf1f743f7448b8096122a342c71d0d094b6639192d8a78b1f849e2533b80824ceaa29c35d02ca4c4c969545189f22e62409c8130025513e072944aa89b03949ab544b87ea33fa051c0a30e0951262c6816e87670fac33683b30f39511e75c8ffb02fe4232a22c79d022a5102a21c6fd04ba096c3ce85018a02140c01854418dfa1bec0549378a87f48449138315219950f6244864709d950ee39d8690891703b42459432a873093407680f305724c6c1485437890e0ec61d883e8a86b1e2c3e454338146033a1c6c257071a0aeaa09c66b0442504a646c6070c0a3232a18c6c50f914f3e3db87450cd61aec9e7542f8cca199c695542d883612dc240542585be11eaa0ed2bb241a19cc95154098f6e1f32859c029085a502283bc81d0cc53e8679c90710316476240ec5751039240e4818c450b5e315256dc17703163b92558c1530f9929162b98556947315dc33049d58e8a108425649c98ae6154a4e0c9c1031e064c75949c1a116062c7a949799de640c40cc91d892c3420c7b0847720f925567ee928f08ee4a2a4a8cf7f1d1205fc7ac49399f4242cc0df9122923b44ac85d81bf1f51243e00e801f02d9240e2e285b3198d220683b917302fe3cfa285c745099e1dd223dc74509b61dd2037c03f007a01bc1ac830880df01bc00a807900f60b4c3a387751b4a1aeca1686a926324b6452287d500821a149c58e6905ca1e3c3e689030e3211ec38c93190faa1e7c487824b1272142c1be833a8a171e7c33287d51102221449d892511e224ac48e86750fda202ca1587ab0f0e142c52c85c909c227fa49cc7d5136e24e43f6892b127622049e849398b8e29d2487c06f002a01e403d942d263227d44f0806f003601fc4ea84d709c219442b6864b07d22704a1289c90c0e0f4495649038faa0104342897912aa25c44c389510cce1e9c39d879f06f6507449989311256245c492893b1206247449c8d0f0f0e1fec294896b0ada258223dc9db13462b2c56d824b06f61ebc9b586670e76221c4458917111e202c481890f128a2ac468786e70ff6135c23d8a38a83b0104342941d12e150b6169874704ae0e0c15d83a103ca135c067542b8b8e264a4eac80b13a950a60a29356a84f10f44ff5425937a170c4e254238a761f32a0ec95f0f3e1c443ea87ed12d616842e1941d12b150863359412a83f1ecc70e438f8f660e3a430c91710c1507601d804109c211c2a0dc41f25a9) (q (ReplayFast.packedGroup 6 0x1fb41ac8361161a530e1038300a94f078439d94a7174952fe49e9387121952be2bf92c929522f145c6873d0cce52442bb8ba507da1f443d683d10c061aa496b890526e61f3445b893f0f662f343fd81e1147247ac25981b9090551ce1ac836728e552a62ef92c90afe021c5e294910aee2e943e886d30f9a1ecc5e694af0c162ebc9d38bcb29522e62a53c7ad0ff60ddc1be94a70739526e9b087eca74f1cec3d693a71036250ca4d54a98e761eb42d687a103c24f8440d893512861fec1bb94a9073a0b241ac8b0d29731c643f654af978a4b242bf85770fa21f343d98bcd0e761e3c3549491174a1eb42ef8667171a4b5c9b9893f0ff60ddc1be8b7104ae0d8c1a752c9a95e2e945db94790afe2f14a5c94bf0f5a51e49fc8bcd0e76202c5e594c3127e231c9e087250e562efc5c08b990772157c27c87a32591530e39d87ad2937526c3fd54c190162f2ca3c891527821cac5c054bf974a2edc0408bc5171a0fb427983d1254e190431d91eb02b24aaaa5ec3b707722efca5dc7251a6d52e65e294af174a1eb45db94790afe021ca498bcb26322f34310873b293651f43fd8b81278224fc39288c7177e1b4c3e8855d173213e42db83b90f461452a5bd3190c494b4e1ac8377048e0d149698b70a96b049ca59c833102952be2bf94918f6e15cc3e6547391c22dc29d3c725274e1fbaa38c16109fa161c48f841d0b422e04a28c72b0fdd50f604f93c6a4cf027c0674f45821605aa2bfd45128e6525c5e6857f0c0a52345d2457f978a5144a4b8bcd0f4e1ceca39857f175e3d145e5949b0b9a1fec3f789410dde23dca1e4f45a8e651442bf8baf291a2e9409a8bc5292e2f343d3873b135a26a4a528f450ea610ac5cc84f90f42492c3fd893f293e231c1e584b1094e03b4266808d170251c42e18bbf07920ee488085270a29492e4d489ad294a525ca548bcc9e8b2e945e28b8d07da0f449259267220a08d4091833310fa21b416280d1018a03747f48f45012e033a2bfcbc528a2525c5e6873b28e6524409a8ba50f5a13f4a5794b31796526c2bf54b38ea613f43d69497179a1cec4d689a9294a52a43fd893d293e4e1c1e5946f170252c62668421094d52be5d284fd178a1eb439d8b8d07da0f4420f91052946527c2c381c10ff552ae3d987fea94316bca3254518bbe51cc5e29491174a1eb4a558bcb28a2184c3058bcd175e1ceca4d84fd0aff1fec49e938727821cac5c0841d0b6615faa28cba50f5a177c5c694a10e7a0f443068bcd29361feca28949ea9572f14a488ba50f5a177ca39866729561d4c309860b179a2ebc39d94ad0ff624fc49e9387102e2e6427e87d50b5a1e849f882e525aa247c36b815d02ca1fb45b8835928060d52a56c9a9135a52941bb837d07422dc432681e304ae1f44046823f056d52ae5e29491174a51cc4d689a9171a1cf41e894a10c1a2f34a5287ad0bbe2e6427c949f29521feaa4fc7ad1282527c49f54a986ee0df41cd94a786c62dc2a52c2d1059e0232a51c7ad11ca238ca4fd3d311a2527c49054a1974a2e341e8873d0f5a177c5d7862709fa107c1c78b7102ca161c47288e327a62344347949f8a5a1aa4a4ec55d0fa15246a39948d8f6e51fe2b687cca8e751fca3949158b4a107448a5473976e51e45e2949329222f2c9fc8bcd0e761e9ca3993c10e0e1c943958bbf291a2e02a4dc9ad13520ddc1be8b7104ae0d9c1cd839d069e0b3c3c7891aa9332f34a4bc38b292b1d444025491978a2e3439e8bb728f252445d283ed07a22e945db8b990af2157c955549390164c645e65491a8e61edc5e694818ea21ffa965c1df2595500e126825728062c32a3fd47f176e51e45e29481174a1eb498c8bcd0c421cec4058bcb28fa2e049e087070e4a52345df548f86ce521aa46cba5176e2e642bc855f09f216dc3e886a907721e8ca45c6750a2a522646588f8a90f4c045b85485977e1c942ea87eea9070dc43f85481978a186c5e6873b28e551fe5db8bc5171a1cf498c8bcd0c4a51ce5e287a728f2202c5e587b70f962e64a3987fb06ee0df45b88367261a519c1cd547d8e56173c3f74a45896e2912a3dc7bd262151e62ef85f30bda17c45e68ba528ea2e32a3bc42b0b9a165aa3ac74f271950f65cc85970f1a50f2a39c94111ee50f2a38c6cd0f961f443c686510b2d51be27e85b128db10742bf546b8b96165aa30c79d28c2155aa34c23526ad519e12286d2a8cb13eca31c41f0afd0b6e16d82d701195186086812ea8bf1454a2ec8c711c5516e27f859f0f3a156c0889368a8b3042c09754578aa61544281812ea8a71aa433a544f8c12512e27f8596a87b4f043e587070e4a1cac3548bbf170250ee3d19439877219d2a11c7110fd9501607a81e4a8070d745b853f98f664fae3a787fea7c71bbc37487ad0cce1a3c96b83cb094e2e329f0c161123d12a637b84a8a7bf0eac1f553cb82924d5a9e0c7f106ce0dcc9d5cb7126022c329d3c5d10b9a2e045cc8baf121b10744864d1d8fae34729bac049289d4d2e024944aa6831f849f053158fb64c5236ac7d50da942ce125945285970b2ca1c4c63803a42ca541c66718c521ee541887aa667139ca01530f883a4c3a990c37927bd4c7e01d934aa58b1f8496252f980764cca976c03b26414b5e3d693c0a57b1f7c9d5449980a2126271dc4012681343e02892f89033) (ReplayFast.packedGroup 6 0x24341f288e511d21a7c47b93d70d521adca398bbf04921fc2969c72b28fa1fbc3f88baf0b4251cc27d9452922b2e645db86ad17961d2c2ef866b0f764f6c30d8619174a2ebc27e855f0b4653449698b81122a238c46894850ef61e8c2968bbf0796524e35b94a2a90b2e045cc8baf299e5212969c7dd08421cac38292d328a722240b093ab90361602356c6ad0f6a183c5d2860b175e13f42ef8b990f42521c5df871127562e04a3794cf077223942ae88f728a61f229d5c5df0c162ebc3078ba51732521c5df87110b5a1e8427e93ab0fda24ac46f81610b014eae3da87cd0f6a2dc41ac84cd290e4f044d689a90aee193421087b50e961f2c1d186c3011a03ac07884ab08d20f841e24b718c8a1f3230ed48f0c391ab6a498bb68aff2e343568bcd0e7e15fc2ef8b711796530430485cd174a1fcc3f787a9275553065b88bcb0afe51f45c080c50f6a2e343568bcd0e7e177c5db94ada93e2efc5cc94a78e2612dc20d85b70f460ee421f88a9114e2264458867508fe1aa41e594a38e9a1a7aa4fc37126192dc63568bcd10162edc06286ad179a15fc3048ba50f522e3439f85df16e21fec3da93c10f9a1d342bb94ac96e315fc3048ba5173213e43d080c50f6a1ab45e687a90fae1f84335893f127a205ca438bbf0cca1c449f882e50f3a16242c987a1135a26a42e387ed06b20d7c9638b70a91f0b943d085190fda045c1ac8302a90f1ed435b87caa8af0eac1f353e3835614ba449c7130abe1e8c27c85b70772145421f88ab119115fe06288930afe189a9f0c8d50f0d4f762e89450a78315d436087c8978b4f5c5df94732619224e44980c5148b15b43e087cc928f4f744704893818a15fc311481191260ef2356c0c50aff0e2c9ed42498f46521a062ca450afe15d4062840d0fa1031652280c527c215fc12484d30ad710ac2b1c753094d09260628a4527c215fc0448b8d0492180c3038ba5179a13fc2b5938d0f7a1bdca644249971a529c5d2857f018a29149f0857529a62f341248bcb0b9a0f7432c4249948a15fc1248bc487bb105c3e842498aea527a062cbaf27c2031412485f90bfe2e94a3a8bcc849315fc5228baf018a134c3ec862927c22f1433393f90aea0f745e68659174a1cec3d385630fca1744a388b8111ca4f0420e93d310221ba437787070e4a1cb49f18947094e23d45df8b0d0d5a21541e58249041e1a4a2b1c4d30aea4fe45e686590b422ebc0b0891f0ea613f42ed842129460f2c25340c5971a107c2fe8bc50e7a529c5d287ad07a213f42b18bcd018a2f2ca3888e511c6206c45a88d11286121429a81cb0ff503162fe80c4948b2f149f08a4527f22f343d3873b28ae2edca3c857f011202144058bcb28fa4f045c0872d161a079406081df01623bfaa2bcbaf0fb229145db947927c215fc5e2866727f22f3439d87a710162f2c9e086f10e0e1cac3968b81161a1074a4783dd174a5304472881b11ea250c12587fb16e20ddc9a643dd81121edc2b883dd28ad53262aa94590b3d29165228baf178a2e345db947927c215fca538ba507a2534c5e6880b179651f45c084eb096e4a9c5cc840b0abe4ac2522ca45176d22361dd888d00d929165e28b8d0e7a51e4a538ba50f5a53245e6880b17964f04a60872b11ca2e0445a8a44a99351e4a538ba50f665322a53d3e10afe02243db8571294e515aa6ac7250fdd533620594a7881a1f22a43c7070e5619d41dc8b80a8c3205c46753e1978a534c5e687a70e76177c2bf9461290e182c3078baf174a4f845e594711036250c3fd837706fa2dc4a01c25706ce4d321dfc727077e34da9f0c60f174a182c5d785750fa21b2c5df8b990f3e1c442d6940306b21fb449588df27c1500e2d6879f0e221f4435487cd0f1e500c33b81f30601500e3cf871111e2226446f8931123e1fb40ae816528060d545b85487978a534c5e687a70e7615fc5db880b179653345e685df0f1e1edc31093c10de21cb4586948f0fe616341aa9486a8c32f14a698bcd0f4e1cec2ef857f28c2535431394a729a62f345e28b8d29aa2e942bf873b0f4e51842ba85df293f2e643d084f907a21e9c39d87d70cce1f44a4f86a90d961fec96b8a83177e0ddc1be88ff0e222dc412b88ef102e187433a82e50a1a0d3c1ac87eca9ab15fca698bc5179a1cec3d394610aea5022a30cbcd0bbe022c044808513522edc3128623101615c43db87e109fe2f2c9e087c90dd64c9ca3054d38afe1ecca6654d1a61a1fc45df872b0f462e04a67c3b9259153363e594cb88321f32a64cbc5171a0f4439e8b990abe13e454188b78d521f2a2b1c73d0cce1eb41e881e925ae1aa427e87b30f9215742968b99119e4e1ca5040c5934e26ac0628b9883d3107c27e88ff120a4e1c45b88d50b0e12140df8534818b0f4439e841f09fa1f643d686670f424b5447288e3116a4f4c46893f1090a11fc96b86930a5a0314201822d03d2158c40f94c790b6083aa62d38725a952be12c80cea9530aec15e82550445529e5e585cd27821fcc9d5c72d06ce4eaaa4cc86f103d517e12b834ea8730df444588e09473207c43782c48aff52a42bf8a3929222e943029498a74f1c4ca1c52c98b56517c4864a398afe4b24a5494af29222e940438bc50aee4fe43e88bcd0da64e9c3e68bcb0f1e078451c865d099a16845c08717294e24f440b8b990f42)))) (q (q (ReplayFast.packedGroup 6 0x4682ab1d55923a60fcc8e8845512f155861d593df0d6e0f12aadd1ed2ab31234aac482f905620ba434c57307e2557c8ea886923a20ffc1f991dd23a60fb404086bb0aee13ca434c5732abe475404083f128ae47b4aad84ef0eaa1db4a9f91a910d2464aaadc5732abe47540ab955aaabf0fc41fa83fb23a6515c8e8555d87560f02aadc45508b225e2aacc49123b607347cf43df87e247748f683ff07be0f048e8555789ea55563b683a090d30fc41e483c10ce200a4434825f04c602f4779486980ce01ac0fe8869058d554e04880c6aaa3476c328845523a20fcc8e984911f3e55440a9954caaa33e7c8ed83f10af2553e2a2954d839a42c2aa5c2450741552633e83c4aa8f025c07380ceaa8b1e643c5832aaa87026c07980baaa831ee419352cd80824b32007d3b500da20d44528127001e0f4a6cdc0350072366aa9fc681079154f627f8554aa7713f427c8cc69cf3035c06a91ac898b038c06c8f98897f12fc03384c49c37398c70d868d1cf114062808554a7bf101c9ef553983ce07daa9bc27d041154d635487d0aa6705642bc808503c954c605881a8aa5f13e428c552d81de0302a95c15102694eee12b93baaa531d2c10f86a6aa4f1d2c3825525813e05b2a91c0e70181548697087f0aa3f06fc7cf551d86d60bac3f886f106a953063d094c0aa370d84a5cc7a1297153a638994e8aa33095c1ab5517883a111a284c1130a1200a40b65515821604c2a89c6f906ad544631d843eaa1f020408f550d8e5a0dcc3f8550b8e961f041f2869ea8bf0bc41c0945eaa134b84a4155078dca0d0aa82c80b199d540e3c187faaa03202c60954ff85d20c0aa7ec7b90f990d3e1b2834ea9f71efc98854f98db21fb2a7bc24d052553d612682baa9e7093438254f182ca0d02a49c717292553be388871916b153b60b094eb89f61602a74c3b90cf5510e17594432699539e1a4879ca9cb4e4c38254e390de22faa2dc16506be516aa38c74b28e1538646288cea9bf1c5c62e54dd812e00c2a6dd43b184d53663da86a6873f0e0c164839ea9af0d7ca69d31311c150ee1c1943aa9a31cfc98454c98f661f32a60c7170fd952f609283d10a6952b60a7812ea59f059499085810dbe4b3aa50c2070d0d524e38c8b24a90b0de4614543b84ae50ea9e8c24b06ba4f42a3fc1ab035e43da9e1c2e727854f869f0852e8ab304943d884f90ab151ce3818292a75f04943d893aea8d70b9c19e545ba6260cf2a06c15302694f96077846aa783108430f52d38106021c0f252c9a81a0b1a704c08109e9326e0af833c978b0d1c0b74ba5a22206cc7f94b9982a204ba5c6c2070e521a225c0c72707892916125833e93571d4c382434f84a20d3a36dc2eb0f39130e64d84c28c3b0944a1d43cd81364c72124c1ff051d048e212946a818b03141249395179a048c2ff86070c0a2ebc5c68ba50fc2516a091c123079a2f2a296c3710fe50f365e293dd1702031412487b527820f345d785cd0fde1c945df83c917320ee42e292a2879b0f343a58b990f6a4f745c084fb121a239447188f711a24b4c3e494bd0d3e15742b683cb25922e943bd852c879b4e545e68b8d17321ed49ee8b81294213ec47288e911ee4f5c96987c90aba51cca684123818a1ed409187cd018a1d2c4d489ad04922f143da8a45175e2e64a3f8ba50aba15dc09a89ab24962e042e1871709f21e849ca8bcd0f521ed43eb83cd290a24fc5df948f0796187436d8dc11c1206d43fd524b899a172c32f49ab8f6a078c4d5881c82472e642e3812293571b0c3e54123818a1ed43e68b990f4203141249395179a2e3439f8bc50f6a29145d7947f174a1ea49e0855d0aee04d40918b81079a24fc92587fa879b13e44638515290e0ee45df4123978a15dc5c680c50f6a09244d689a7135626a421285cb0b2e444c9f28123255a0f343a694a50d3e4954361881d24e20344a34548f8f6a524a522c0c5178a0924a478b8d148a2e945cc9395179a1ea43a587b50fae13ec2d69487177e199438894ad170252142ae94a6a95b133421084a7079618742ae87cc8c3b1e8429688cf118a205c30e548f97324e545e687d709f61e842d6946511c6206c4638935294e15742b68ba50f52521c5df86650e22523c9f854a78f6a1f32a3cc841034951c61f284a6a8b71f04a2d543b86c64d32969c6b728761c4c5df4bc5976e51e40628249272a2f344058bcb0fba1ed45e2874b25a62ebca3e8b81173216dca60945b885619ac27f83e528b61542969c0c504924e545e68b9910162f2ca3c84fb0b464b4c5c0841d121a239447488ab27ae51cc98687f129a22efc383863b077210fa5e2cbb7272a2f344058bcb171a1cfc5e28baf28fa2e043da94792959514e3ce83af07812f165c68bb7272a2f345cc873f10162f2c3da94790b464b4ca328b8111d2529c5e253958f761d243ff49158706517a356d3950a5d15fe44788ba849303142bf86ad17962454309860b0c1e2f345d78ba517321ed4124543b8d521adca1d8bbe8493177ca3888e927ae239447b9473290e1fcc3f88bbf0c8a092435487c8922b2edc062857f0d5a2f2c3a585df173224545e687b525a62e042db94530c2a53065d287a90abe527c5df948587721c4c3d184f90a2a232446188f7117a19d429686a907961a7aa29c5df179a4b4c5c080c50f6a15fc3a58baf0c42) (ReplayFast.packedGroup 6 0x1402572c0f715c921a643483c08a031f1c3ce4129805600940948500aabf4d3caa4555d82665566087810d0f39555e04b80e7263a02ecaa3955188421d4c22b554f8e9a0ada10ec02b02a20874097554da87605aaa6cd4d90da511c623886ef08d1552e23284530e0955260aa811e84231a341085337878a0f043939336a95f215410754278066037c40a46978d2e150c1f551ed8ece1d8c382467d88261c8433e44af8ca21dd2254c4a9095d477602480452209294e3a48806945303e427a481388ba13d22a5c0f309e50036006820e8a7310341f644878dd21bdc23644578e5e53ca225c08b010613ca1efc2e92a810cb63e1874d04421a82192c6ef0e060a3a048c72d0fe901ae227845f0e09006e196878f064900261f8854b2352006c07c91d507ea0fec8e991d107560f042a591a9003603e48ea80eb1f3e0fd48e9806b23ae00241ef864501210f7e1f8806b23ae152c8d4801b01f247541fd91d1080647741fa91d307560024aa480f108da4cf429e865e8013152c8d4801b01f247541fa91d300d6475c00483f107be14f42bc43df8a9646a400d80f923aa03ac7cf83f523a601ac8eb8091a3b60244aa7955e8123476c2a591a9003603e48ea83fb23a203ac7cf840323ba0fd48e9806b23ae108425686952a9e4f7a00dc54b235201ac8eb800907e202448e883ff07e60fec8ee91d323aa09143b6932700760f7c00d84f32652123c24884872aa211bc37891e70d360afa00dc3df001202448e883f323a60ffc8ee854b23520914993803d2062006c1fd91d500d6475c1f884cd0c96112c1f383e923b614e49ed812314ea28a42fd8a5287bf002404891d107e6474c1ff91dd0a9646a41229327007a40c401d8ef307f647543b6806b23ae0fc427a86510896509c8ec40918a9646a40048041012247541fa840323a647741229326812301042a591a900120fc41ef8813048a023402791a107e201ac8eb8023009a42c48ec80090782115c04885790f6e1fbc19691b9062a2654027804d062a0cb44cf85b9136502460258f9f009a024485848138082152c8d4800907e247b402883ab011a090440984570d0e0f121efc06b23ae00241f8865108aa0f242bc84f509da1b141ef467d8cfa0f0a434c579099a0f9a42bc1110f39152e16083a0889701ac8eb83fb0a26475432891d883f3041408f40918c96112a035c40107ee47548e9854b216201ac0768f9f012207e4246844b839a476a048c40123aa01ac0798ef301da3e7c07c91a901060ff48e883f723a60eac20291dd07e237dc6fc84330896115c26883e90d161a5434d870523420244aa581e7232620be34083c48123097c13191930d0207b4104406b8a9642c41fe91d107ee474c1d580510802475420291dd00120fc46fb8df9259a08fc12182452342464c8dc91a903ce0c54aae843308b2112c22b8ef304c601ac7cf849107d21a54a57870480d7019c035809110ae083a0fcc40523ba0ff48e883f723a60eac1f883c30d02464c338840123aa01ac1f495570d161a6c07980f923423bcc8d481e703f1152e2a591d907fa47441f883f723a60eac20091d508aa0f022a5c3f723a601441fe91d10802475420291dd0012019c1f8854b26a611cc2488f9f10d210cc22c84d11de64b340488243048a464c8d482632aa620bc059486987ee474c1fe91d110270fc4aae454b8b420fc420091d507ee474c1fe91d10756152c2ae865d10d107e61318211102607e2aa5c06700d602441088857816620ac42b486987ee474c20291dd07fa4744028800910d25534aa592ccaa9b10048ea83f723a6124420291dd0d361a54aa6486987ee474c20291dd0d2a0fc420091d507fa474434d8051001221a4076954d81f20af2434d2cd0d7e13ca2a5c48d0a9a0f9a004c3f10012475c1fb83fd23a647441d583c50012475c1fe91d1080247541f88081080a47741fb91d3075621a4ab3848d0922476c7cf954d0012475c1fb91d3080a47742a583fd23a210048ea83f101020eac434956508aa1164aac454b8a9600248eb83fd23a20fdc8e983ab080247541f893df26a612341e0845908aa1edc2aa9559829e25e22a5c54b216221a400491d707fa47441fb91d3075610048ea840523ba02041f883c52ab2559e1f486b509e5152e3c6879b0012475c1fe91d107ee474c20291dd0a96043c9ef869b064e04daab2c4f50d6a0f0aab1c0990175556e052816caaaf0fa435a84ee90d300248eb83fd23a20fdc8e983ab0802475420291dd00d60fc41e083c5099a19c434083e923261a2c34d91a103ce21a4818814f216246e418a955690d300248eb83fd23a210048ea845523b211640cc8ef2801301ac1f88153216246e42b98869001247541fa83fb0806474c8e891dd27be0f8434d868b23420c541e286710d02464c0f3955783f6084c409c855109900260048153216221a4aad808107e215dcaab90b108b247441f9955923a50f6e18a81e7042500260ab8153216221a4aad8473206203fc8dc8081010e0fc4aac91d307e64744ab183c1079254fc017867123260e94ab280090a56476c32586c509e9002644d800910261a2c1ed55659de601ac1f8884d03fa25e4131865123521db427a481380d2018402c88331026049c0f3830b2ac90026034806b0012002c0fd884d113620cc1ed81270d160c2c18a95658446)) (q (ReplayFast.packedGroup 6 0xfc4042804506420094b5688d7284e3c44b3992390c66159ab38c103219a149c1f88085004a0e9cb38889b2d1a0f4ab38c039020643340a0966d808a0c8470f8e212d2d2246b428155020643340228321003e005cb3680f72ce248dc046923102820fc420b8409007248f49198527074e5ab444888152d561434b57d2390caa0792b56d6850206433407e802b113620cc1eb81270616599ab55c025077610cc05d80af1e215aa632781e4ad4f102424883e6ad3b5a74204923501be03647888fbb0942551ab52c45524715a8e452806cad4348bc1899226accf1a2c3469666ad3f387c710964f81be593ab4ec3e7091a58b491a80d91f755836079960cad3700940db966524763eecb4cc49501da033ab4bc815284e593e06c964ead2b102c0ac853d0c9a15e2b49c10b22825a44085914102b203bc0c192390ca60792b48c17f1e2159b620a966cad175a2c825568f8922033aaa1c4192d0d0a5e079845d2a864bb2146c28d0de20a5ab46c47308ee59a2446c0350642009470f8e21021645040bf8f112aae02ec7dd843301b22232b45c145244d593eb278f10acef3eecb3b923aacdb056407b96448643489c11c923d04564844b3690cd044a00ac70f8e212d0a04149a791410d32088c19081c1245d5a260df8fbaad0f0564251568585de0c0ab41c58d0bad5a06012931c912b22542b2567f8d36088ab3ec409091a0f9ab3dc413078959e620683eaacef1284067567582fe3c44077967388c602eab38c01f002e103c530566f81de02eab36c103021a0c0ab35c0ef263959a60678fbaaccf088c9085665836606b4866810b2281598e28883c1246159861d584070781597e2088578acbb0fd41e9565b87161892b2cc6ef0961595e362871d0ee15956aac8130aca70c7c191879caca3102c1f3564faaae3eeab26c09701ce02eab25c459017559260818130ac8f0414b17534385d64d0ab22c017003e0232b21c015003a0232b20d34f023d58fe1fa847509810eb61d683c2ac7b1edc3da83ea911b01241d3888cac77136440e55e98e961a82a3ac41502a615042bc45698ad24ec69d88334a6f71a041e1482f882620ba61dc3a70d1a0f525efc7232bd1240e0a995148bc3039c98e44a3807603bc04643758c3651d2048c3750121126e24d937b17be16e42de8c3a893717849bd444f9206171c2da85c918750a9e24d84a30e0909be14e82a70e0902f6079844f013a02f2133c2670db209bab1cc40d0d360ec2b1bc64903c958d62a4810f026158ce24e9432ac63042c9b4562f82ae047ab16c4a107cd4bf604292fcac571884312842b0b3958a611381e703f5589e2509266913f227c9da800507a5589627984ed0e4211ba983c0f9260d588e01c83fd2769248e4918e9902f63a926e9cdd3032205ec6a15621823e055c3e7561f813e4de2b0ec04d009e5512b0dc2a12a81586606a8d80ac17582c72f83fb1ce5374e6e981791aa5585e37e879905265734181561590fa0cd2b09c0e501ae3602b08c4110789583e0a78103023d583622e80baac17100c1ff8e569043079c4105609ac1206340bd8d8eac13365c0bb8dd2ac0f036c0718d5aac0b00d401c8d98ac0358046a9818b1b2d58060c69600ac07007403880baac03064469f55e38816578aaffcdfb02ee376a652cdff02ee377a619cca518660ee463e55fd91ea221c1a055fb8caa1fba9a5c4752695130e23a84c2abf3009405d55f789220fa2afac6731bf557ce02480451b7157c63c587970cd619b42ab8555091a0fa2af7c3412bdb1b942c2548b8e260ee4a4555eb892a551aaf4c2df0ee9579e334866d07895796475881eabc719ac336853d07d5578620783c2abbf0c546d655cd807a5732aeec40f0789576e49e92dd06795766334866b00ee01d436955d7abae357c0c58d9eabaf063c0c98d3eab9f572c3e74e7f9cfe05f4ae755d584460ada409c0f310255266a4c82c29c6339cc3b08e30aba703cc27654cd8f165332ae8c607190939de7338e770a4e370a9bac47726e9573e6f48e7f031e064c6d38d672b9b041404c9378ab9719a433595c98112021c36955c791d24f5c19e55c581f213ca2bfc57f0981570e37486f1057557061d583c4912b225446d55bf885612b2adec0f1263956ee3978294a7cb03dc9f255b98e421394077846cab6f1c8426784ab2aae11b2adacfab217a072c8ed55b38ed61d9438255b1884a172c2cd492d8f3624b212ec70304b6097496255af8cc207840f195ad0d9e1f42ad6c08d0da21f42ad5c4250b2d56a63a086bb0edd0dae1b587f0ab4f1ee419455a5ab4a1f442ba85770ef34fb43bbc7790dd21ddaad2c64b0fa14b5e33392d6ab47072c7ce55a182a204c2acfc7bd1005567609290bc925b167c218892cab3713fc2a8559987ca1f042a8559786de0c02acac60926a1564e21584a6ab231824091558f8d6a1d043b7558d8c264fe2ac5c8f711c9562645688f8ab0f18343ff558588260f22ac1c6b70f9d5606174879ca76f13349db52eb86fe4baaabfc78f060155f61758300aaf721240e95579840e1ca414741ff852e0a4c0ff8253006155de3c687ceaaeb048419455738f724d1aab8c1570af1528639494a0a8871f8ca21556f8342347aab6d56502a604c49b4853b063e1402ab5c31f26d155a6368806f0119559e27584f501da12c2ab2c10d021e) (q (ReplayFast.packedGroup 6 0x165c3758727078a4d0c44e41fb8b7607ea901c2f107020ca2448d5b90e4222440f284670cda19a404483c49c4303a49334e1f82a258d4a8a859c83f717040fd4c3f89fe185c2cb490985a64f9a475c78f0605215e0aa811f03f204242ce41fb8236168466387e10b7e311421281fb06ee0e5c1c58cdf0be6203466d95b90e42142c0f28c7f011205640a8873f106e165c31288570ff61e9ca038cd890af1c8449e92dd07061d1c5fa877525e257c442b489d805200b4282816b0b3907ee31a81fa91231c843a284cf2b6e119c1d592c107d6563cae041fb8b7e31140fd931919be1d4c4068cdb0e42133c61f485788ae2ce20fdd31919be168408d8cc70b7e311421288570b2e167431281fb0236331c21287e10b4256e439081e5011205640aa815111220264052846d2be24e0a448c0cf05a61d1c15d86fd0fc21c1497c825717ea0df483781991e6d2236077886981324c7242bc11b198e13fca998836909f03dc9ce84f2906f1e343e6411b8b52046a34bccc10b8e340a1ecc0b504a602a2190c5c90b8e30f214bc809199d08ee7f992b108ee4aaa0fec72f263a11c20fdc80d19b5046e2da85af19a1024e9da88db0acd001600280870126148408d90cd1c3e388409a87b92ab1024e049923302364334002808b005a387c710963d2ab1024e08d90cd021a043c70f8e2101260fdc1fc92370a0248f2049c1fb02364334081904b021645040028083004a024c908823b02ee060c0bf91a724723c44b3a8297246248d444685112d2648da049c0931f76046c86681032096042c8a08e1f1c4205fcaab8f1081270014041802501265a3423e92352476531cb3291a68127046c866804903f6040c82580350642024c00883d31136205406a80d9234e48d408d90cd0206412c0859141000a021c04181832d5d024e02481fb02364334081904b006a042c8a0800501060c84012809307b20f4c34683a7247a48c4121920303fa207c42996732d2107f60028083004a036406981fc8127046c866810b2282024c02481fb0206412c01a800501060c8407e8025113a226c0098815074e0364069923103fb48d4b258f1083f7046c86681032d15046e0fd811b000a022c0168697246e07f4b1e92330a5648ec1d1864d25a507f6913800502420c840fe823f04864844a1f92030d5f079c19894af10ed07f608d8521000a022c016923d10ae20dc11d92031122046c290923d10ae0014016808b106e08ec434806711d6450490183eb0d16020c19080251c3e38843578909109e4d3c82581fd02fe097c98e8f1091d7387c710882290d300b4002808b0236148442b923d0d2e48dc04388eb08060ffc91a8869246123ae002802d0116046c2908857106e08ec901803707d61a2c91e80450642207c47586af112319c433983c52461215e08d85210d2e48dc919852b2476001404580870af219341d1483787ce57a41f548238226215a34bc11b0a420114002808b064200b42938525246648ec1f3969d2c5a11cc2468fbb246a100434b9141020a412c01a8823117604148258005010e020cb329677234d1a5e08d85252476149c919802d000a022c290962d2d11046e9138891246e050408d9671234e0484002832101fa20dc0938697287e4b4c8a0823f0c52041491e904b080a48bc2b44837906e21fc448923702820c8419a54c7800a021c04196a88d2f06fc0e186971f76125491d522f800a022c01685110a1e598cb529230912359c48d3811b0cae4b4c0024831a98e20da08dd235023607ee09f92268237046c8258105228207ec34bc005010600940df966883f75a7c016811b2096041c084869703f509de13b870483f711cc0829141008a04840028083064203f401281bf112207047dd9233245e227c15688352c9d046e0fd811b01be036478895471f751ae623a965c823707ec01a9671234e0114002808701060c8407e80250d725a5c11f80cf247a3eec20181cd276a48ec4189637023648e428792d30c9a48da35cc835006a0c84a1393b50d7248c2b4bc12101fa593ea1f81268d730014045802d08060fd491e923307d21ae4b3d41fb806a01140028321005a593c428969f284e4ed49188403247a08fc12192112406079c0fd86712cf559cea9c825f2639593e70f8e21106a593c07e81272ce6450408981112d2d59ce0df96731f755a5e07e812708e6045c01a9671234e01140908005010e020c190802d022a1a5c41188bb2ce63eec0e6923b2cef58dc91c967703323c42b3bc0832ac64b4c2198629098159ce090943f055a5a82b38c04502420c8407e802d027a06ac8a081130222041482580352d3648d40718697276a20d409381b52cca48bc7dd82ad287d59b60f3820eaccf01ac05d542780720fec9da4005ad0a04140819141219a00140d591a68d2f0fc420183f5247a48cc70f8e2108021a5c91b4005ad0a055400294272c891a5e34b879ca84f04148a08103219a03a4b444005800a48dc042968502aa040c86681052282079432681c3247500160429685020643340829141004a00149198891838606fcb3b4005ad0a040c866814107e202144489235020a450407e80250056149cb389231082648f4a1380052cda226c4198127037e0c2c7dd9667019e11cc1ec566d820643340a083f12cd9509eb428891246a59c49188413247a040c86685270282) (ReplayFast.packedGroup 6 0x23048d3537f80524dfab6ad11b030a3bb2460cf1102f24502036c06d118213027d0d6d30306446a4bccfa112f2063c0c98ea6ada740540be902aada346c48288177228d5b3e82e915302fe3c9ab66c0f310d15b2e0a98130ad930884aa756c78526593414b56c585265934a7a53478606583c9a356c3856e4f1c15f5345a68a4da42ad56bf8052033a987c0cf052d1b9e20e86e711ea4f5c472930ead4b5434a8e96a52d7d5b0604c80bead7f0bacb5f810506055afe175957d0412021c08f8302ad7b0b74127c7230ee909261278248ad770de45ce56b985821dda9c2c79b05de4e142cf56b7886200c2b5ac505085e165ab59c72f08dd4c5e2719316ad631e6c2cb56afa5ba0d0ab56c7450c1612b2afec7db2bf95aae3d98800ad5309343918704a6731c8c2159338ab2313fcac856a5804e00ac0b656a18fa2195c3bb53ff89ce4ffa2b4c14d0ad155a636795689a3b199c68e56938dfe5a4a000c3f70001585e3759616913f012444f41e98bfa07a2965c5bf25950ece02883b2ad3f02040fc523d8c0a48f2975c60525d504a603d8128a8b716d4a2d52cf8bfe4b3aa1cc5ff2871533e3d194cead2f0b9cb4b56638282598a530c04d14c148d622e923498770ffc61d489d885e2272108c22d042107de11881f6a497182c925439f86ca0e7a71dc0e51c754dde206937687b3109c1ec5649829e5922a3ac64b28e94dee209937aacff08fcb3f5539844e54e296bc73d25ad55ae086956aaa531f0ca94555381a6554aa8dc5c72a3554de12095369cf3036473c44c581ca1312a49c70b292553be38594eea8ef182ca3b54d18c0e5342497c7a7125d24863d389208bc3025c2f0569d82aa07e2ae0c4072b815a6e20895e694a71eec5295457880e515aa1bc409286d05c63768170a6a7101c9a941eb807e07aab4bc24b06f60ceab49c823014e05d2b48c1b3036e3f229a1c2ef2685415e0c59056ab77081c5c684632b755a3616694f6ad171ecc9d2568982c6160a9b8c70726e22ccc38c948319a14dc69b88cd10e16333cb448ccb0e0e59ca9b8d68926e2332ab44c71119a21c1ca41567789e21feab3ac6c51ad559ce3628da4ace31f0c35346338f1a16721ddc633077559a607980c0accb102424683ecacc7149c0808126801f1d4caa340018092149c007889f000220d4093565d84b20ac4051564f81da1254933564b8e8a1dccb1ac6ef095958962b68552aa7f104ca9f55e9823e0094b228203263956e60788868ab6f1be438184b0ab2f03dc0f2558f81e61174ab1556182b20792572c15915c9531e104802f105d515637486f9051d50fe0dd8f6ca7cf1edc2ad5307848a4c1a9edc0a7014a1c129cec25500614e0e07b84f4a6ef1a5424783e8a6870bb40185311805e082295ec0ed09d9489e3a2842124231c843824c9782ce00c2530c15114c12256173831d10e60cea1ddc3fb0a1a10d444a83ba8db71f8c36d4a598e42108413789d49253106c21f491985d2565a427c5530f6e24a42a8438d8cda19ac3cb878b0aa20af620483e8856b0ad464785fd19cd0ad630185f9192d0a5e15e86f9056907ee1c681fb02363304668891919a60c8421285a1052e31dc303873f20fa05744278377070e0e0c5ca8bed26120d7c49e92dd28d5213e0fd838d19a2046c660891919a61684190842514b6296490892bd02b20a5c63b86070e7e41f40ae92270b2e213c31252bda73e4b4c0f284a3294a03dcae1846ca44f10940ec879b0f1a13fc65b8e1f247a2e54448c38706510a5e21282971122165a14bc4250fc20a5a908c91919a60c8421287e10b4203a490888910b2e0a5e30a8296912310943f084ff052f224414b5211a4ce41f62cd859d09fe189248cc321084a168448c861920fa167471087510716246430c8c77084a30fc70f8cb7273e4b4c9088bed113a0d7c1f393db29f633345ca94a907a204941cc90e6a4231d441c5825705760e6495e507d8f1a4c4248cc4250b2e1e34a4044699fe6149c7f4438d83f6046c2d092270b8e340c1c685970f1a13fc67684690c0a180c69493eb193d11a60fd92272422171c2d0811b1a06215c1c6859b0b2e1e6c3c68ac30b8a317c28284690102246427f8e1f19da4e7c844900d0a1a149c83c907d2ac255da48cc5c70332143c1818305072a0d8ca2a8803182a3cdc1be8d28871b4c642d081fb244e171c08d8d030bbe34a49088ac11586171462f838d109e33b43f086251122349439b81d90b42171c48c87cca47b48f497552c185d60d8c18149198f7224645dc923d9096251498452358fc2117c04c93c5269148be3a984aa92331e343dc859d17720574975484f82a202043f0939f09fe18543db89190b3a48f41f492ab109e48d40b38169245e07f2955c6bb0fa148f6040939f005219b444e83ab03fa213cb12931d0fa21d8c9bb41fd83fa119a1c6cac3273e4b4c0f284a308d203a407b80f5246200b4282889d090e12ac31287b70aae0e34097523b85e20e041a74469a73e4b4c0f284a301ee11a270fc1511c3e04c428385969123133c448446988d248de5c0846ca46b48d404280ef246148d60f2808907d219ac9188099104605aa918c46908da1c9cae0522fa6f20eac3ce82f70061489e08d85c70b8a340c2128c5ea42305640f2808501de03dca99811b0b42171c2e28d0318be1f8427f846d08d2))))) (q (q (q (ReplayFast.packedGroup 6 0x605e1218308af6f1c64bdb58158b8e171462758038112600ac09c241074560463069496b01f0de41a1580d89f613e4673557986de55e2c05c7252eb160261dc9804b00f02042765805896e24a2c01c08109dd326e1738379193560068eb81b31fb15f2e105831c8b0b0de42c243258e46296412692d9059a4ff43b887752f960c92bf0c7c12fc1541e016811e87570eac1e15387a5ba4e1ca8353898e461d1c9c457ff8e8a12aab79c73f2de55ff63f0866b0e9a4cc2bfdc4bb18d95d863a09760a9cb1d14a7257f9ac9a12b2bfbc18d2015541ea838586afeb10ac305859eafe71bdc23757f18fb6092c38788f4afbb5f740ce81951de55f768ec81911e7152fea5f87fa89e35f742fd84f0afdf17fc2c157ed85921d4ca7a57eb8c0a3392bf4d3d7128a222440d84fd0bee1fec36e8586afcf1384be757e58e8e0ae2bf1c70305715f861f2855aa75b1d149d657df8e3e3692beec73f0bf61feabedc73f0c021feabecc4d70c16197abebc5cb2f8d5f5612682b8afa71bbc37b8770a8f351e444457d1ac9a0ae2be7c72127515f3638e93a8af97090c9ff57c98e821a8abe3c4e10cbd5f1616983a28f0f19941dc8786af871f042aa4133829e04ca970c37129064b843f957c18856165abdfc207171a118c14657bd85ce5e6aaf6c2e70685161617387d902ca1b8c2c295ecaf771c8c3b857b9af6a0ceabdbc35d27a25ed69e687ecaf671bdc15c577f8b5a546c0b0977f125555e61649578ad8b0b24b6257b1805605aabd7c37f16d55e9627f86152f4a4b8abd4c71d1b490b2e16597a8a75b133c9d657adaab204da9a8c4ff0b3e5eb49a8488b91160d0abd6c4250bb95eae2e3835f0da95ea620b84ecaaf30934abc55edabda0d0abd3c7db04965bce20d96f2af4b1f041f29599260758c42ad46e18dca1b849818ada8dc70de417381650dc55e8e2ff8580904f1c5441357a185ba142abcfc15503c95e7604c966eaf371cfc0af837d0c0e576c3fd56b985a6142a135c0b107721c5447b88ab10c24e9c224826b0d5212ccb5c57998e3e520a9d4c2d327514f8e30293e2af2f1cec9805795a7b605aabc9c8a110f95e460f5801aaf1f0ba4193578d83763f2abc5c35d122e52e2bc4d43b18255e1e1698296af0b1be4149448189661202bc1c72305215adeb5a96b70b2d5e0639182928d271cec34942f185e20d8c9a34c3f884a30fabbfc8df29d55b2612682c92d915df607480ceaef719a40f583008f7f1efc1c48e1caef3317c64f84b91a490bd617982f4aeef02fcb60809d0b395dd638f87ee922f4f3448b577385f61e72bb8c03f007a0c1abb7c78506755db63028ce0a8cb17eca32576b8e7e4c02bb4c745099e1dca9ced3c5273a16726d7c7c31b5d574630295d0ad531f843a3933089e313c4a314c91ad52181c2ff8c90ad5334142fe8ca0a7431d1c9d04a598e8e5aa20b4ca590a15059e0b4816726f15d9e3de861710054fae30c93eaa71b185c9c657658a0e05aabb1c34b0e095d8635a8772a73b1414283939d0e095c0639084cf2e015d7e7ed90f903664762207c4cf084211aa1e4c40f07915d760cb8ed2aeaf168cbab575b88220f22bacc041007e1a22babc5e328c9533e27d94ceae47106cb91575589c21c842e59753884a11b2ba8c68108d55d3e9a480beae9b1bec3ce46d585ce1e8436a574b880a024a9c2c2ed27095d269a1879cae1b1e843ea84f92e195d1e215859a8dab13e436a553d8ada1edca9e47cf8f721f3aba2c72708d50ef633983bcae8716b4a75574182fe3bf2b9fc75309595cf633f8730ae770ff4049469f8f6a1a7ab9cc78f0f9d5cae2ae972aae6f06fc7fa46d58f621b52b9ac04f00a21a9a42cc85910695cce01a80390a395c36333970cae630204afc572f8856182c2cd56b18856182cb58539d84b24e72b96c4b912515c3e212970eae57045c28c5729a7a64b5ab93c51123ed5c96ac4971c8f0f14544658786ae47199c39e88f4ae4313fc3ce571f8c12566ab8ec5ab2a2d0bd617a8030ae3705741a057198ea610ac3825717878a11c2b8ac221064d45460b19150abdf237c97b95eeae27009408f57119086068ab87c4cd0c16158ab63c17722a5161644285850dc24fc2b62c24d2d8e5b149ac828eae1b1eb49f846e38fb6238c47493f127ae1b8c1a1570b88220f028a8c5ab22a107a61e881e925ad4db62d5841d26d95c268ff8fad039a42fab83c6ef0e060a52918c471080e48c295fc03f00760a321c8c75107224afab82c029005a05aab81cb8d2942104c1e05701884211b2b7fc02d02e94cbe390932eadfb46c47e081b321a509ae058871b04d55bee20d8446a6db4db48a856f9a09a450c0bf8f12adef419c798818b23955bd68d9911b038642aab79c71b11e95bc685c81cd1f4d5bbe7ce90af039a4732b76c1970332472ab75cfa9217607348fd543fadd650fc87756eb836e06cc7e85691ad22470c85681cd1f355a46b4890e303763daab74cffb207a07347ac56e79dfe3a240e68eb8adcb0944175836906a924b60dd8f6884bb09744968354adc74144b6fd14702fe3c628a8c4fb2dbd3c8e8a88f2302f246f2b70d153238205e479356df883a1612b6ed34901755b6e0c681911d455b66ac8816cada703c406056d18dd21bdc2334fa1ada25b4c0c78fa08d431ed435056d79f9e472c0d990ec9183) (ReplayFast.packedGroup 6 0x18143038c8aa68b1e3c9a24449889230a4c3b8c272a0211246148605291a2ffac3bc449185261dc3028bfeb0ef61dc2e6844918524b9c3038be485e71f14179879cb0ef112461485f3182561d605d80c10e464d22a56c103295954661759518a8f30d6c0589479148961ce2db982698470b9c6115411846a5042441c88303a529161ad8a448dab0dec36a46118c22200a9e1c379278561c60c58f2ab0df06b47ee57e98e9e12c29c3c5f709fa5fa49c38343127a61b636f87fab0d71084b9f586988120faac33c38b26495d263d6936e88631f8437d84312e915d363f0974d0b3d61963d387fa8893177ca4b444188921b5c22048278cca1f6c1258826b0c71ea4c30c6050ff54f5612693d4b0bf090c104585d85ee096c1ab585b9e4205e48dc585986c63caac2bc19506c64392c2acfcb238a06cc872458391be4b442c185810dba1e043fd536f8e7a4dba9eac75127a90da61b482eb2985614e04c8030ae431f84b90412b870e0adca52812b003559de1be9676a9db16eca764821808e2082a78c16529e21e142c0458789fa05942c3584b881a0fa2adec4250e425af43ba846b013656f2a97c713274e16dca97568d8e465a32271c5cb084a611c23784e310d1612639084e1308f10942e58466b08b11343b7584384e656f2c20c76f0ee203e4276583f9f5219347f8435186b20d42c14c5ff0c0a32d2c0ec10502d560261b7828ead5b10acb5657b5a52a06e47fa558983be06a2a97d5893011157e2af952eae4b092c479571d8e423692b3bc6070ff559ce2cf86490b39562e2ed8658aa530b4c3bb5471afc20f94a389529025a4e4aac3c2dd06de0e8aa88d41b0b5a526aa81c7ab0ff523d63eb873f083623d444389412a060ceaa7cc3b92e4a53a2428c85110f94f861af837b2f694e8635592d6984b1f6c17381250f624f82611c125262907a63d681e8984303e42774a858b864e9c54287ec98334b7440b94f9067d245ea8d815f122d3046a8d93cd25e12ff63a3932e97e310ac2cf4be3884a167a5ebc0350072147a178c38105e12dc63a1958696331c849d0491f8bee59dc48f4929983a533c5ed41198232308c4948c2093cb022404386d30fa124a64948c1913c31c74b3949298232308c98c8c2510163044494860713c2135c5f149298232308c38895110b422fc43d089290fda5c741ac8b1905ba2dc24f0c1191846202c60889e113ca177c30295af0ada2ff25b8c9e513c2544408c8c23263230944058c1107462dbe32486550ca656ba494c11918461c4498c8c2516e22dbcac5880b182254442d08bf1126622ac49497e705a62f5cc1f8776ae3b0464611951b17e1562e08c8c2310163044a8885a117e223c447c889925a222b4498930912521cccb5e951b16312dc608c8c23263230944058c112a221ee45b8811918464c64612880b18221c44a8885a117e227844f2971d2b5e1f4427089290d522f5cac588a8ae3b0464611880b182254444f089e50ca615d42bb93ed2bcb0e1c1d055118232308ca88984b1821562e44c93a6aa2304646119511184330844049848aa2352345fe89e113ca5444b458c250c0a562c32f95af03c2078c40e85750da21de2ac5c11918462fc42e384e109ce2f5cc219845254622741e05511aa2252345fe811918462fc42e387a113c22794ad286a90d8a3064af2958b09ae13845f1982917ad579608c8c2317e21c843918bd716324e9c542951aab1704646118bf10b8e1e84ac588f111324b44498951b0fda2c641ac82dd2d7a502c1cd874317c60ddcbed8c24ab172fc408c8c230f4219d49d383b717ae11c423386f7084e6072494cbf10966135c2708be317ae610c49455118232308c38b87190e222f5c58c8c19180f138416e89e38d8a1dda08cc52d02323044bcc89e2912712dc20d889293c73084406984893bf1ecc9fa4233921a2394455841d07721c4ca8894ce82331684c208bf113c6277c2e885cd17ae301c27d890d083a239447188f71156231ca4f8c190f460ee438994cf2b164e9cb8e851d087e08cc20280af02321d6caf286b0ab172434ac594e8b08361046089847184a181430385ff17fa2f8ca3b8c06b08f61046089823308e301ac20c5f10bda17cc5f1984117f953b62f394ec9e8b027c7a25851894e613e20583eab09b027c0b5578185ba5e02c25c80b30934c6461258478bf217f45fe837517c56116603816f0b6605848c35843876e0ee43428c18b0830dd4612583f8d524e9aa3bc4ff28ed20861138820b07b1e74411858f02e560ee09a812f0f6e5562c1cc3f7276960de14095b8b06b0be41ab58339dde066481658318582099a97fc0b10e364bfa4d5c2571355518e27e85f528c5545e2d99516afa35f44149577b8f325dea9d0c7e327410ef61ff83bca6631f8499856ed83165bb2b8cc7e12e314cbe3f0932ead5b135cb56412980e604a2bb0c71d2ec15f6e3d497daad930e1cb6454e98f4653a2349c7a70d2554f6304953c881f1c8420753a78f464e9ac17d327011a012c254582d85920e8ac15c7210ee15ed6bda946ab0530ee49d48da509661aa44949589274d609e3899808b04b173429649c1938247ec81e81991dfd608e2e687ef0c1a1ba437795870f1a165ac0fc71706be1fb4c0f892ab043170c36a581fa5ee326ac0ec7752d7a56f2c0dc4fb0b5a1612c0cc74b2b7d)) (q (ReplayFast.packedGroup 6 0x36cc6c6807d1c1e06b40dd8de91d02512473f4da7a52e375c1aa8da707060e54be886fd0de64ff494b87990bc20c14a568da902be2c74b0e81ab02f23502be8c36f06a9369e94b86f30dfa19ac98d82b7072a532c1b786690cde617c17f8e0f0bc262146d355ab9b5a06fc6b84dd7a99656aa6d4d77b1bae0ab46d4577b807a19bc336809f020a00c2aefc70b0e2234c2ad5c6f30dfa0adc6d98e50a9971e2c45b4e3385ce374612597b89b6719ac3378cad847e088a1aac355252e1e646d94355995a1e641808e330dd60d546e8835f06b61fc45b34dd18f321bac48a8b1d0fe256aa1aad2970cd61e64180931b06064e2c37986fd0dd619bc336950d04060b24149961706aa0ae4be8809701ce033c01894ad023a59142658da92996057c6154da99b9a36a418a8dd0a9971bac1af94cb275230a2a65c669183e1e2c35594cb1c6138ce94b866b26361bcc37e86690cde01d4025820905920ae270ad5df1bd932b63358cad1a724a5c3cc98891b6738cc6d983032ef652b4c434db38cd638cc3cc92970dfa1bac164828f2636385418a8db3311752b418158898cd61e6448a835f0231621e6d983151c295f4637986fd0dd60b24be858858316359a739ce731cc16206c408dfc9ce739cc3468e18b10337b43468e0e880b0ffc2028e58b0f361e466985c71a5161e62e085bb19bd612e2938092abeb57d470757718f465dc2c1fc1771b9d5966ad58b6706be2c72ad5c35b06c230aa94bd2972cb21bac3f7878b0de656ac169877529fa2ac425783872b2e0e82c13d64326395fa64c3898b02e95066a0c8d8f831605e46c757718e222a12b0ecd471bde098c6f54d6d9b5235b40d98dc6a83350646c94771ac3a1dc2b2cd29705a60e1cb2c961d252e1dc63c587990652054437986eb0eea1dc4b38c0f72ad132463188c90acb34a5cb1ac3872649587e335866d0a8a0faaaa2c78b0f320ca414f9544abeb57d46f54cad8dd61fc239cc7350e7232b2ad5c78b0f322242a67c6690cd652ee04280830da5518e335866d30955136150832684f719a4337827b2887090410453f38f9a1064a335297870e35ac3c58799252e0c9a9f7c23528994f8e085961ea77303a415d52978f1619a4335823f252d4a9e20c86d2a52f532c3694fe18f161f2a4f5c74b07ca59c24eec41509e512063a384809387270c320863f255d270e8fb863b23e126fe37886f90ee1238ebb894428f7710549f9474988120232351c5c1023616ec66345f58dd258d20bac6cf0da202320b9c1730f76275c0ba807100a2008c02580770aba15b49ee8749138e272c4df83c11386238c2fa86a313a22434a6788e513ba4f4ca5d86a90d6e4b5c08c46a38b9a1a8a2fac6010bea27dcc1189d091c713bc32897748e9312a432887ef0dd259620b9c7bb13ae15b40b94519a5663fd423b92ac82e727ac4e88749009601440ba87bb13ae3f8494d89c313d627444e5946311c6231c27e85f513e2013c2ae89c70f4214640b983d102324e54a10929713ed05ce3dd89d702ea014400f801d255a194c8f5817302ee45e24f5c9cb13d6012c02881750f76275c7f0929b138627c42e589c7254e4f8c08c83d1255a3f9c23c92a493d73f843dd89d709c227ac4f881751012525c4fb52a78b8e271a94dc4cd09513f864f88fe113d626fc3dd89d702ea01c40288077101227dc309856d27f204644e589c309de0f4425c8603254d3f864df87bb13ae05d4028804f0046012c03b94151386525c4fb856d2842271c1e089cb02321a1430083d113ba0ee494d47bb9fc227dc405880d0f7627c27f0c175292d387627f95aa91db1ef427f98788c8710acbf445ab8e9e108425841758b5605d430dc07700e615e22d5c64313d616ac4e181750c36275a321c64313ba16ac4e188ed137e16ac4e181750bbe01cc03b855d0af2271c30a94cf13a123b63a28051009610849dc461b8c3620344fb45ab8b56190e0ba89d70c8627c498c89f7101a1eeebcc89ea8c87202c40789f713be27aa2d5c64313e211cc03b807102ea16ac276947d25c116ae2d589f10c874c640ba89d7101627da2d5c07500ee16ac4fb86130f66190c36987ca8c871ecc38f87431c3a4fbc3f845ab8fee2774239817513ae177c011804b009a01dc2ae862328fa271c1e289bf0b6e12dcc1383b91fc222ac87e81b311da190a0bac64b0c8a05d42d589c30f76274430489cb138e1a8c2e389f08d4b1ed435b86a4a52f20244f546a3938e0144027802300ea01dca3e94d50fde26fc1e089dd0dd21c7c1dc89eb29b212e4351929707a204623ddc1750e9316bc4e346138e921eecb9a45ab82ea191430589d1138e16b42d589f128a226fa0bac64d0c8a15740ba89c30c1e182c4e589d109fa184c08c874b0f6a5cd20bac64b0c8a62043268051003e0074025855d31063f9cc1f81ab1f2605d430489cb07a204649f189c6b10706cc8f4847723e16206028804b009a440c884987f88ee3de29f1c9cb00a2013c011855d09f21ed435286a70d521adc37489dd2cf6611c3d1948b137d184e3d685df003e0074025804d0c16184c0ba89d113ee247439d987f0ff6247c49f88d127c561fe0da81af214561f62058415094d61ee30994948d3f1aec34f44818e460b349f4877501861202178c7c505e161e602680510ab528fe5208a3f00611126a1d8448b0ef) (q (ReplayFast.packedGroup 6 0x19bc3368a7d0096025c2f0964d0062543423381031b6e083c642855b081257da642cce10b82339253ec38d1bb6101672e81c71af90e3637d879703ea165c0348d99071a355c48795cc871b07d472d80691b325a740c98dfa83eb39740348d9903ea1014b23838c880b1e643c587971cad0e363168e5883eb39742028e5f1cb229f40348d990f161e5c3cc81f52e9a2a7c6be838d010e07e254fc04b2ef529f629085230baa39521c6ce5d0cd619b453e838d190a0fbc23e8e5494fb030c72e80691b3200f437986fb096210242ea95f114c206ec6fd45d58cd619b4c3441f59cbe39642028e5d00d236643c587970cd219bcb0785d70baa36dc54f85552a1a355c022820f0282159c53e8ce9167e236c05693b5044a07d41048e109cbf01a46cc878b0f2e1e64b238e57ae9a2246a8485d68bab11742ea440580d236642028dfb11225a746ed489180d236643c587970f320574ba688909c8f055401e804d02065104711c0e903c9224637d86eb2a92175c2ea80252a1a11ac9f2931c880b397420281b11bb510160348d99007a06dc0dd8db71afa01349f14069880a01a41d084051bf6063471f818f1cb657fc7118d57068e23f4a24810b2c091016448878b1c2e10144488e231aae03bc37d87970dd6396c0cd81831cbe38fc6ed8467068e193c2cb816e880b22447118d5701de1bec3758e47080a4fcc72d84671cbd224603486f30dfa395c9698891056d395e08b87991c6b0e541814e238316065c6fd8e3f072a01a40c58dfb1c464a5c96988918de61bf4335866f044622441c393b89c47066472d818b1bf61e2c70bc6530f9922463c5879903ca0544448406980d2355c0c581972c1637ea034ce350cd619bc078967100d2385c14f823d0446388c72395452e52054472b93f303c959c66fd95ff031a60dc71f4e23ace238d47118145006a19ac337804f047a088c1859545310e4d5a198c87d0661621e078803b0f160fc4558808cace3011c02196709c4738d408b82350462388c13d8e10b0a719bc336803b30a55ca671a80e501b25ca2b38d6711af96216b268d56afa3021c10457299c4635f403496718542385ab02ce5d036e36daad5c6690cde0dbcc2f55698c96165a9f9c78b0de6193c9f98e5ca8c706c472e52978de61bf415b4e5f830606646ed95631aad101632484049c2b0844346801107ad2a7e1f8878b0f321e443358e5907ee57c494b474981ca1d8416244059cba391c3c586f31c29083e290866b0cda14942958e59309e39520a7c0f50cd21bac33594672ad20e643f840698456011c334866f2c0a00f40348a9f28c61d246fd80f502aa053c20283311b6e21dc43e883310aa083c00181e7276a384412095371aae034c6be804b2ef61eec0468ddb1cb21024b318e548e93581454f946300d208ac02386690cde0ccc43b887d10aa083c00181e7276a384406d95371aad053eb02814f009a2a7ca31803d045603d42028331260e21dc72f8855041e08540f3868d1c2239541208748a8c7052409f8dfb1b6e040caa44a9fac0a0c2c18a94ad1b6d101672b87990cd219bcad580df01b2355c6be953729960c02034c78b0f9658142028db7062a01a403383f10f161bcc37d86690cd6519c3e6876d02ae395c1fa8e552b56518caf18a9e880b0fc401e878b009a053c2028e5f260e5ca43e656058f1619a4335827b2ce20c546db960507e2101472f94670f9a1db4b94d61f1cae0fd472a560584f659c41888e472e5237ecbe88d99028a5814115804726a95f4606a82a31af910161f8840507f2587c72a572984f659c418883971c8d09ee3cc827b060559c66cc814504561abc708561d90aa21dc197560b873238faad5ce570456011c198887710fa2154107800303ce4ed4708960b07ea00fc12093271ca9532e04b80b8a7e70ddc70a529787663952740c22b062a083a70ac8071c1f1fe41aa4db381aa03846bc477185a61e2c37986fd0f321bac3e593a91b660e1c19482bb07422ac407687712bf607926f8d5ab035606b46b44de98096013c15f4bc98f161f2c3e6815702e90d561aa82d31bae0d561aa8377252e1e2c37986fd056e36cc3e54a858b8e2e721aac3551bd2383c1b883551bd2383c1ac878b0f9a1f2c94b866b179226dc4dc866917861bcc3758bcf0e221e7c54287750da24ccc5dd8df1170a385447f8817173a16e43f64df1a52e1e2c3e5866917862f3c3cf87110d5237c270ac6a91372133c2728b912ad24b5c2b98ba8950b4a5c334835517861e7c3888de91c1e0d643c587cb0f9a1aa43358bc90de61bec375866d179a38544078bbb0ada2e74b3d8ba92cf22a145c284670b8e19143f684a712665ca45c84e15a52e385473fc80f1775385694b866917861e7c38886a90cd62f2437d87970dd619b42b6864b0ca22e74b3d8ba92cf2165c5428bb3170a16b49db8e6507a22e42707c78b0f961f3420c9297137219a43cc86eb0cd61fc41d181591c1e37dc3694e0f8de61bacb3887749bef090c1804df1950a2e726f4c3551bd20e641c98df7252e26dc4dc878b0f961f346eb876d048a0b8c724881d0c822eea6f4c78b0f3219a433787cb1bae091416e820906010d561aa82d31baf1e2c334866b27e61f2a6d4c66b0cde08f41114da79c2a37c21aac6fd0de64ff41aa92970cd619bc6d382bb05720e0c1ca94cb0446) (ReplayFast.packedGroup 6 0xd541ed8e7b1b0a01a4c1488070a222a7c6cf480780d2070cc14850d1bc109ee11e820f01a6037c1088069076e1bcc37d86eb08d637fc6dd8e611b0239ac29388070c9239c4253827a900f39ac0348e6d07b710f42868c3884f703440e192671bbd08f6335866d07b5083e6a0820f1ab208f413d866b0cda201c205856d07d5201e3c587970cd619b42aa83dbacf250d213dc2111a8e03443278d5b01b234f4b13827b1a850eee20495f0847b083c6ac866b0cda08f46b183db0baa0eec1f743db841e356411e8d632bc608446a3866b0cda4e7c1f495f1077712846ad80d91a7909ee0e081bf1aaa34f46e68d5b01ca0a8c6a7423d841e35641088d4701a21e2c3cb85df047a55842aa423d8f161e643c8866b273e0eca107cd41041e34fc07f823d04f60eec0e68d3c877714ac03483a700c6019c068926708e60f4c0e788a51aaa20e415681271a9a0c546a8427b8386350a11ec20f04f6356c072823c84f7358c1088d4704f634f410780d10c9e593c24a8d432ac20f2c3c587970aae354c312427b841e035c11ecd4f0f3209ec182420f9a8208446a38155047a148429585271ac6357432683bb1a7a03641078d5a877714841088d4701a21bec3cb8a9f07b6356c1de80e50b3a353c72f8620847b01a41d38d41076e1bec375823d08d6356c06c8d3d153e350c1dd81c31ac50eee06c8d3d01ca353c1508d4d0422351c6a0806301a201a41de8d5f077610d46ae864d1aa2551431b831516f50ef60aa9636847b08446a380d1077a34f406b8d4f047a39346b38d3d007a0f2c3c586f30df61e5c334866b0bbe11f42ad84b1190e28bc64486ab1792322a1dec2111a8e350454f8d43038608f672b8d628423036c06a82112c0e34f411e8d41077a06ac6a143db9b9a3564290852b0a4e358c6ae864b082a55c21ded64f036e358a11ec0db042236ccb038e4d1ace035469e82a11a9a37346ac868d077a012c9f1823c877b01a4334866b007e2b2c3398d4a847b036c1088db301aa34f46a181af05463552108cdb301c608449dc82a11c3208f41de8ddf054606bc72443bd8cde19a4a9b8e132a72097cadc423d81c608443378db30cd254dc70993b9054238640f3809729960194426823d1b7652bc18a8e36847b00ec6cc8ce92c11084661d80d50422201c6bf80691b6639346c6866f0cd254dc6ba86730cd608f46b48da91aee1a34aa28d7b062a2ef211ec41507b601a406a8211100e35fc1d38db31c9a363433786692a6e35d4339803b00ce03443c5866b009a054c046823d1aee1a346518853112e0ef421984ef28ea4e944518d8906aa18041eb485390a658a21edc0d50422201c6d9866f0cd254dc6ba86f30df612c41ed9475187736cc42dce4d28690f6e23980d51afe03546d98e4d1b1a03546b480691b6601946d48d7718761a34451885b07b635ea6d4d5451b51201e06a8211100e12346ee8db31c9a1024b0f94349bbb36240db8d689b9b12444034211842236cc16495b89b971eac17393868423025c6d98211278d201e335866d057908466d98e4d0f161bcc24a8e2d04220a8c4038e0f1ca108463378db30cd254dc2398495092238b40d882a100d237346e58ddd1876079c451885b042138b66d98e2d1bc9393620b8e5a9c5b06bc1518e4c9b9f0e9c1e94db381c236cc9f980e31c4a373c0db9547092a38b26e7cdb11b3257ac6e781b11c59518e6f081771b3d33a60268ce8a883100426088d90ac94fce07080db1a9d4ee60719618a52f1e2c3cc866b0cde088c1568328860f1e5c3cc8115306e0c1a73bc75b1c61399e4048bb89cc705440f24e5f8f161bcc1cb88009caf193c72b4e5d8f16195c3e64e5b8cd219ac3b694669cb30d743f64e3f89f214726cbc7550da51fae3f58df29aa737ec6cb818102fe354a6cbcd3f030a365a6fdc78b0de60e544004999862a26626edc1cd1b7d07d60fa8e7108ee399a6dec78b0f9936e673b8dbd0a4614946dc4dbd9cc614ac6de4db782a254526ccc04d0216614a6becd931c0a06646a34d578c9603dcab0406980d25a6c03495e7082650d2202c089023d07d623c847d1cc101a66ab81f51bb601a4b238d9883eb36dc6be8d5703ea101432681ad1bf510162028db79cba1bac37d8db708ce012c0348d992ef6376c72d8187310936de02580691b325dec6ed8d5703ea195c32594631bf5355e72e8e5b00d2366472f8db7004a04146ed817d030e06246fd8d571c7e03dc9dc4db780d23664b078db72a9239646fd4e5f9cba397c33181f49cbf397437586fb08ce396c0348d9910ae1fbc2274e5d80d23664b0792971bb607d472f8dfb0c9239740e18db6a52f397c6fd80692d3a3662723c04b29b9083e20a857883eb01a46cc8e5f1bf605540fa820f252e16346ed81e501de03a47238d7d037e36da9f2c0ef03c94ee61b7931ca52f01a46cc8e5f1bf6083c37d88569cbf01a46cc960f1b6e39660348d99035606cc6ed8a9f1af9083e3759483041d395e0aa959699d3040c9bc420f99d2083c2d0838d02353956b89931c9c230b742f04ce98bae396a670c13f062a58747404c8588ba59a2107c20f1122396a53ec0252a91083e1078697041e1a8a1c6c6eb0fdd083e37585a10fdd07d60fa8e5b071a376c10781871aad083e72e81f51cb60e346ed857d0df61e5c2cb80691b3200f43c586eb0cd6)))) (q (q (ReplayFast.packedGroup 6 0x2b1a029c5df0722014c02ac05500b2084211ec71f0b9a1fba108c6050c0e28ba02cc051009a177c3e2855b09fe015e2ff860714650156028804b0bbe4bec21580550bbe014402685ff0be6589454c40558c0a17fc53d405380a201342ef85fd0c062abc54b87c526c9001e0218f7b000e3b3c0738056800f014c12f823d0616010c7bd804721960a8486a8211000e015402c8263218607ac338868321c6440499a88790162204202bc05304be010c7bd80972639014e11e830b00863dec02390cb05424354029805500ae0b0c43593b3266a438a13dc105309908f60218f7b008e432c15082110de208f498d827b054e0a34073809725d90a9e1b7827b808e432c11e931b2186010c7bd82a121aa09ec13185e11d9d09ee0218f7b008e432c15690fb04221ba44a9837f100a262211ec0472196010c7bd82a121aa084437791dd1b8a370c34d9115047a2964390871d03d6548c8618ecf04c625cc339910104e7101c1d5423da3ba011c865869b222a010c7bd82ad14a643ec15090d50eba09ca108c0431ef6011c86591dd1b8a370c11e808501d603b488582a9055a0ac406590fb0e0a58e41d891150ee60cb4529821104e703141bf8af4842308443af90d4847b010c7bd8047219647746e28dc30552597415380ce8423010c7bd80470542432a107c75f080628e2094c2730799019e1c4861080cb17745f185d680c708440328dad00c6019c7f081291ad2012cb2685e12a1a083c6d880e51b7611740fd8dbe841f1e2c12295430f9904a603280d901ae36ec7268db080cf08440328dad00c603440948067041e195ca1a420f80ca034403182111b5a04a40338069076e1e2c37d86eb1b7603646b4964d08ce194c3e4412980d20edc37d86eb2a1a57ec06085d108cd019e10880651b5a01a41db86fb0f2e1bac03386530c9a195c6df84670b2e113a033c21100ca36b40318069076e1e2c37986fb0f2e1bac335866d1cba36ec06c8d692c9a119c32485552cf2129caa3406580ca04a472e8063025208f4b34845d0bc2019c10780d1263a1bcc91a86eb0fde046a033c063047a034498e802500ca19a433795372a92019a11ec06506de03443cc979f0605046e351811b0d2d083e71480d71b0904a603280630252034403483b70df61e5c37584672a5a5934ab1950d0b3a113c73680d91b0904a6032806301a21bec3cb81292a5a558ca8685dd2ce6176a094c20f00c61e64334866f025254dc1824129841e019403180d10f161bcc37d87970f321e44335814f009600ec2f081152a1a551c11e85d703ca4e7c2c6815902520ecc253423d80d20edc375984702de0d94b0b420f80c6019410780d1004a1bac37d8069076e02ec23381550f16385c0f2420f8f3219a4337803b029e54dc1cc8300829f584c6bc80d91c49019603182110cd219bc107821100c6053c11e827b01a2009498e83071bde035c6b883db1bd60eec1f48ded03ce097c0328da7295e2134a9c43bb842201a41db95f507750fa611f929687b70094b068e05050e1faa1ddc21100c61e5c37d80252c1a167470286690b8e16d46614307804a58347028dc701720eea13dc2111b8e018c01d8df0847b018c1088069076e19a4335866f047a37fc13d98530076013c0288d7101ae37bca9b8e4d2bea6204566427b842208f46ff8063020a0c1c6b880d704f637ba183c0690422018c11e8dff2b1e38140828d930a261e5c0a7878b0df63734b278dfd1c16165c2ad852b0b6a32d213dd58f1c0a364cc1b819b1be508f603182110cd219bc13d414f80c60844334866f029e08f46ff827b81b203946b88def00762a7ca9b8306847b018c068814f10d2543410887992b1e381411e81051b26066c6f98287060908f6108866b30a600ec03b804f00a22b9c6b8988101ae396c6f7414f80c608440a7803b1be2371a0a7c23d0422371c03180d100d20edc37d87970dfa1bac012931d2c1a5434702859d07b6053c20a827b2bea396cc04414f80d2380c0a7850d0baa32f42938dfc87b70844012960d1c0a034498e8287077706246f9427b8cd2341c2d4857d1a36192c705423d8422018c334866f041f37fc06c80e51ae237bca9b94cb0f320c0201dc03b0cde19b4723414f8f161e5c1dd855680cf1e6418240639b7a1e2c033840b041e037c03180dd1c4a034c6c0804b042237fc0ac814f0f95019e10780d301be018c6c0804b042237fc0ac80dd1c4a019c20c814e80cf083c06e80df1c4a034c6c082a11ce6083c06f80dd1c4a034c6c082a11c3236ec03483b70df61bac235866b1c6e551418a80af16fd018e03180d12ac2083c06e82111bde39347f04063841e0374069821100d20edc37d86eb0cd6018c2b680670cae1754328864b1b5a35c46f78dfd1c0a382c72682a10a5610f4c40846f1895019e06e80df04221e2c3798dff1c4a193473887ff06aa1fe41cb8e4880c71e2c3cb866b0cda018c2ab85550c1e53341f44063841e0374069821100d208f413d80670aca018c6d6864f0caa36e41ed8dbe8acb01a43358e031b06389c32786551c9a0a846dc8e751c3610f4625406780d20edc37d86eb08de195442d8dee80c718a406e80d30422018c03380690cd219ac4038d711bde37f472682a1074e149cc4083d7189633c444d83b911ae1592403c0690f161bcc37d87970c9e19546dc87ff0b2e) (q (ReplayFast.packedGroup 6 0x743f787f30dde0d9c4af49cf8b6e0ee494f49bd8372072c85b49b7886e478a4d4c99d101650ec4ce94d5148e17bc39f848700a2008c4f8837d135226cca6882e7128224f4a4792dd15ce199c4db84ff137a05746338a212e065e9c4c149bd8686092cabc8982936f291c028804d0c4a2a4c09283d1220926a6027804d05d21ee4195499d890e28d44ce86251352296a4d8c7b70aad26a601180770f6e26dc4d4947d158626c41e2880927ea2af24d8d47d158610942338721136126a6011804b009a01dc50783c1137a2b0c2e189a907722acc3428abd09723fb40d99108937b008c03b83c1141e01cc038807513792716762843b21f926de0398071004601d403b89b728fa283c1e089bda9aa50041dc85c5135126de039807100a2012c0268ac30b8e07947d49883217526c64048abc93530144025929f1fc611dc94c499d8c0e01cc038899d03ca178a4cec607133a012c0268f7b00a23fa40398077134629fc2bc85270475268e028804d09fe4f9a4cec051009a06cc4cdd10508ee442a4cbc04b009a264e0dc81b51ef5178e028804b23e63eac23b91ea890f01cc03881e50c46178c02b8993153228d424389970a5a2b0a4cbc5ad14b5264e025804d13264acc32096ea8bc72b1c5578a4b0bc6121c4c9c6390c6e47ca243c05100961462007c4cd296212a4007848684b7005412d8c96931f4eb428584cf08421d14336866b00d259e41db84ab1c22103a4c4c015275a142c12284cf0e8a10844ea84a702d203ac99387970f1615cc5588554930f4c6c3da86bb27124fd40f5431f863e1e724c0c157114625f63db8578894b129424e870492d71504a0649678e420064a10866b02e2501cad4807f05324cf4ad949598916033c27984ed01421d1c9084953828a0cba486c22f2cd9207e01980df103d081608f802d0106022c10295e92e2d205601980d31029240638d816304964db245bc0990b1a05b2452c68f120211fa451c1572c8121ae04f8c6290730b24a7a829726b25152408c0292dfd1e1e06b80dd1d291b9e3978253016a0a4228fc0992db2558a054c259019a02a228bc51f0efa145a34fc257056d1a1e00a808d048a1f2a26fc71d0d8a1a1a203d28d1e7210dc94343b3abba11ba1d8c309060609040f7c1ef041101fe390874109be1af43b7407d8dd21be414a407b9da601e675b81b31d0d01be381846a80ab062c0bb8ed680a71f6437340418e8a135c3059592807f10ec922403db08a610200cc7410d3d005e3d085fb2a21005620388a500aa1e8400a80172876204400c88a30f0e26044f44019807e00f4184836f002a005c02a8407101225f200ac8a500aa010400a805300320d644c44053880e0154452801500a620242d687a1116e286438892d912b225cca1d89bc80a7015420388090f0d00662d687a10e2e526c4864015802a0064734899a8033015400a8407061600644048aa4808301542038809002a101c02085ff1549010603e807b00f201fc02984070bfe006602a92d900821a141d98015114a1e842038a091336259c2e189732876273a00bc0550fca20e200ac055080e202445280550f42101c01e803f1cd24e2ca1d83090f1e1e6c1b7886b0f961e1c00a897d13d20ec44c0401580aa1f9403d8079002e005403e807f0e8e0b4c03786bb0de200640b582b92fea033a3c3d38b0f1e21ac3e6855d291a0b9473488a500aa1e8420387d7008226a4a1589970d0a5f9c3d484f913461e1c4c7486b9cd2254c01f803d06120dbc02a84070fee25ac45280550f42101c38c886b1303171c4b9495380aa1f944a9840692bf05ac83e48b7916e2b444c38a18916f01543f280410d0a01bc3908a1290d701543f288a5271650ec435878f13d2546c03789330f961c8447b86a9274e26f2451c0551012101a41cc72100dd0156a1d8055107227ba02ac055107239a44d840559312257c02a88b71072228a45bc359080e5a5c44388f7110a0b9c3d588a50fae19943d193f109f220e45778a910f6e01bc3908a1f116e4e9a02ac055107226024afc95f131300f401f830892bf101c39b875506f601543d5835906e22604b4b895f27ae52344a29861152101561b78054930f00fc02087270d1125ce1bd835d1c6525c640d882692bf257c404880b1575257e560880d15dd254e4d8880b133922964a98a6912e201bc39089ff080e29bc4528a5f0f3e4b644af87151cd2264c9c5943b05ca27141b085c906f637424b8c9532f3229a24a9c407101229bc41cc03d007e20e2452c4070082602c3428a6f101229a2451c04115aa1a14577486b808221ac342943b13d1225e35d97de90d750ec4ed485ba6b60a5a429c045296920e61b8830890231c1c388870b2eb22b42403d0391df605fc89447eba7921b94a784773838e06fc85e46a39f56070c7b2469b8c8a1ffa34bd1212a3e42c2203d319080d1a0e2f6959c8ce7571c2c045d5a0765d048954565a3c65c9c81d4407a87627d401f803d06120dbc4c3837115f629d42e38e69136e100e3d097b687d33a94817817920310f6e0a4905a877744a4288901087671c4438c8970876300fc02087070d1253ba1d5c7191ba10c1eae193a885631e8ca4542a78f8a0ba4b9040598b865e2a02ac2c9257d014e0298e690119014e2ef8391009a012c028805500a6292c97d842b155e17e42f38a972c4a) (ReplayFast.packedGroup 6 0x18661b88443304a4efc01b861914a220641ad8a1f1399186601980370072545c54888a914ce22641b54443b04a4f745038371277e1fcc50b89fd0b420dac3d194890b790dae01b80390d5619e20d3c03708862b8c1b58aa1034e2ad42e693dd142a1fcca6a87ef06b22b243968a63103225da0d3c1a70b76298a0d3c36b1542110c57181a728fa28520d3c61915d2110c571863d107e069c1ac93bf101a2b7a31ec44315c600cc01b803911ee22ac22084b3097a12dc56f8a3b0e3e1d143b78a630d8a53a456441a788862b8c0198037007200d40d481a702ba54344bb92ff118e1c9496d8863115a110431e851714c51c962218ae30496547408c461986d62a842218ae3006600e401a9823156a18641ac947d0f6628549f585bf147612dc22088af1086562230cc36b1542110c5719823156a51f43d987f1261a28549f586e9159228ec9c68a6311262a1a1b5c36b0b5e298a1b5c57b08862b8c1b58619143e046230cc44315c60d6ca86897686d7110c571861914c61e8c5648725114e0dac08c48a78efe1df4019803502c6069caf7883a8c3300cc01a8161034e20f44638a630b7b13ecb99444388862ad440585bc8887110c56f88090b7b4c645744443980e186445385bd1476110c1b089771af31d1cb5e49a5806600e4b7d48a7980e16f451d88a9114e22649688d8d134a2b2230ccc070c325f9c2e48a14888700cc01c84b309c2110c50a4c078e221c6438b8ac912ee301c50a46198c3224cc49588f725a2363456485bd147626964ef8ae92cea269230cc7ed0f42298a2dec033007235e456f8d7b142a1c5c30c8aa10b62107422388a9115622644998d8d0b7a2b2455a8d7f8e3a1b1471746199afe298a2decd7b142a16f430c8d7915be2dfc4058ac913be2ba26bfc42b1af6285438b86191af22b7c3a28033006e00e401a87a10b8e1fb4499893111ee22ac43088c70cf611042238e3f159212cc3728a8704da18544bb84a72cc22e326bdcd7b154235e456f8745007201a46bf8719266225da6bfca630f4235fc6bc8adf0e8a00e40348d7b15424cbc1238619006600dc01a87ed126624c44958861118e4bdc136851d1c7e25dc3c28a8726724b8cb8d81189aff171c5314d7b94c618646bc8adf0f4216b427d9733118e24c4a5c97a112ed186630c8aa1006600e46bd8d7f142a1c5c20e8447114e237c6c04d8d806e00e46c1c79f0cf536061b0835f12ee046430e96e5070a0574bf78ae89aff35e456f8745007201a41b0835f12ee4e3c08c4d7b8c3216d455046198c320d844bb46199af22b7c39182dd1af22b7ca058ab510162ba430c93f89af3203c4048ab52b1a2ba24d2d4d113491eee95284371e85005600a87ba82eb00540ba4431802a10c2095c015025535de00a94708ef300543bc4b6f802a2dba6bac015305d35c600a94e484bb005412e42f5802a0bd26b4c0152d6d359e00a939c9abb005498b4d5b802a4e126acc01527fd298600a8a609aab00549a14d53802a58ea6a8c0152b5d353e00a93069a9b0054ad64d4b802a56920ffc01503fd350600a94a49a7b0054a2242db802a0b6a678c01520ed207600a881c9237005448d4ce9802a4cca670c015268132d600a93ec994700549634c97802a4e4a644c0152701321e00a937898c700549624c4b802a4c9a018c0150061023600a808c807f312c01f9251086e491a01fc43d007d312e78c8f17086a3c5261dc4371d99308e3c787cc97c70e541cb969d06064bbc184878f05da0bbc3e687cb02b2090c36786c530be1c8c5f1964302d52f8e00a807101de5c140ff4bc9845208d490c4bbd8526094c128816a96ff1e7ca114afb8f2e1e343c997ac95eb005420a93d895df0504293847728812b561bc8c2295a31be4ade4a1fa93e287a4b9c71912e52b361158ce091c70bac4714acb8f364d12410c0371041247e3d4891e8467168c1194ac18f42544255dc7a13035096e052825a95671e4c45149ab8fc626aa033c7bd00cd2a962598e76953f1c6472c42f38cde0bca54ec73f2ced07a639e81e895231c4ca7c4a758bf24eba4cbc1bd132d29be076968e885b0fcc6e740a9885a02a2308c7bd0c21190e30c864294d30e2c9ea4007808a001a476c61711d9297e0ab87d084d71e8c1354a5385d24d1a50fc3712d490d369ed834c9433579c99b4a138fae5bca000c141000127fe37d96928e1b1c34b9649ef802a10641228a9c939f0d7c64d4167802a059c9e245b7a47a03121e1c04b00a20f0c25485b70c4210ac91749a990122b0a2dbc9cf13de0f0c4ff92e7141629542db89a89413460c7f881bf221d27fe4e789ef13fe16942d18a0093ff273c1e192e7135127d60d68f78939f0f0c4e7804b00a227d455e874509561c0c16993fc93eb012c028895f10121fbc56149ef8786014402589e9884248ba4edc9db0b4e168c53849db94aa16e455549cf87861d4c4e749d5901e2bf24e7cac7009601441e184ab084210ac5128aaf0b4a2b1c4d4c07300e2012c02681e5121e077c48e495f8dd21bbc25543c3809e00741e1895f15fa1fbc3f986e90de226a41c996c29353013c025899d8dd21bc415c495f87862b1c4078af7090f1d1c9d482d30de24ff21e1c99d10162034243895f15e24ea44ce880b101a121c4af8af113522b5c523802300ee1c841e18a21096e273c538495f803e))) (q (ReplayFast.packedGroup 6 0x29cc54a87a109f2146c3d688c927a61a44347820b07961d4c6a080cb00c35f8c917405fa6322b644f08af280b7069c02e805b00be01840cf948d1afe20243028a8a833f067c3028a2d0f6e50c419c419f8ada18145164061834e017402d805f00c2067a19cc8091479067e40489e1147901860d3805d00b6017c39d87a71afe01840cf88090f42285c2e18339118e120ca468a8a86731c5c498893f0fda1fec1ac837706fe269c18bc7b914a5067e3d08d7f034e1cec3d387d50cce00e403487271012067c55184fb07de16b446188c711be4b44414893125aa5d0c3fd82e50dae057419c83770fda0d444f3419f899a1f84ac8984727be067a030c1a700ba016c030805e833f133430585cb2ea6555c94d40619afe2024533405f946e297433387a70e7601840cf89a10faa00e401a87a1062e4c2449f88c700be0fbc1e58a9b00ce182c54084831c7e28442d0800e862f00e401a855d0ada2a0427c851b11864b4445e88290ff60c5c297419f8faa00e401a87b914ba1e84a7e855d0ada2a0427c851b11864b4445e88290ff614bc17283772ae9018603089a1033e53f2030c061033f15b43028a8080c301842ff8a9a80c30c2c0198039006a181454080672b2254f49719661295a042c754812f0102147a02dc05d034e016c303819f00c22684a68893f14ba017e3d387a100be1cec3d393732a6a1a3a0cfc3d1291a2a02030ca5d0f42181c03083cb07a22a042b68067033e2a6a030ca5d0f421e9ca7e805f807200d42ae856d150213e49b394e10a35016e40481a706d618041e887a700b61aa436292d7120a235402f89a70f721f342ae936714cd017e96b9373127e0dfcbed405b9012069c1b5805d1ad65ea44d3805b294225ea02dc80907a21cec3d3805b00c2017c019803710320dfcbed894110c24f4c133868f058a1acc485887086d7523440489e11515067e1f7945d2835019e3db971e80bb067c0d3836b00ce14a43898d8d11f222b420e88cb11e223343cf8629006600e42d884470882269436e84c900b60174030805f007200d45eb851d0ace1e0446d88a1113e131c355868e8b6316842e18a4d14a215b43db944f0c12566ca1b86588a531e7c3898d8d11f2232c2418991034e4c643cf87131b1a23e4465848311e24b44539873b090b1814984441d806600e420e85b1088d120e01c80350b79019e389836b1b1a23e445688f1119a237c241958d0f7e0e2403394950bbe1834a378a3127422a8a241c36b0f3e1c4c6c688f9115a232c24188f1119a10cc01c8035090a14a42dec5c31c7d14a62908671129629cc39d94fd0aee15d4bad852904164df4348936f14ce1aa451384d70ef114a63dc803900d20ba41ef8d6b065655b4b248d9a890b120c314848509935234526448580b60174030805f006600e42e18447134a2f5c36e855d0ace1f4446d86a9113e1a3a241c7810f4e1eb40338a730b865cca033c0392b1a1efc0338a2d151629342e1870c86d7110c1b587a70f5a1ebc57c8a8f00ce26ba1b5c44306d626bc24187a314d9120e3898037007219ec47c88cb090a120c536448594da1c4c01c80370cf623c4968931915f21cec24285df2611121647888cd0fa21aa449083cb0e7623e446592d1007200d4242884f0ff62a3c29185290a350dae2218033006e29b454894e9154e23c4466836b15f218341c8436b8e760daa241c039006a15742b6851b09f22a3a1b5c443070e120c9be869115da1aa416996a12c69067e0d38443033e287498c97e715f22bb43d3870906d623c4466937d099226bc1c3848289934c6457c97e715da1aac384836b11e2233449083cb0f4e4b4439d84850ff6523454785f707a22a9cb878a42890b0deca1d89ec8907082c1ef43ef8b5a16f20cfc7111b1a226449888f9108223c496881a7006600d498c83ef14461e9c39d8485140e120c1ac8b7f0b42202450b84c90ff64c241be898d13764eecb1a815d03b2067a264d3190992288a241c485140e4c64511873b0f4e25243888d8d11e24b444048a1705a6120c2648b6f07451326302860714064b9c4fc4485a632288c39d87a70e22363447892d1114e0d642428809142d121698c8a2305a617fc241c7fb06ee0e6a1f7d3190e22363444c893111f6219447881a72fce18f43558af307de2a8c44997e70e490fbebf387d91162233496881a707de1c9424143efafce564454585cb0fc2233496881a7007201a41e593df0d26082c1f78a3d0c161334aa8986b0bc211c21f7d59108e65f6c1f683ef06ee0214014930e8907564454585cb0e761e9c314805b00c2017c01980372e1e28f49b797db07a218041058377052e030c24284830dca12cc264826d117e25ec437872f058e5d4c9198287240918f6bf393190e22363447888cd10862bcc39a863d114e2ab4ac88a950f5a4e843478a4907965c3a453c7111b1a226449888938b6a2dfa421d7e70e22363444c893111e22334404892107961c945bf88430b6a2a8a421d5912e1e2a2c96b8a3c8e4b0d7c392481986ba1c923ecc033006e0b04164897b04d2092c392d43b13cd18f61af8619a87627ca221d82508861864a4f8a9a8c33609422186192a1a199c3ec9799293e287c4b78acf14ba276439a89008c334f74a4f8a10888754349ee84430e261c544ab4443b04a54340198037088618644b28a9112b9) (q (ReplayFast.packedGroup 6 0x114b3183f729650cfe0a083f70a4e159a19dc5a92d1104b627f8615025a5e9219cc6ef0dee114c9a4966e865b092cbf88887067d0c9e01e85e527550bd61b188e2841f08dc107423382ae597a110c42b25ce1854ac797f88257095c1c182ba807b179431487f71112250c1a7880d101608ccab787b502561fec36f87332e6a00f4a6d88e106b2088419d8bca84431ed4196838726161b0c360891b073500f601e852c82571eac406880b046600f4095852d179504ae2f28943101a00f440582330c520d3c3fb956f0f521ed43a69735065a088496186c106720f8c1c3812b064e096417a43398a5a33da119c339007a17943fb823306d61d04a1086bb003218a42bd941305a636944c3982b0eee595c13983ef2b860e0c5ed8c1d0b4a5074246862287df102424892bc86d708cc2f28943069e50ec08c423387de1d04a1086bb06d60ce44a185e5130e137c20e87fb0f562f041698b9b305608cc5c1441d87de508410c873f0dbe0dac3a0898709be1aec00c8339007a1794169982b0eee09cc20e8b8f17822e0c24685a52839107600c86bb0eee10243a087b52e6a22249b5835925560e8c0ac80f701190fbe1b583390bca250c1a78889178e1eac3fd86df06750dae19c85e512860d3c1b5841f0e7e504cb3a838719b234acbab882711ca2d8445a848086d70dac19c85e512860d3ca098caa86d7504c19c85e512860d3c16983870a160e6c63483590b4a01fa19dc2e715b50ce638f87ef007b18a401e857b25c101fe0b1894311120cf43c28338807b0cec406857b06d600f43da862910160fbc3a086bb2e6a174c65e807f305632d42b992aa87df202c66d403d867617944a1880d069e18a42bd97db101600f466d436b90160cec2f2894306a30d3c66c403d8ba61c841a8817100790cee0b086290af6175c1b5857b0bca0cec1b3880b06e20fba01ec74d00321aeca10807f280e4eb401e82990d390fbe4a1834f023218a42e9880d0886309a1b5c33b06d6203440584fb0b4218a42bd842309e21eac20e945f07de174c5e584438d765c7220ec80d10161074613941316e5108e19d836b101a202c314857b287610742e98c2717ce4f3c4b3441da77e4c3440685e50fe2306c395823317b10fbe314952086d7250c2f2834f0c5215ec3fb880d2ade4efc2eb434f8e76619219dc5e50b42160c46184fb12862224314857b0fee0ce41ac833b0dbe1cdc39d873f06861dfc172880b069e55bcbcc83518ba65ae4655434f89f61684a53972b06050cee2d084fb0bca250c444833906b218a42bd87fb0f060d0c12585d7277e4c3440685e50fe21cb43958b5904662c9219cc673067e1e0cc36421f86ce2d7a10dc21b0d7e36ba096d50b13d608fc10f83e50f861d2cb9a8d770aa25f840968153192e0054258426d8d324c6a134c423076906a605f80c1004a543a02fc05b06c606a41b7837106b209a455f89ed12fe092c02f8aed0e423694019803700721aa43628ad30e2a19e4554826c80bf203402f4269869e09a412589d32632202c4f942698e3200cc01b826d10be2174430889925ee24cc13487ed29721dfc19c931906762b144078af28677202c4048ab886730ce4539880b14ad0ce63d9941f0f960ddc362833b13b106a61b88359006600dc01a836f0352283450e895713761c64125826d10c62104ac441a9806600dc01c803506722afc4f6897f04961c6c1368863108222b40d44339806600dc38b834f0672274c125826d10c224cca5c8a5686731c5c019803710160ce4136824b263227ca19cc033007200d44318841115a0ce4220434f92d2202c98c898486731904a9841a9835219042204269806e00e43888d82834f03cc277419f813205aa02ec7b316e1016e0d3844300b6017402fd31915f101760d3844300ba016c569894d0f4e1ceca468a8f033e15dc2ba82690d521b3440e81e300be0ddc160cd410741017e2ae8a6d09f20b0402f8a4285831cec1e886011505017e4a6881d03c629b42ba85770aba1cec3d38d53058224bc105805e858300e401a88ff26e6231449f85170ff616842ef865e84d329b427c855d1ad626bc133c605024a1ab4242419f834e110c02d805d15a61f44a468a8f0d521b2c36686c515da1f343c787b9135e1cec4a68033006e0dfc2428941127a21849e992dd125e4b5c1058a4300be07840cf82c1059225fc387826704d20d6448a824b13d9067e1d083a307060d6464d89ec80bf1d4c0468d4109b2032c15c87031a39016e02e805b034e017c98c819f1b562a520cfcd6b136a0ce43d7866714e613e43d087d5007200d441488c3293a146a02fc05f033e4c6456c419f8d52069c98c819f149229cc3d08039006a0d4447f93d3118a0d3c4da87b90f9a15742b6851b09f22a521a7c7a10faa199c3d78339122213e41a74351a5ae0d3ea468a94833f4c6435481a70e6a067c01c8035069e23fc4628a730f9a20dc3d083ef0f6e2ab454a860b0856165c2d08e3e869f069c01c8035069e230c53987a107de2ab4305948d152a1eb471f84830d1e168451183cb001d0d3e3a981a725ee1f341a787b70f72217c54a89b506725c34539434f8f9a1e3c3d287b90d2226d4105834f139e27ca1a7c033006e0e0c12b8915069e0adc1ac983113090ce61738618833f253c36686cb0d521cd401c80350aba15dc2b6881d1aa6) (ReplayFast.packedGroup 6 0x11450e4a279f8a06d47b5458589fa1612511d1ad228a06ac8684a1f943e450c0e59092943f07140df90ce941b190431f924e890718c4241498d941a263250ec0431ec90f6e47a83da942f42840da9168935320344d44a1584962b5213fc27f2e7928460a28143027642b2240c4811dd91d3e025874e941b28340d681ab1ea928367fd81bf1eb1281e0f38e80920f226448381b9036a3d8a501c8010c4127f63ad90d693f33c743ad8f1693e727cc06d80e31e2d27ce77680df2359035606a8f9901a63bb24f3c9e71f4927b606f80d91d1123861fc88e093d742dc0e691f293cf26f48ea49d9836606dc7e149cd829204f47ff49bb84120c124dac04b01ce0232262ce79098a3efa4d7d1ad0eb646d24d3d0550eb6413a4d2c241060926867cc90ab039a46ca06ac0db01aa3a2a432c8650ff5264606480fa931f0c549ab4887846a17a409f888692d3050c4b4498d9eae40440d98ff88147096405182b88bd317a4161498981ae3e924c3cf8f130b06cc84f482187ee20824bfc0431ee525ee06b80dd1d1125de0dd81b3222925d60dd81b3201925be0d98ece92d3051c09d90b892cf04f40a5900892cb038406e8eee92bf1d847a6495d8ec242124abcda505a6570a4a7c7df0fc218824a6c6eb0df611aa4a5ceff225a06148e642398472252c11b82292439252e11c920f045a48b211cc22b047208d490b4949ada64c7439393488a93152457d492f84620cd2491c64708b6110a133c7a904cd0c9e27d832692370fa40c8892292233e7488f81bf215d242e0c081851d350fa69fd83e8920f426489081b31f11226644c81c5035e07047b248998d2e06b40d58f6e863f14ec18f47738d461dcc0d581b11ef5224e44988988d47241c3b986a2920f3dfc84681cd22591eee25989070f764a62483c43b086a3cf2482ce931eba05fc7c744f189e233a417083a086db0db45af490182ca372a47dc4fd0bf21602394c24d0cd21ca438248f98b5a5d0c9b094b8802b012c00a48f5828e052c0a6902c91e31bec37984aa8577027c05282ba91cb1a04988937a91c703a4b1684a12d7d238642a889b1c291db607c876d082e13ba46ad5592b4123360ac85788ee706b43b948cb89f222c2464cf83223606cc84948c5a00e40dc0d98f5c856313e415848c38e6e22f63d48605260122c62e282b0915f13e43d894bc915b406c890818b1db922a68ec907102ee45aa0f8c1f10445229e5838125167d2286090891d035606cc7c9489f8ec228e244cd12d0c8245fa449c62f0c62449a443c14502923fea438cf29086e49b239ac17d02ee422a2c1c6670e6a160a432c7ab0f4e1ea45d14863a2f619048944861a2c6459c21b8edc90bf05fc0bc90308e9f03ac046461f8c42187c3a796aa90bb070485e471382be058460246b18d621c4c67785f91a09213e42791bf0c7646f2427c6410c7e49a2421c8431d5a038c74d484381be036c81b482990523d4c75981831dcd20a6414918703324092414c17f030e422a413c5bf02be077ca3c4819a632311a202c37108091f6627d92ce8f5f013c11f808c8f07077ca7681612e2223a2399c2e70ce51cb612595ec8e4b065c0c8903c89b31364269808c8e3f1bbc374804b00a212c2389c5ff2ed914a61c1816e88a7114c77991c5032e40c2229c529031a114a241c6410c7e4ac2202c7f10dd64c343f997992a1a1f7438787130606120ca5387d130be090c369802b08091c4e3c782ed30be1f2a241c70f2c5e228c0ab802b0f6e0824241808b0ca615e2387d57f0612228c3e6470d9e6641a40c591cc8d5b0df435647098f6a1b4a36bc16116251b5636a87610eba460236ad1450eb6452a359c75d24a5160e1ad85828d5b1ab45dd46b18be617b42f38ce68d5b0de460b46aba44649b4905851d22151a7637886e91bd11a6601c803700663c0a348c5ef11e91a3e2f68125110519ee443976e8ce317c42f68c8e8c7b17ccae8461982c60c9a2e9c18b1e5116f685281b31f2916c639f87fb2fb60d3c3d58ba28b4b476c87d81ab22d9160e125871b00a5110639d87a7274e0ee405888f111f24b4445687fb0c5e110228ec1e71599146e155848b0e0913261af8b7e82d326244c7816880ff01fc58b83830a3501fe98c8b5d00fe2d3c264880d16b1132698c8b5d00fe2d3c405979916b501fe03f89750a2e13241ac97c4899301fc28d84c9070e2c2203fcb5926322d744048b5b00fe147228dc51b2ae61546b07851e8a5361c4830451f87be07ac71e451b96124c645ae851b16b21cdc4068809169e2d6c1bf851f0bfe181c3028b49165651dc5a0451fa7ba2c8c59a931916ba2c243d594bf0a3b60945a4451ba6322d744ba979916b6202c5a793250a2f078c0f0851702ea15d432b87788a2f078c0f081750fa113c6aaa87d089932cd4bcc8b5b26322d742e386d5291a2d02263c5ff06be16d40b194d280ff2cd41be81610bfe16bc27d94eb259e206c584894300fe0d3c1ac835f16ae2d6c174866b0f861f74181879d269e58bc41b4431885e10c2242c0872c820c0a241d8130411120675e81b31d15114e81881911d4d111e0cb8eee87ab48ec1c196c48427467418a90aa80231a343588907113621541ea80110425110e0448e088847090c18242d589b60b54065895f0ee90ebe20983af078910769a4966687c700cc06e93b486d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4042571c18703063a6a569cad315c640da569cad30316063c7a44ded806a50a26f5cf5f1d2a05fc7c94353a5e60f341a94bd79bd62f5c0d881b7214537ae89590bb038647ea6f4ced31d72070c77f4ddf82be05846054079832601e26eed5f92a91325659a895f030e1b525accb59254925764d7895d031e2cd2539cc8722f9276663f85af192925de4bb9708826729cc0994805900620143c7951293431d84496497b831601e2496c92d134103564bd80d4925b276449690d49ba727046e996eb036e2ba26e9cdd3037606dc0c78f549ba75b9c0cc96e89b9f06c40d68ff696b311f47f64b17962e05e40bb8ea2955b27ac3b0805493d727ac80f8b59224d27ae4f58b5902f23ab24f5caad206d231646289eb0316373a141c2832de9374620a8470875b09cc1d684aa9b9f3b240d98e929b9b37344d74d3f9a7e43426e6c95f031625726e5c027195937165e2930c9aaf355c1d04dbb8b1a2f126dcc76115410bde17b80309b6702641a4816a9b63066c5d18183223d36be1c586969b5b10949e04d6d8e5e09e4382405580aa505a602cc6708e25d4c282841117011d7e4d786d5180a05dc3af4d3d8f321e5c69e4a679be235b2493c9270baa05f40c98e9892f703844bd40978096555c04b8a669b5742043b090509b5305fc0c181811e61325e397829293131ba4bf944c5898a26224c2cc971b5206b44c24da99f1e06ac7ba4da7990e427c7c78da58396459a643cda5190e3dd26d2c1c5037e43d26cecfad225e06fc85f4d9b9f7645040df90cc9b1f43a47e681bf22b136367e090d3037e451a526cef9033a471a48ecfa10ec224745264aed95e62bb48e54c8f81e21a1a511c9af0daa06ac51189fd8ec227f2511c9af14461d746474d7b82f605dc835474f8e9e1a5a6bbc9af0daa05f459a49f9804a033a4afc9f90eba257a69fc75d2219269e1c9869692bb269c3ae895c9a3b02ec1459348994b1d8401f4b359aee34fa52ece290ec239b249cc93914ba06b40d58f70930f23246bd8ca51a3a261a48ec91d166a40da3a7c2cf0e9d0a0614096d29aef1d846bb4c8f991e1b526c1c7550cd619a49538aa49b0310142ee491d923a29326bdc761119135de3ad92569a7f49443ae92b49a3b06b40d587611ee932963b08c969193232465281ad03563da2652cf99037e42aa64bd0b71f4a06fc8934c8f835644323afc9a70ebe2572485d4872635175648585d4949b45f4840817723e127d66528d9c923b063c0be901e9143293445089f51239301636a89af180a05dc3ae9084990f07047eb4c078d860232552ce31154a1d747124c05a28a413c0bb91ac97b342047a4817f22f926be8fa89ae97af461c0d59112978f06d40dc8f6c96e3126c4bc8b7116dd2e8e0c7819502fa40625b8c979093606d45744b6fa176072c7d44b61a3aa42dc0e0912696bb2d845ae8ea10322412a5b0d1a71dda065c81549bb805626ea592c263232d25de4bb8b251ef92d760c5818d1e2101be378806e95f35a6c5a7442788e200a4213923695e72bcc57c8f3102f245725adc189033a3b4a579c17b032a2bca5abd4330b3d07c698d81f106092c8e0ca81931e592a865508b570326063c7504b1396262d6c8134055964601540bc8ea096b7062c7744b5982ee062c7704aa7954e3d7a5abcf19031641425a7c6eb0df6119a5a4c6eb0df611ba0f7c30303de0c225a0d1f124fe06447a44a678f321e5c5334b3f830244aa59ac183224d2cae6aa8302826742fc8ff81c3225d040e081813292ff01144bf4b25836e3fda526c8a12145246e2c785d6850729340db81ab229109c614182709217249c81181791d610fa648d83e912165d748084b2380aa405258bced90316405a589c17702f23ad2584d4191a8e363c69f81771a852be60c9817d1db52bce0c88ee495db3bf40c2912a95d33b340c5900a95c73be40cc91f095bf42ec8ec81c122552b6e6e98ad99c0a37cc0c48dc691e3578c4784ad588425aca569cead03264202567c18b031e3d0a550d1b1154240aa148c2ff05212b360a49354959307f405d4ac5a0c605dc8ac4abf8dde51ca55cc6e92f09284655f8a1115723a6c0ce903a957f2afc0c8818d032a3ac255fd6f7031e064c7524ab983365bb477e4a119de25bb481749cd939a284255ad03f1e0205fc8974aad82fe3be2554c72f08d92a9e0c5818f1d292a8e07d9642954306647764a9b849657f239cc7370e710a2601380a12ba909de1448276952b012402380431f6d2a1e01a803900663aa24f9c9f3150d2a460da81b31fad2a3e8de8231232d25fe024897e951708d41179040942328447fd813f205927ce07089f2950f27cc07280dd1df100de01a803700663a72540d1a92366073c8554a7394e606ac0d8911494e7429c0db918a94db0c4c18d921a920f0c4c18d919e8d2f241c34b49eb93d63e92533c115190d298e0e0911e946328c40d581b1221528b60228a2c94bb3e2c0d9909a94af06ec7b149bd9eea26f487a4429895210a41f54a31a2fe06dc84f4899808a28c2262c0e109891a5e34b88991efe072c8464a51862242a24c4c9890989293684981b121a929260d581b5036e45b24e6c1431399290e1178235232126260728988947b027c5374a3b947649241f9924c94770ffc1fc9242946f205441695529463012402390c6945b011c0218f66943b) (ReplayFast.packedGroup 6 0xc7e18f87b7080a156a52bc2f3012e1d5422592e311211a8e3518fa3216a06fc89246a38d463e340d9909c8d4706b40d58f728b7b1dcc35185bd036e295a04bcd050ae61edc20c80971546371204bc2f30f6e34146b98243012e371471e96309b8b025c6c5c5410a7635b4179409785e61edc6b98d8b1b8a025c4c34dc58132359a04bc0971c12392a6c5c2f30f6e35cc6c5838d1ace027c49687611189362e17987b7155a35ce4518e471c951a2621094328b9f45c40d590fc8a6f15cc3db82f30a6e36e4473831f863e0e8229bc7271a0a1edc1798d730a6e0e344738d6700524f6c9bb855b0b9e3714a01816e8a6f10141798d730e4e115434487b70a6e37724bdc17712f535ce2028d729547359c04c8aa29ae7341436685730f6e106417985d70fc213fc4518d73136a396c4c34d7395462ab26b7cd6f1c1a37240e38d729adf362c6f381bb1add362e0d681b11b1514de29b8df90bae1f74bb94df98fc25dca6eed3510bad36e62a0853b1adb10140324aa39ace027c5514d6791ce208c0b6816b06925c822adc55b09fe175a69fc5731c4534163db87ca93fb27f469f438d8f6e163429b8e70871338747068dc9039237e2179c2f30f3201a41c683b707122a946c18b4f14ba126c9e28a73ac8e108a4eec0ef2ac1168e24a89dc8a5313fc63342f38b461edc29485410a76013468283a1080a0e242b981fb25a6583c71595432aca60ec1798d691ce235b2294c5a3074210141c485730f6e15c40fd81e501de03a45398d6709fe5d9c2948e571b72373e718880d101e31c26dcc407194a44246d9c1cb1fd9359e1c484050b460e840fd857303ca03a4539836302dd29ce6c6876114e534161c48b350b4610140fd83a0964b3be459291ac8b470e541c487b70b461f8427f88a3123a396c681cdb915a5168e1ca840507121edc08d8e2b11462f1448e431faab20c7c09743b187260ec21edd43f2ddd050e0a183da864f168c193477382ba1dca480c37b120124be0a2892e84ff1da413f46718be619c2110c22125c50b563a382d4902b010c40a49538462254a630c0ef1bb930160888db291e323c47164ab382aa4f924b3c14312cd27b607189ec91cb090c47243398dfe0ce2033c56d00cd22963c68ab284d7171413543258e8e0c92401c73d11491fae2f387ea841f039410746e78fc2359a2a5cca109723182294c7e1180a109c72c43898ae615c43aa83890a524b9c1ba9597080a0d5408d880d100605841d08bc51bc114a6275854b1c7d0e26202857307124b9c37385291b9d200e68288091a0514a6b07811b2b2e0e8429488029b9f1b9c2a2854107124b9c2b98e41080a583c08d9597074255b45e28fa10eba47f46e791889cc343e48b581c32529393e7de8f6903823e0a6abc80d10123342373c38925ce10143db85732b2e1b9c24a84910ab6140c6ab46e78ae6565c202838925ce046c3db86e69c6f0d1c1d046e7914205bc73883470a6e1b9a70ece1d036206f46ec4e1d9c9e06bc6f34da19cfa381c0d88de29aaf046ca928bd690071754aab8da11bfa381a373ce612dd606f40db90f8871315c43aa84eb13ba152c71b838909fe387463388030dcd30fe8c882631ddd2ba6734880d1ccd200e1a38d568dcf1f843db88a30a82177c27f8c670fc21edc411816b113a101461f842501aa27343e586e7054e5dcc5508757100661e457491c11dfa466c1318a430bd12ba657481b3154d39a673f8bce900720344048b53182a2ee43d593008dcf1cbc373882f08dd0e263aa8e3713ba10143db85731cd21f7c737880307120e14c1d8e6a9ce706dc0dd8f789ce3389c0b74e6f8a8210141d083851cd7046c0b788a09cd31d5471b84051cd2046c648c6231cfa32447034e698f6e228c3aa8e370ae2152c1d08bc50ba93986bda91fa9cbf05f40bc8d5e9cbb06c40dd8f929cb71e744118db29cb3208c713816a9caf4cecb858e27113939460e7909e98eb4d2463a4e1da5ce38742754e4986de3952715ce2b1cdd391e3ee88a29c831bd437f84b09c7f5a6c5a44a99a0f645dc0bf8f4293b7276c52d8ac30b5a2a6271bc4151c6703dc2794e3198be20246304e2f8d9a5612715c7611c55277607689dc9c5b1bec37984ac9c4f1f8ca734e259d7206647fd4e1b9d1206647ac4e199de6098c8c94e15a20a445434690ca9c270c4c18890c89c233f941fc8fde9b575cbca19859a9adb36ac5ec87612dbd31d66b6931c959f10840fe49d580361ebc6b549a99352275456346b3a4b21acc95b49d993b2171c2da8c74887710ec9598f53086e4a8a521ca43231e08c48d24927959e249a707c2872646020c1044e09aa1a1782701c66d0cd61bec3799850887710ec7a084351e9510ee21d843d254137fe37486f1056d37f60c781771bc536c66fe8db102fa064c7734db1a25a061c77f4ba3974636c48968195230d36c60bd818923f52e8e8e6915f02fa4a1259fcdff167e2e8c81d817b20452e8e5d1818920212cfe6ff8db1031a2cfa6ffcdff205e2e8c8334dff9b62472c0bb915c8e6b37fc39a912d030640f239ac735031e40926ffd187211605dc8fd4dfd9ea6461c0bc91fa9bab4bcc1e6835696832d040bd81951bc52d06721817d1ba92c8e720817b1bc129365a08b2314992b8e0cf8a10936f26dc77e49279d56064c83d45d58baa249c5718ed30332)) (q (ReplayFast.packedGroup 6 0x15cc2b8803b05e635020d2c04d0d2d068670c91a882e71bbc37b8774825b11343ba40a38e425da200bd31906c6005a029c5c72a362dfc03f401781461edc096857106b205cc1b787cb034a1aec00b81a1101630f45998bed06424dc46658ccd049619943cf873b00a625cc66082a7172906863db87cb0d7610142ee8cd1188a2ce45fa8cd919aa50bc125871506fa1cec0298691198e4b9c63f401782e615c43db812d06de06943e586bb0d5210142ee80a30ae60d640d087a110160c841d582fb002e4b9c23d87070fda24cc49593d311be09acbb8915119f909ae62d892107960b5200bc7a10fae09ac5908c2f0e3225cc00b8b7b054e314a135c7a10e2e5dc43f6807f1932345c499824b2e4506863db87cb0d5210142ae81a118be2d4c60a8d1b049609ac1be867b116106863db87cb0d761aa420285dd0aba16ec0d0837d083e4b9c26f844118a9137e27d8618883f1edc3e586bb0d521014272942f083e01fc653824b09bd107ea97841e89cb1edc3e586bb080a31a45938c350e761e9c2f7930088832d2c68384411a19137e38d8690883f32ac2208b2c87571b1436886a902ea5004bb88a0e85f72f54bb88c0e83432f6c26f8c1d25ce54bc5f34173814604b42b987b70e4205cc3e581a1275213940ba880b14b505ce096850b0e42028c2b987b70ae20d640d087a106de1f2c36886c50b8e1d1c9d484e5002a05d43d78297057205cc1bb8387048e202c17d82e505ce5c845838b890f222eaa17dc3ab0b465ee20d0c36f025a1c8420285730f6e1f2c0d089830a29068609687b7080a1f2c39094070a16028c0d08573083e05d44d182a7148e2b9c0b985df27ee5daa051c363014506960b882fa814710143db812d02e2228c2b98571034a17743db87cb0d8a1aec368836f02e2028c0f883870a3d028e3a380a30de21d9c6ff82b9072a178455185d481471d1cba793a90146565c6b385d4834b15cc09687b70f961c840d28a770a29069609685730f6e06941b787cb0ab6200427295972fd2316448b4801af9e04b22adc7b70ab61f2a2d1c71100fd156e39089f70a2b06840ba4327804e5ec20d2c12d080a15cc3db835919be34a46158afd06de1f2c5b386c502ea092c699815f034a31c4135883f2595069639081a189ca4ea2096c363064e04b40d2803b06de0682193c12d034a0d8c01d840519b634942dd8c6d0bba309c1b78b6301620c9c1ca952d0b463ce2193c4051a4a0e841bb8826834b10142ee803b06b261e469d8cdd18de1e8438b87ed126624ac45588df034a344c8a88363185106966378cdd1a4e4b9c65892f5300a61cc5b283b7171a34c2096c363034a00ec1b7812d03435404a82880b18222d42096c36f034a101401d8c271a4a336c5b185a302be17cc978832727ae34444a282a7069e2f2c0d094d1025a32ba0d2c363080a00ec69d8cdd0f4261e43db857106b21574614815f06de1f2c5b2855b049652e41bb8931125624d41d088c725ee21040ec834111e606940d1878505ca2f3405581170a2a5c841948423076e175c530847089bf302c2f2892918150bee26f868505f6514a3c8c719002d107e362817513b6291c56b898314e22aac0b994650e7e107c4b8468798120dec5d745a386fa309a2adcd271a7630a466e8b650b725e2a2a5cabd05e72bdc4058af0807700ec17987551bad0e36a19826e85e70dc41794367871a152c25d8c3685e700ec2d1839307320d9c17982810ab61774973849b0ae61e442a0868716e11e462548545074d04562b881148b4700ec1c9839905e61e449ae947b287a50cc2ee907d0936324401d828106ce168c3db88a28f2300ec179828107260e641b388010a7e15043c885dd0fbe5d9c4518b709003567c3c8c5dd0b4615ccb07868783f21a5a2d1cdcf0a6e12e456942f380760bcc2adc57100960452179c57100760e4c1cc83670ab6150429f82f310021a5c37b86e9306e5a0c236455b80760e4c2ad42f385e600ea2add59f05e514de29b880f101a32ca29bcca11012327a225c29b054a1c121d3d6eb1ce6444c0d98ff486cf1d5401d84151452112c1d3836728fa05ba225c75500761054ae28393073228a42108537074e1f74395844a874f0e9c01d45378076105407c81530a8e0134343444b84de1a5a1d3c755082a57141ba82f3935204562b98d40812f071c7cf403b812e3f843aa80972b961064a6795d9011a1e6453982f3080a17743aa82f3012e5a6c20284192b96533caec808d007639242eb894d25c6112a01dc2f3012e5a6c3aa8405299e55846c58ddd0f2e1e6408a83a7129a00ec53343a7883257643c587911026168c69e438d897a152a04bc2f3012e34141d3838d0f6e35cc20283950bae34fc3f084ff2e42208c6b380271bf238f4565967f052d0e9e20283a6891f459c79a817f20d90e9e179809702b21edc6b98ddd1a7e1504acb89dd072a0e9c3b083d7943e393a1d3c905190e369484f431f8ec227aa04bc0971b020bca04bcd050ae61edc20c82f30eaa14dc04b845b091e1b4c1d3838d11ce359c9ed8695063d0e9e1798db91a0a10642b980970a6e1d5424786d30d16005417987b71ae611544098521127223242de853d131a27344bd8951288e06fc8928ed3223a0fcc1d38235102a226c1eb448f85e61edc04b845b0eaa15cc2258a57071a239c6b393db091e) (q (ReplayFast.packedGroup 6 0x47ca490c1c3039242c2482c63b216d23ce31d912691bf237c0d781ab21e9237e8b381b5213d21ae0d781ab21f520560d681ab1ed91fd6a3f8a168d5b1ab48b481ad1fb11ab60d781b91f210ece4ba8f6080fb01f437587f50766046c35886211cf50ece03e93c500d20edc1d986ad169e5b345a446ada78a1e643cb86690cde5ddc50881f92fa20c021d9d3c50f321e2c35683032b9e07e203ec405287601f214fceff12de3a5a051cfdd21f606cc8ed407d81460a7c03e83b30d625d1c24243b380fa028c5d143af9ab60c0a03ec07d02dd0a3620684a880fb028c14f807d090a10ac41b859680fb0a7c03e80a3107e24a494291cd03263cca03ed7c501465ad414f892900fa0ecc242842b0b2e1e6c2839577075e0c0c0b58ad503f2027c22198192b9101f6a5094c3040e5c0c35b86cb1aaa5c1c146807d155221acae243b3ad6a2054212872f07662aa240ac32123f64a140c88f528d5b0b741d144858c7a33bc3018ca081471014051438188e61892051c6210702121405187e12aae2bb2242c38101462284b248b3e87030e04a1d86ac870360b4051829f102a12149cc83810739121614f80a3305a121440ac8152dae20fe41f836106be2c5241fcb5306b6305240ac10b2c922b8a356c8e711e512161c1846788822dbcbaf40a38236028c14f87e112420c842128c670f361e3428385050d5a2cfc40a84852c8258844178089010220fc279846711be07f241fc83f08de2624238872723ce12344a8483fa63a009cc2f867f08ce124c9a446ad81460a7c19084250e4220fa13ecef1030e447a051c9710146057414f862527321ab413e85c7120925c647386210b2625663dc95808d5b5c0419042eb8d5a5ebc60b427d99da34a46928bb90e6e049491e819503263b02051c11b014621a449482eb2d3e0c0a051c0a32afa09f41d149298132067cb8281051655230e3dc920281472484b6695b92d821f84aab8595053e61e405189050b8e2d4c6768c1511863492490c29f06421f84aa8862486430c8462f85c519a124166698d57199d0a7e14f862a90bb050442e429f853e188213bc27700d703cc035966890bb053485643cd829204f486f406b879a01aa318c85d22590ca63c4879506510a7e3f98631120a0a7c65197c50fc225342ce859b0f1a2cfcb2080890102110c279849312522bb4c3c85c10b76248439b8bf5167222f465e495183d61a9a494d2352639241614f97c5167e18c43f0894d0b3a166c3c696410112020422184f30e5e124c670429f8c625f1414f80912d9a28440fc945108850a7e14f863091e7555c04f981d14210a7e14f839c91bf009c265c72730bd0b5e4798904853f5f144a687e1053e0e8c22587270886237a14fc2d72f8a25343f083a301f218ac99489290c4a0b3c225829f0e62132ca6c87d0929b109421584ea85af0b5c1ce49298926189216bc2d70c611ca63a98728924317042dd8cda85af1f84490872f0c560e8c3128493069a03e416b84cb021604140ad964492435f1422188df074524260799562920b521406248f386fe031246fcd4f0fa122c609f90b88933095c1c1890881471c8423397050c4a1d1405184ab2cf65d8424c483f8e8e1b9a413c8eb0f99168e38c85a2902b0c04abf879b08621672400d1f7221e06cc7f847d786fa0dfc5b94791a4e6064c8e24639a17647a429391f68c6b123431246318c6a270a315c62b0c6118de04498068c631e44316863123ed18d631b86390c6a47ba3b8c1052f2918ae31587708f234ae431f91fa8ee318d431c91f88ecb3eac0e590bc8e3745b4839817f1e750bce3a284cf05e6142a38ac9c110d21cd237ecde30d23381c0bc8d608cf7414c0c58f1a8bdf2a9c7d4455b80d61dd229ed07122d605fc79c44e589ca40f477f817f225914567a5908302fe45fa272c4e5204a05e475944e5831605dc77343ff81da25621f9ce1107fe0fcc7f544dfa2265cdc8c344b1838a072c851447ba12a3e140d9911c883f107c56f4441888206d40d98fda888343e40dc8f78883f107c0da81ab22d5107e85181af21f10eae3a284b081c3038406d8f1a85bf0b7c8d880dd1df90b7e07080db1e31018e2088dd0802f10141b180630f6e005c3e586d10ee21bcc37e86eb0ae615c416f8775002a0ae2031c363002e018c1d593c52c8e1e643db81148757177400b80630ae215cc3db83ab0c2a1f2caf38799299e56ac27983051c9225321d5c01700c61e643db93512c8e045618295ab0f95018e2b880172bce00ec0318c13199e349468085ad0cd2346403483b918ba175c5a78b4902c637841b796cc80c7005c6eb80170bae046c7148e39046a018c6fd81df1c09018e03480390a420d542f98e7b0a8214f431180631b7e57cc7328473027e0fccb51842c802f005c169811485e709bc255426b809601442544115807609ac55e8115002d09ae202826b05e6005c2b98571075613fc65a807111da268c20f8615078613b43b28c6706964cba20fc5710ae6005c13583ab196a012c4d183990b1a01344d343ab8236175c13580170ae615c41d58541073232d4025890f11410eae00b826b0236175c2b98571073232d4026804b074d0bee7fa81ad230d09ae202931904d50bce98c82f3002e15cc2b882df87320e4c65a804d0096007400f816b0d2d0b6616c82df01190bce202826b802e) (ReplayFast.packedGroup 6 0x12263a2870509121dd223dc47b1be63e6c0df90ac9be706b40d58f6a9afb58046a38df3032e364a6b8c0a70b2a05b269fd5d71af9329e84081971e91113622d844d194d17be2f789790372072c71284668bdf17bc69f8e1a94c738c471c8a63215d218e6b891b88c5b18b44314d71862a4682129c027003a00941298d709c8f0fa42c68a109c7f425c0d98f869c7306d40d790969c63471487281ab22ad38b622e84ea9c573d1c0bc917a9b17362c8fb4e2988ba574a5b8cfcb21ca06fc8ab4a8b837e3a3a493c6372b2d22c65b88927206a066477b43cd948608d4545822f02ee44c20a5c14b079a22c48df4e238cd61f8421595269c3b04140cf4e1981ea5e7a207c40f08424f7c1794def87ae1d846d34d9582c2057c6044ab99b2a60fc6f744ab95722afc2554e1385561292708c5b522b915563db88370aa937ee839818b23b5246e3db891a9bf346bc31d91ac96df1edc3f880170f9926a626b86588a9726a42a54b139dbe40740c59124900f2dbc4034ab596262ad26e8c7b7106e155a6e2c017281136e6903923f04c63ce26d2c6f12609362e0bc8f4e9237246c2aa4d6781e2359a6bdd1bf03263c926b9cd73032205ec75b4d739d7206148464d6782525b726b1c0812d0129b65368e1321c134fe0c9818f1d051076079841c98a7496c8a981851e4d111e62996db088d343e27f85530aaa1f046874d3d9ffe410c18d90588ba7174c82f4447888e46da68ec22f046a08a49004d1b9e2e45140bc91ac91eb08d447a4ca78fc65d8a4b3cf41031641e216ec96705b9089e8c6919d044e463a562c18b2005287e37d8a1e85172b14814427984f20a2c3824b5b9e62329c8ae4af3a55e4204288929e95db5b3c576818703063a8a576ced90332405a13ecaed15e62d6c13e4d17a242060c8184b599a2e2d6268ccd19032a063c8004d19afee43b268bc47508f23f9a4b4c47713b10b764b482dd02823fea670ced10316403a5b7cb6f1d5e05e48104b6f831605dc7714ac5958a3a7c0bc9012958b062c0bb8ed491eb08a489c485d96de2b120a1c14311ea33820a5c14b10b934362008d0c9a0b34148574ce1a37e05140a4903891b3100426088d919c134361fe9276846f08dcba54cfd99fa47222b8c5730ae20232603d1c522ae05dc83046c18d82301a683c04700863ed2562cac5238d294652890ac888f111c8164d05a002062c7604cfda0ca062c7974b6f96de05ec0c6901e96df449c0c0903696c32dbc5b045d38ba6470a670c4010acd32ae941852721dd32a68af906902fe3cca094c0f10252552a653c17f20cd32860bf9086993f3bec0cc903899334a9429391089923421c8fb818b1e9d12de25b97fa990f20344058cf6985f30bc5a643bf8d960efa2fdc5230a5643aa1d5c04b00a20eaa2fbcc870bf617dc6454c87992618046714c6f9e1e46940c9922898bf317c637819302fa3b5a637d14702f23c6262fd11b2362061c7764c59adc231640c9817d1db1316662c911c98bb317462f818f02fa405a62fd6c720b9317688e91c1030640b262dcc5b20ba47040c58f2698b760cc0c781931d4531660c38eee98ab5b540bd81911dad314e78f9057236d30f62ea834712f130be0588c56983b15ec2274c1189c21c842364879abb65f6a350d6790951086610c86c30d4121ce1b782db07450c76173946b10e60c72009c01310f1303e52f815a8a635dc4654431989f20f443d6893312624f4c468970d25ae5d2418c86a9293a14c25ead27d24f214948734a538f421e7c5f74551aae6294c2a84bab8a4a148c8814ba387a2200a5c6c2d32cad2e26a5d86d31896105c2544b7b80ca1662529c36f14a52c5e3da958295bf2c5c56f4b71924e47a25b7cb6f02f6060481f4b6fa04e06348974b61a2c235ec8e74b498f620b9c9f84b39a3e245f40bc8f48964f518c7024b21ac1237ca58ac1572e252bde4048c128bd308d42f44ae386be1c2c3d087ec915b382c6d1818b1ac5217e456885f1de605dc7534adfa05a3bbc0bf911c8cf719ec8d947259e96420c0c591f28e1b1c343928eff031a3aca4afc6d5135e05e44af4ad79e1e062c8244a37808628da56ac2e728b52b2e8a48f1b02fe414a55ec74504d61dbcc3e87788edf1bbc37b876e95534a3c3b09240954f202460b440b881615e2551c30314e71e3c3e54a678f1a1f2a52bd15720c205fc7954a29945234740604a2988ca31d250fc7e10dde1bdc21296dc8c63447c0e190ae8b4b18c42d24a178a4a148c85a49dd924244840e7908c85bb259c4b49038845b0b74bdd4011845a00424edc03500663a92479c089010213ca46fc8df16c112c62588fdb21f206fc8b544b189623e4c0e08f788feb1fd489491d7038242e2435d2ef10222caa364c86b0d9243dc0df8fd88d9307040e28f768907120c36444298852270c0e08f7a8c5b18fc4794483890618b2364c48323f218bc8f746c78d921b1c04646ad8d5a475c3569129038a3e9a435cf9122d2072c850476b89161dac1374429838a270a146c429051a592a214c745095a592c35d84288c6321ac31849c39fba45b40df90fa934f461c88981c11cc126569499111038246124c4c4130f5d25ce0a08147200525c653780292d4d25be4ca8125149d25464a881af30dd25468b681b91f2921ae4358a49214a06f484c49298e16537a316c63b0c5a)))) (q (q (ReplayFast.packedGroup 6 0x5eac61440598bea16a40af8c81186e2cbc02c8cb28b5312e463884b9188e31445c28b290b5231aa34dc23f03e119be2118c4a8cdb06f40e88e6f1f3918f6051955701c518663038605170d17d65f484b917b90abe0de89dc812f025c15781c9037a07447bf42af812e254489681c51f55025e15785f5012e44822fac1b103763e22157c95123b509e6b2685f70b79011e13c80470cc109b62fa861881c737ec79d40478c52176c2c68a87100e27ac200814318462b7ca7e87cd060a09b41458047045615a419a887d10fe4ed440f80e31086144477a4279855e0a1413c83a2850b0a14b69427980d2176c37486ef0fc209e4398867f1cb61f32157c5db0fc21984304858b0c7a0abc1ce82a507450abe2ed87e10b1618f42c6964d05020e841c382af0bee28b4335c4c5130a24e44c383fb1be919a660f977117ed18f603494f32e9d186671186a08bef04d4b9881368bbb0c64a5c45a98632546a2acd48d1b8910a60ae842889e3145c27844ed8b8e2b8a260c1b1124111be173980e87ab17b42ac42198e9a08621e6c0e5113d0816043820485130a24a54436b82820daa06cc0d915dd0ede30188ae86ab16a430c42878b521e0a0fac36507a900461fc801083d31254b2d41778ca6558200bc56d002d059e03b807109d9053e5f98b372166331208accc718fe33640f48cbc80d3053c6de806902b2565c6de806902b2053ca0286f30dd61dd40348dbd029e1e2c334866b25a607d2034c0690f16059c1d18dbd022a055c0348415029e005c2bc4115822a39fa0b3ce4d0f9504563c58799022901a63c587cb1b7a053c20c806902ce055c2bc8dbd029e1e2c3cb87990dd62dbc00b8e772e9a019414341679b7a1bcc03494ab06aa053c0b38d7d115a005c701863c82cf36f4379806929560d540a7879902ce005c18141679c06551c31e8d891c16368c0bb8de51b321302034c1671b7a053c03483b70df61bac1e6846b08de2dbc00b85dd1cee2b6a237cdbd02ce055c20c814f0af10f366de81570832053c3c586f30f3219a4375866b1cd615e464780170eea0c0412192a682cf36f40a7878b0de6059c6be8d3f1612005c2c68dbb1405059e3cc86690cde059a143c11b16462b620b3c423060a0c0c1438208829f01a41db878b0df61e5c3cc86eb02ce053c1e68dbd2c8e583cba685f70ca611bc3f7844f1cf636fc0e18de08bef1e643cb81670f160f346de96472e9a053c03483b70df61bac6a1865108d611da1e6c14f02ce01a41db86fb0f2e1bac1e6859708de34fc6de856d0cae1fbc701844f1abe388473d8db71bb636121e6c167029e36f432988ad0f161bcc34d83550ada194470182110f9615d42bb83cd196a375a1e6c6f30f3219a4375866b095e108c369414f80d20edc37d8dbd0aee053c08f8025079a17dc0778657159117de1e68dbd0aee053c0b396471cd615d42fb8af901e621cc72a45f7ac1e59342de43cd82ce36f40a796472c1e15b43298a5c829f053c6de85f7079a1bec3cb81670b2e15dc3c5865f1212243c6ae87cb0f32108a2fbc6fb0f2e059c0a785971b7a15b403483b70dd603bc32b87ef169e2b24b26844f004a361473d96cb1bb50f360b38b270e6a1bec3cb81670b2e01a41db86f30dd652ac3f78355089e181c9db89d8829f36f42b685750aee059c3c586f30f2e1e6437586530ca21a6c7018355029e36641e68123121e551c64784af0bee2a942118d828bef17dc7058d89098306cc6e143cd8cd636f40a7878b0de6194433495632d82020c5ef81f5a54e1f2a0a7c78b0f96059c6de856d0cd619b4c2786510f161bcc34d83550c5223c4701954703ea01a432989f507f610cc59085750aee19a4375866f186601340988c8f004a12bc55c814f1c1e533c1e684c1263a22fc12f886f0ec20b1a619cdbd0ca6059c2b68a5d8ca2380caa385bc83eb07d43038d8891e31e643cb81670f165d3423b41679b3e059c6de86451cf2350a23bc4050bb5059e6a38069076e1e2c37986690dd636f432295e30aee15d432587ef169e580cb268167191e23c422787751cda39946c28a5d08ee30ca6a3cd471be12c8659096091b8e06046c94df19c9638146cf8069076e1bac9e287ef1b7a192c5a7964d089e2c9c6f0960f1be1392e70294491c96067c00f8069076e02643c586f30df636f42bb85750c96323c564824f299e1f2a73fc799060538166cf8e7f1a86351e3228dbc9a87350c6a38e05030e371a73fcd9f289239e669f8e778f16591c3e64d9f8c9a36f26afc6fb0f2e59cc2278de11abe05fc6cf40618ea6018273ac07700e213d2735c01f1cd539ce078812930e937d6464847b127208d40a4803914712d065a08e071b9206246fa4e6f9eb2065c7444e5f82de556c9a64d7b9af649ba6a1ce5f1bc2064c6a14e6b80e6047a734c49b0bb22282733c02b023d39862c985089cb71e3c1824e5982e65ffa72bc49509d538c64a78e30825b1c8409687048cfb1c74390867d2bc21dda3b8c6f90e021bc43b84e3982f23c320a4c1491c7132867a78ca12305393e2c485d69c9701a41db96c12d9a2d3a724c6230a52189262acc5506260c4475d909102f242a262ace1b062a3c248d081792275230662a88c09c7304fc0a690b89c6318849cb86249c4b38940e081b52239389685681af2129386e8588ec302f242626f9d85b229d) (q (ReplayFast.packedGroup 6 0x1a41374ad980d260ea56ac06930790c960348324957701a4b544ab980d25542552c0692e3129660348a58953701a499c4a5d80d2489a36dc0690db5208e0348822949301a4b204a4580d2556250ac0692aad280e034955e88af01a422b450180d214024fac069269d2776034931e937701a497c434d80d20d32382c0690e091e76034879c8767011c2d087d909c226eca1d948d29fa529c1d949bb808e1f6422e84550c8e50ec26e84cd0af605840b788f1a812529c15a83ed00b613948968ee7230a45d48aa917901b606441fe804922be2b34469c2ff046244da3ecc57b0bb516065c88c37303e2fa21d9c5ff1012160416b83b28d0f0edc46992d6808f4c64023466182c25e8a2c0c16129ad103e4048cc4808f523403480470b96198431385810e4205c428587452b5204a42074581808e172c33086270bbe16842c0943b0d0d1cce399873719ee309c48080c48d0f01a4a5394fd0f9a1e243d286871a2a34446058737260255445a546878d0e1ccc3ebc7370e7634d2399c1610fae247c65e8c010fb22e9a343c16119f6337c5e78c2b29d654ec99086e304961e8c5b395791a65160602385cb0cc21684a1d85df0b02529ca7e86b710121a1c3cb8bae8d6f33246738bb3181a19b61bc97aa8b03177c2c094a729fa1f3416b80c50f4a1e5c66e8abb1851160631385df29fa1f343c4858110122ea42ef86270b0219b4c068cbe8b0313f440481610cda16045ba8b9d103624d4276466d82c2160440d89350cda0d7c27696bb0e6519b60348bf72a36554458e404791e2011a2fbd64d0bed00be014802f085e318a140c1cf1a0901663368452808f016402397cd2b0a54a202cc66100b2176c30586090bbe50eca7e82810fae1adc6138cf7018a32bc0af87a905ce1cfc43c81a906b260b235bc069008e53f42ed860b0c12177c3f087d12b0a54fc35b870f06b20dbc350428180b253f42ed860b0c1250eca248d3b185631c467d8bcf19660a040af81250972583c84f495184ae308c1ab478b8f1619aa472cd130bf233e202cc661008e50ec02c88e50fa10a0602385db11ca0a0202cc5db0c1618243f094490bbe168402c80692c1e1f4420995852a7e0f0435b87cd005200b43d287b9023e1c3c040835906de033ca49869706ee1bca02cc0692c1e1f4420995852a7e0f0435b87cd005200b43dc811f0e1e02041b780cf130a1a5c1bb805919ba30a4490c91716c923963e688270f1e0dbc4728304808f011c478c6610c1a176a45fc1b921b51da6b608768915b0d1c7e84769ac9a02fc06085bd004a02040984707a6be618a342c15f2f150a46391824d059a0a44b46466b99f617e468a45b18c0a320a298c161103d0c665168cfe808f198402386090bb5011e03480470cc205c418c85310bb6162c52c85b08bef17dc34b45b18cc2176c2c5860b289219842ef81710d0a53f43e694a72f8a1e3c3d287d1285e0d6443786a90a721da41bb82d3275219ac38380c3117e22b447885b117065ef45ed48ad99ea2d14bcb8c008b6323c42d8894111ee4f4c96b88ac91e32f9c5c78b2d02be285245fcc711a722d9c5e78cb318561cf4173841b02be2a6a456ccd9274e34aa298c8ad008d0c6602385a10cc2176c2c6860b0b1622b403481710d0a0c6452c92ab29fa19842ef81710f9a5f143c787a50fa20d64437889f0ed20ddc9d487070a62014c49592d1069e16c4618431980d205c452c86610bbe1c5c95594fd02e21a143e6878f0f4a1f4443786a90a721da41bb82d307460d6433580c3063214c40299771125601fc9688917069e0462298c53112564b441a785b118f514c63f68b7f0efe294cbcd8c7886331f44354866902be22fc02983190a6122fe65f8b3b142a2e723b4c06907421a5c3b4826e915b19842ed858d115922be4c68511127122b69dd92ab05a6095c3a383830eee0adcc2e8cac863324cc47b87d10d524e9c5e18cf3063234b244fcc3718a231ac5c28c65188e0edca308b7e90df01a4b07983b026e021c4dd486580d2593473980bf0eee372c15c4843861604949cc90bc903f448c89384371da51e5e3cb8d0b18120d3c3ccd2df139d1e5e56a83b397fe04640b0873b123d0e361d996e881d701a4075838c8f1717fcbf547838f065bc40dd81b71eed1e0e5d291f88ebf027caa6466d8cda1c32398c36f29fd18f6215973e850319842c68280808f011c3e8463180d218f22fac27909c90a063af85f516c20a0455a45f58eb61d7c42e828113d5173e31881b1036e425a0d4cb632602309a023c1a9008d13062d284c113ba292484c45a98b4a277452481bd1c3509fe8528ecf02f242f20d4c0690bb61f8461186610b16182c306858d0bbe583ca9e85a1287606a4180839d074609fc22541a980d21f343da85390f4a53f4b07835905fe0dbc0d485cf07421a5c46f82d105420e3438385f505ae389462a86fb0b522e4237dc8090fad17d66f986f318aa016406245cf80d20d641bb83930cd60aac15982ad0e0a226438386f30bea27cc7918d1b179205242f48335164a21f42e796231c551bce35080c50dd62d8c657976b184d1bae2ee815f05ce5e6c9f087a118f917765ff8b1b02322f942ee8bf28d431ce44048865127e24f446892dd0d42326c08c8c0117ce0edc5fa46a196e62c3c0af8a448cd725fc33545f580b233e40628cdd1a76) (ReplayFast.packedGroup 6 0x18c430284491976245c4398b42829f011c2b6940d0c8a1ed42bb85750ca2350410c874d103a053c2de80fb11ce05bcb82858f033e56fc08896510a02528a0a7c74d055a26d406586a72ca261dc016866b102258bc27240c999021e842c040c1808e15dc2ba8d41263203042e581f3008e15dc2ba856d0ca21914314887302de503421985a101920e841bb814f08e61084c35875301961784253808d309e0894016962f139a01544f58adf0ec212fcbc98334829f0ad40a7870b10120f240b0827f11f22b04597414f856a03140a7879712421772060c0470aee15d443980c0867b139402a89eb0ec20c7ec3b8cb10c0633e2060c3a107161f9402383a1019215b432285db0cd6613c328856b018103261ac83a281830ddc06081f32926011c32287e50bb619acb85856d0ca216840648d370f96299c37787a50b3e0574b60831f0d6603142ee946b27ae24dc3f687a107b90c7e22980c530ee112418f97ab19f1032606081f3008e15b4a0687e50bb61f8432886450d9a1f1c40e88a329261f942ed866b0fc2168419e877b0f4203241eec0c50dd6337219ed4930fca176c33587e10b421fb449592f7019203144e785dc863f61dc66e40c98ed203ec0648d5515aa0c7c14140c183e6011c2bb85750ada194432293190fca176c2d0866b309e0e8c1ac83a106ee15ac335984f2e16503406087cb0f4a0cf435980c50bba524c375889f19ba60841d9433d867a1dfc529815f07b90cf6a4987ed12564bdc19e89af036e27f2229c95f2c8e373219ec0c519361122060d4930fc21aa4a5d86d30f8e1ebc06082250486228c44c89f3060a27341728d5b02ba0f7419e86ab0ac2174ca13961487bb1e843cf8a5319ae32e443c8c78867b1fb449592f7067a112440483dc83e707cc35d80470ca215d42bb877888071ee457c9572855f169415784c087db142458c42b5856a0fb42bd41f3808e15dc2ba8cb507420e0cbf380470aee15d465a86510ef20e8c0b887c711461b44b1a856d0c8a5a2c4f186a903e20dbc1ac81750fca176c20187e50bb6168c6d285a10cd61d1c15c8865019235541828ad503e6114c22e879f197213943028cd688bb1fb4499892b11ee4bdc33b8bef139e2e5a229c5a30f421fb4499892b11ee4bdc33b807f08a60f744e78bc288a7114c30c85f488a75a5c08c8be10d0e2fea201c0cb2d590fb62ff82b487bb19a45ee4385870a35e21e4ccc917662d342018c0c870b296424593e884ff2fdc8598b3a84f3529c08c4047880a011a0d4cbd50bf632aa06dc3851009011e0238647292e036a0d3c1050ebd036ea0494fd008e036c0d3845304f2172c3f08647035213a427384d71a9a308c3e8883725561b141f683c909c216443f086472b0e21bc1ee41a9808e036c0d3845304f2172c32387cd294e1e3c3c687a50fa2105ca1d866b2c7a09fc610980307460e84439835906ee1f5c64686a1035109fe2158bf12732137213cc78b29fa33943238bb1024a0dfc35b827908ba1394b07827e8d6f0494ac7939910863b3c87d8191178a43ba229c1a701b634542e58c71008e12cc22984d7291a32cc67d87d12556180c20d86a91a7216a63d68ba288a75024a7e81a719f6036c68a85cb008e191c5e7812508a632ccc018603026a09e485e958f03f216a2335d705005d069ea4681a68b6308d496483328b533b3c0c5900c8af7181c2d842dd8566146a0d3c047034e1f440b887cd0f1e53f432382dc89c3167c59b83b52732096c3b8815a85bb13a40ba86c50ec61d9c27887d32b0e146c1b1886f02b616f40828b20834f502406d81a70b960b744048cc519c61384a7e80c489c319b4a1d8c0885bb53f4a1d86b6834f011c2bd81a705ba168440480c506fe1eacc019877294e1f4420b876d287621cc1d1949306b21bca229c83717e210ac27043dd8b3e122c2de428188a60a04386432d81da499a0d3c0470af6069c16ec7d10eda57920d3c0470af650ec32383dd0766069c61084ef0102034407681350f0616f4b8281f907820f9c16e897f150e1dcc49683a307425a441ac8377065915864b391e4865b08d419a888710fa21b4b1193b5058a15841fb8757188e32045fb8e5308360cb22bdc0470c8e176c215883717e253f4270d39909a650ecb8287d118461f34b1e84dd89ba056c21184d889bb04143af92fa889b38dc1d143b3997e33e45d48c0309da4f344e7427984f217d4b24827e81b7011c32385a107661f6422a84cd09ba138422e943b281205842bd816f089a0c2c2d48e4509ca44b48c291751dce4554b07803907fa036c0c8800722be234c9e545a98af619ac272960f070e16a2226c1610af61ccc478406980d211325a2c0691c25094e0348252966f01a48f6441d80d21072096c06902592cb60348e308ee301a43b8448980d21222094c06902512ca60348d66945301a45144b2780d2594a3b5c0690ed525660348958964b01a45fe42f380d20bca035c06900d52c8e034958084ef01a413b4b2180d25e52225c0690895156e034855a963b01a463a4b1980d239c2584c0691c4d2be6034965495df01a4b6e427180d209c2571c0692ab9252603489488a3701a428d48d580d22352387c0690e1d0ce60348338894b01a425249ab80d226aa56dc06916310ffe03483fe914b01a4452498180d22602153c069054d228e03488a284df))) (q (ReplayFast.packedGroup 6 0xeee17b8053034a5f9c5634053834a1e5c1dd8053133d0eee025804d034a1a5c1bb85bd0bbe1464028805300322adc1a7893d25ba273c24c89d680a71e5c253804d009616f428c802300ee0eecb5683cf1142171c02998490fb20f1435a8a6480a71464025804d0f2e0eec1e788a10b92171c2de86092d5a129c028805313f60f4400c8a64879f013402585bd0c1201c400e802300ee19142e58e6b078202ec4c68939100e25ec288896f288d0eeebf38519009601341dd88a10b9216d450543bb809601342de8647090d06960d283cf0a3217043cb82f7009601343f289b9094e077c1dd868d0f0a36744c586c515ba1e7cbdb838313ed1f964058518834b012c0d243cf8c520bdc28c805100320f3a3ecc609149e0f445154797809601341c386968e87013c025804d077642440d98f808777013c025804d0f2d0366314804b009a16f4253898d1272057c323864512f627ac40f912907763dfc06c908c8dff1d0c3824519809612643c286ff0a325e644f846ff880a260a28cc2f70a32101457e45198a320e1c02886ff080a00643b68ac315ce1eac2f997968dff0b4c025804f0e8e0ae4378940b048e14641bb84050dfe291a3e9ca672ad11f064048a928f4f202c1654797a1523e5c0df91188f0b0934166874727f91e06028804d251643ec293929289a31344523477b80a2012c29381b31fcd1dce028804d0c0a444c956852725711dbe025804d10011ad6028804f0d6a5f2233bc13f0ced1db620289b28e97012c02680a3132e178a37fc05100322b9c33397e7291a28845498a1312825f6a351c80b146915be3a384be801b20cc42a800d024d1466027804b2f0d0afe027804b0e8e0afa268c3d115cd0a56126828f052a0a9409444a780a2012c02686a285ef1efc3a18613009601d4169838b2951044608882f702d508fe5ac8518802b15bc3a5950b272208fc26897e102a64e6c25380151c82151a253c4a70dfe2b62268d50b08324e4411f87c10e965cd43b7808d0d76005c3b680f909a24e0c1d1476f8a7627222b7d50b08324e4411f87c10e965cd42b784d9011a1db606584a88ce735543ce45ab8096014413585ab1ce916160b284fd05ce0de42c287e90ce51d8e09291028e9b10acb56826f28151cce32484528e1745340e190d88de7279c54889bc8dd743e4761819920051b76074979e8787453c86d81bf1f89059e0b383c28b47027c1ed45478b46151ca0646b78b8e0b2a085c10b17311aae0a886a1a95a5a140974695882e020449d8b3711e6248c24987048cef08ac18a88528467005c11944cf906e133a24fc695093e14e2334c2fd0f39196e24a83fe88b3105c3d7435582de5c141ee965086771164bce4253ac1a32144098e290e46094a0b1c99b1ef500f60b18355007a1e043c2881b06761b9436e888a8c83078c0f0808c8b87170ca60463189d22f7a30cc8a1068e5b5a1a8c35119bd17eebf3844e8beb145cbe245dd82be30322e7c7530e9a4d4a2d3d10b24da0c5491145a58c8242e22c2c7b10b09168e5229368850b011c32e4129965204a41424581a33e3ecc0d990c48aff2ac457c457b808e196a216c3f5086e15fc21644cf8b1a2c643d987b70c410bce2678a5d0e421094ad4816905e62b4430a93de85970b2ca1d8bec85974c642c082cb19a651ec1658cd30f7e169c65b85730596334c3df8b95024a169c2d185a526e20d7c0af89cf0af6425c9eb81d9126e1fb40c99587074656e476045a78b460b2c66985a50fca1efc1b78b9516665edc0fd98668b4b1e7c4ef8cca85970b2c66686bb0f6a1f2a165c5a306be1a2c39d87a70b4e16945999439059633022d3c5a306be1e9c0b88a5b0f6e1f2c3e686d10d8a005c451857103de0c0ca1282e52f3631da2d2c8bd196d168ebcc8cd08b03160466742cb8e8e1f84391822d1af229641c28abb08560e1c165458199a610146ab457b8af6177c302949719a515ee1bc87b1024a074c4238845109621d496e8945278611bc9e8820b0dbe2ccc3fd8a6919a514262848405189d14262bd80538b02142450285172c6a14245bc87ab101231342d18bd305ce273c1af93d72f3624dc61684d70e8a35fcb5e80531871168e4048c4d05a620246268509140a0e0c28b83a08b03202462645098a1215ee98c8c508a1310142844573826e0434c4545618b4e1faa284cc4f10163122273c19d032a5b9a270c35f02c6384226ec7b70f9a1f2c2b981748983057c0b08c0c897f369415c445d88321dbcc3e44538c8a011a1eed5bf09521d2cc2743c98ea652c21d9c5cf22be43bc0d591cc867b1dbc2cf40c981922392060c0470aea15dc06082c19a82579213fc5011b99053e27c8a7504ce233c36e94c48183011c06085770aea0e0c16040c98bfe181467140c1808e03041bb85770aea0b02060c14f03e6011c2b6940d0c8a03049ca87b50ca2168440483b304fe0abcb2388e702de18c42e5860301921d2cadf809f104605aa13fc0470c8a15dc2ba856d0ca2350410c881d272a0864a0687b5067a239c0b797050b1e09fc07d892d033e1d74088850112ed09fe3a6827e867b503414185bd0ec2032c4da8a31067a3804451427f855a032cb2886a6829f07cc023864501824e542b680c5029e30a466e866d19f1053e0f980470c8a03049ca82d70ada50342bb8575029e0abcb2388e702de) (q (ReplayFast.packedGroup 6 0x12e404840b180a2013464c92ae8123292c4048a4680f739ac00c8051009601345358a41135a2bcc092987f0f75019e00c8a97151a20242028a9280af0064029ca8d0f822a5a010c06700a60084135807300e2012c02681e50b7a39ac02b958f02cd019e00f801d00ce0afc010826b009601342de86552e8d019e00e807100a200841e480bb00a609ac039801f009601340b685bd0caa047c414405380421c7c1358051009656dc02680530aa601c400f801d00f60f2405d80910c26190c0b685bd0caa61ec06d8397072a019c3f88293016217e42538a0b0b922aaa058c019151a28145448a7b1396160c4b14091803a01c4028802100f60f2405d871f04d6012c02680530aa600640488a8d152e17fc53d8e6b0162374c2e687c081630144026855300322a3432a87ef0f810246028802100f60f241358053009a18145128a770b8a024432a8bab255214ac887409180a60144025804d0f06285c291852503763dca03dc02100a201340298553003216ac03d86050bda2b1a03dca7f0be62a5a010c051009a014c2a9801900e601c403b802103ca13cc03d8091090629fa048c6030bda28d203dc07100ee006401084f300e60794028804d00a6154c03d81df14fe08ec51a402180e601c400f801d0096013404880bb042200841a585bc8043024403b801900e213bc1088337047627ec00e80bb00a6007c025804d004210a43c081a9214a3b3c0b580b112b61a740fa41a980a6014402581cb08d1008603883370422007404880bb00a60144025804d072a06a401081851d9e06fc74b4021866e084403883970046008400e801f003201dc04884ef047628fc1c1816b05ef45fc3b091488477014c028801f003a012c026823b02c6149c7f481bf039645e417b8780866f084403b801900e202442778051009a014c2a9801f003a012c5028a2f151a058c25c8fef037e072c8bf895505ef0e0c0b5421180a201340298553292e121a048c051009a014c2a982f7012208442fc86031465084651785fd14f50246026804b003a007c17b816d00a2014c2a9804f0422019c8c290a522f244fc7ca85270396270c1c3899922a9019e0b0815f13a1015e7358051009a014c2a9804b074e1e0c1c6818f0a1e293c8f585272179014e028805300ae02441e48066812301cc03b89a30af1019e033805300ae5644243805300ae172c03b8073003e0074ad8816b084a01c40118075012207f41e2872708da0da4c1342f7803e0074ad882bf82d6084673592c08123014c02b85cb003e0074ad8816b1cd601c432b839f0e29019e02b88ed3022186a02bd49700a20074029807100e60134025801f02da16f40f283c90ca6195c0338057149617f455740679cd601c4039804d0096007400f816d00a201d403b84df1052019cc13917922fe3e54048896880cf0144025816103062584519405380e601c4028804b00a6019c0f286570ca610142548a0114420afc4fd406780a6007403880bb00e6007c025804d0b7a243c4d1850926322894302834a80a7007403880bb0032012c026805300ce09ac73a86511cd6374a033c053003a01c405d801900ee13bc026804b0b7a243c4d1801f003a05ac19b80191cd623140b3821108924c6425c8a4a80a7007403880bb00e60144011804b009a01dc0f286570ca6589420284a9078210ec1089319009601442548afd1496172411f401980e2014400e8023009601dc02980672fce02ec1d580190c9a195c3299415047e0f044fd843b00ce0bdca4684878422292c3018a96861f072c852401980ce014c00c8655090d006600f801d061e05ac00c430f8096126200cc02300ee019cbf3830f078239ac00c83ab003a01c405d804b009a32846f588810a22408c0df900a861f019c0298519291a0eac00e801f009601340b6830f096205841ca878522ba129c1b08962894f0144026918322ee149c851430f80ce0bdca468053075629ec557830f0ee50066033948d29fa0eac028801900960134b568a4f145629944b783bb87a2440a1d5c0672fce14642e385c914010c3e3278486857f171c11f406780e601c40f2805280b3228c181405380a6243c28c80590b4217042e385c9057e0b2c500806718210afe28c80590b92171c2128a0080f7014402691eb217a47e42f1830e80cf5f9cb01405980f601640298519009601341d385910756019c15f83bb2b1e39ac1c686a3003e00740b58051009601340b185e30e9606cc0c688ac8777007c039834b823e059a15fc5f30c0e28d2033c07100a200742e580bb1cd6059c033821082cf007c00e816b0096013414f838d0e1a062c1a395b480f7014c0398071003e0074025804d0b1a01ec0b581672fce02ec2338347023e391a0b3c5190b92171c03d97e7140101ee28c807b0b821ada03dc0590a32202c03d80530b2a007c00e8a0f15b605aa03dc0530b1a0bdc28c801f003a012c026843300f605ac0b38a9b08ce25b41b0861880f71f9402cc053003e007402c816b121e109456d405985ee012c029890f00e2007c00e816b0a3228942e480bb009a01ec233858d1cd601641a582be834b06dc7cf407b85ee014c487801f003a05ac28c8a250b92012c0268785068e262c1b083db0b1a5b5a029c2f70a3201c400e804b009a1e5c0d28053158e0eec05d8a250f0a17244c588a101620f3c557816100f5) (ReplayFast.packedGroup 6 0x1f145914219809e2062058d78f00361f14b24404f809e20242028c44809f013cbcc8c42809f013ca1d8bd0809f20640588c43044e013cb1a8b76809f013c62080b1291a30e4302837d069e24f496e89cf188902c662282cb10162062027cc431032013c5e88897188a1aec05887a683e7089c3bb866305c60b8402840b187060b4c11d8776809f225c622880b0596089ca4681f318721ea40278b7706f602c2027c2270d76086c3e78073009e197a058c227112e31143a086bb045a2c7c1ae824b2842082ca09821905a62ddc3bb88950162013c0908c0e85f30dc417c83c908610be62188371198e103c1b88cc707ca0d642438cc92fce0be44958453089e1c7423642f9890e33242348b3106e20f941ac82f917d64bdcb4b83cf1725121e17c8beb08d22cc41b88cc70f7e2e4c9e893d7126e0f941ac97e713be113c236cb7f198511a61b783e488a75f9ca4687f706e20f9417c8beb0bb6113c0b7982906fa057c8c3916b0c4e0e4ca05437186e20f961f28431a63233221f2c43107920f9466344318fe610142eb84050862332466380c1044e103a218ccc701821ecc70b43e5875e103a17cc2f9071e332217cc2f9198a10144048cc685f30d8c1f282f912290f963a3838325d20b4c15d816c879f331c20782272c690f263d38cc6802b0f9400a40e181c246cc06e8efe878b153431a41118ca2011a006c00d02210f0600686728777003439943af801a17d21d5c00d08a50e7e006857a850b00341424373801a190217ac00d05e90db600684dc85830034160434b801a19aa0f9c00d03e5011e006804681830034060402f801a00ba19bc00d075d0b6e00686c085b300342b842bf801a21ca135c00d0d8d099e006886a80fb003403e425f801a0b6212ec00d1655096e00684d8847700342784227801a145a10fc00d04b508460068af483ff0034b4341f7801a27ba0bac00d02e907d60068430835300343bc4167801a097206dc00d1ad1036600686e6817700346ad40b1801a3562048c00d094502360068d5280f70034aa14077801a354203ac00d1a9d01ce0068d4a80e300340ff4067801a4b32030c00d1a81015e00682da80a700346784051801a2072027c00d19d101360068cb4809700346514031801a3222011c00d18c500860068030803f0034046401d803a241c431401d94a242c200cc0190c7e241200cc5a5220d0036a1d800d00320074202854a803b007c00e816b009601cc038800d03ca019a006c00d00c20084038801f003a008c03b804d009e243c6b8858d0c165354028864b1cd60f14564821080a3535400c8071004601dc33183c509de1cac0d4404f809a5474006404d801a0184010807300e2007c00e816b00a2013433180db099a02ec027404d80420184006801f003a05ac02880710046012c02680770ba202ec1e08e6b12720364403898d0a22271a028c6451cd617549ee9602801b0184010801f003a012c026800d0c961914028805302d622847358091167e02e44c3405380a201c403b807300ea609c030839e80a30084006864500c201cc00f804f823e007c00e85d5042205aa006c00d0a4201ec030802100a2007c00e804b009a013c0b6862700a6228432389e9009e012c00e801f02da018402680530bb62282029c061009e0034290807b0042189c2d08663099a113a027c07b29fa0034030801f003a012c026804f0b4239ac04880b115fa1db45388737024a0dfc27c82670a1e26347fd900302d60d1c68c404f804253f4006806100a2007c00e804b009a013c0b5858d08ce1dbc31c83470ef639ac68c404f80c2012c02683cf1141003603d804f009601840268021001a2284029864500a2374402b4053804200340258061009a013c45086450c8e01c400e802300ee17342e880bb078239ac403898d115e25ec52a85311401013e006806100420064038801f003a012c026807702d6243c2c686090c16119c1a3804f152607d45af84ee809f008448780190c122a3403d8809152d0036029806100e6007c08f804b009a16840398071009e007403a8077131a175459f8183031e609c05c93230e86423488b822704be273462e831503ce07dc006884c80a7059c03d80210032243c30480528423012c02685d514220d1c2f741678b42059c0fa806100e601c403a80771cd6175459f8373304d07d60308021003201c400f801d009601340b5890f0c12182c5178a8d03ea02ec50284b90de60d1c52641f5803e007410f816a82cf00840b380da83530db427141678c16183c2668a7b0b66281206dc01900e201dc9ee84ee80f700843068061003a007c0b6804b00cf01346d7406180421934324864f00ce5324202801d003e05b4025804d00c212c404880b114e216bc555406180420144027804b009a0e5c6e880610c4d019e010864f0c9219340ec860d0c12182c033852d1cd601c4028801d004601dca7e807b012202c4538876d0b8a288406d8425291e0f140fe40db824a2bf4028804d0e72134491e8183200902c62e3880914ed024600c8a6b0b8e2bc203dc01900e2014400e8023009a01dc058807b143e2b241e2948f01b6024452089ad15c204941dd409181221d6c4048aeb14ee1a1c4dc40db80a2013426887630ed901ee011807700f611c45c0975280f700640118077078201ec50d8a251012288203dc0b100f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4147618a15116e3874c2b8440815f02bc09481b703763b0c50a8f6e8253028c50a8f3a815f476c8588ef3039a28547cf40ad81d652b40488105006604a4022813b015a591c0bd91db0012475c0e681410a4a3e7c2b3809f11b605b40d0809307c6034406f80af1502499c8ea829d154a124422d85530a1106868dc823504562a0415091a082f700cc0ee81db036e028c9499261034205ec11a822b24820a8490f41a188020fdc9478a3d251505ee0228381279502b609d8091295a03ac09480ad032606dc94a40ad812203ac0bd813b295a04a40228033020a239c8ed80092372591c0e6813f045e475c7cf8525013e024c0b680d101ba02b49338a810ea610ac9738271114d04ee04894ad01d604a40228033027605ec0d08009237204fcb2391d703fe08bc04993b5024a0cc2117c23105fe464a0ffc0d301be3e7cb2791d4834305ec019819308ce593c946964724be0774948840105fe2b34118920682f702acbee8790827704142c68e5f2c8e133a094d0b10322064c87290f92c8e133c0c890e5020a43ec0dd8f6f013e0d8c0b540ebad3a0246147809101d605ec84c804502522accbcf8e191dba034407b80e9228600cc6d381a10d920504200813b0a42024c11a914e82770a3c0758129012205ec25c81a129925e7c07480f71b4e1b24200909902823e245598edd1c32450c068862508e604ec8b28a030f6a4cb489d8229146d06869cf898082770fd476e8033008a050419f852711ae024c11b88d9113608bc8b7843310c20f4c89983a526f504a6048817b213203ac9cf92d3051e406c09d8a1501de07fc251914f0d92121c30f8a1f0252459419f852711ba2e7c43f8315125e44ec899935904ee48bca5b412981de0a3c50a84a3090e187c9cf92d303fe287c3e88837093e16740948a29073504ee048817b2132406c09d8035008a03ac76e81970332455c8b58399229e450c11a80dd034203a4ab091690fa2094c8b282e122760c549ab840107fa459c8b1845507dd0b862ac933e84a704ec01a804504a506860488edd01d6406c0cb91570732450c06e914f046a05ec84c813b006a01142518487052e06840ac86c90fa24cfc8b2825387ee612a0d0c09102f64264075901b1dba065c8ab8399229e0a5c25184871f12450c11a813b006a4e7cacb848f1bde4dd48b2933f0af21f420bdc0eb080a0244a9581511732079428180e903f6121c032916a81d70244147912103ba076c075960f2036217c17182e1006a28546038f89012e010c243896b0bee04d409b86ad1b5a118c0438081005600948b18a29017214441fe935b228623d441240eba242077414782af0d2e426450a8edd10be00cc0c891571be605ec07583f10cb6260446f84010fe905ee11882ff226503ae0228acc81230244129885f295a0f0c8dc828f04a6024442f84b9295a1a5c1e18ef3030e4764075800902f6298c1eb8033216201140af813f08ca464c118835326c60684a4c43538d2e2494150835281d7037406f91a923aa1dac72b849508b603aa232c2ff10bd0f5e17e885e878706ac0bc8ec282f706140bd8ef286a731545b5425381221014129960f2a5605445cc81e50a0603a40fd848709a2019494a4253a73e0a3c12980e92f3e0794ab084bf02721c6c32d848f06a601141e18ea71e423cdc01a81810802295c1cc8f13046a03941c08dec87870114019818502fe037c52b906f20b20e64200904d28d208d41c0c12501250d4e801817f1d85094e202939f051e128c1298033030e06140bf84b116e20e641e183d701ba08d41c08f6f2006010cbcf8e4f130203dc3648c231b4e37bc3ce94c9029a0d4a1c0c3c307320f5c11a84a3080a4e7c1478045037e04fc7ad979f1c9e260407b86c91846369c6f7879d29920d4e2008cff0f6e0e02129ca8b1d8502460af828f142a136423292d3273e03bc04881510946121c129835316e22fe45b58181024a400a129c46501de0a3c50a92d3273e02440a884a3090e187c50f83c3027207fc1cc8c230fa220dc1eb8dd50b3a08d45fc89d316d6094c51481251b4e37bc24f8f6f26ea43ca232c28f142a136404b869705c60b842438135026e301c2fb8087010200ac01280b91b5a119442d8b1c89b352b4559869689a3071c7ad817f1d1d0a3e3f187e1051d12fe0e190031b6a05fc50a8ec2897352b4157979f01d2128e4e183298652071c0e18f6e86533e240e69098835f4c643db81af05ea0baa0d7c4a3090e06bc19483e9002e1edc611944d0741128e243931901d2398cab084a312a20baa194d3192a8e285407392e30fc60bac3898dc91cc60ca20d7c487035e101425c9547142a4b8c6c885d71bf912e60ec855907d10b86170817b031a406a243c4870d2e15042a787cc890f1edc24380170f99129e11a83e2890f121cab094088947308cad3448781ea0e6a147c7131bb1015e02b824d0e5e325c14780b70406007a236c0c10cbd059e0288053808e014a025c1670776012a234c7cb0f9a090c2bb837300ae0e8a229c507004110c632a804688430b341269782881f17e42c343e5af8e197c4e089090e690f3e21089aa879317fc2f98d0086f710848f3870485ab1aec65684be819705d426d80cb05aa4cfc25f40b582c216d447d4071816a01c21b8c19b07b50b8e45493bd1a2d0b868908181206108b6411819e8437) (ReplayFast.packedGroup 6 0x1147728033072e0874199813f04565524012977d00c20fc4269935701be45f201dc2a101d20554bcf960f214601147728033228e037401d80cd2306051c036813f22a50336019960f214603a40aa979f228e037401d917d0c5201140a0806d0f5e2624206917322ee149c216847303f901b68be9147041e462201dc629008a193c32b8459230e460c8c481410a4a08da01cc039000603fc895960f214606d4156916a8073000c07f827d22a60bfc89a960f214644f418a8231225604f43574001800245da001c00300721f32001c0cd01fe1e340978691032a000c5eb878d0ffa1edc3128621093a167201cc003019a1a4407f8157114600e420a897c807303fc06686911146055c0018039067e150c2054039819a03fc452812f0d22228c0ca82f50006316401c85210a5636c43fe962a80732ce413e823305c60fec2388039027e011434888a303563bf44db80df0a1200ec29f8db1065e130a001c0cd18b21a4409780ff04b61bbcb07806d00060aa433188a511461674080853f17ad040615a86271b61000e066812f0546317c11a82df01fe583c17a813f020203b406782ad00520cc418a81611b16000c19f8971057a1484345812710b20852001c36b2cc6000c418416181fe03b458a80ce80db033407f960f00da183c5eb406d819a0d4c03684a10cbd01b6066825b18b203fc348960f05ea04fc1a98b392e5e11cc0228629067e0fd40b085271b160d5c0d58c5904fa3bf401980df136e0cbc036435782ae1bc437484112a0e28620b0c3f5019a03fcb0782f5020204bc0d581611dfa29e406f8677055a0cc21a9c0ff019a583c24a8bd6867f47a40bc8f4284b70334348812f01fe0b7412d82a98cbe1ff4451866284b704bc066869105ba197c0668691025e0b740668c5904b6198c0668b39025e0a8c62f80ff0d22583c17a88a5114614fc313859d0ec205cc1568331062a0e1c062425b819a1a440978b45025e0334348825b092e146a12dc65f019b03fc06681fd94fa5df2066c0e9025e03fc0aa839518a6583c14e813f072e5e7c31481af067e0d5c154825b2c66193c30784a106a60fdc293830105521f4412180cd00ce07f4284803f046a4ec42b3425b825e03a407f8155072a5e7c32c825b1bee1f421abc33f01d205541cb83952f3e193432b830107060d5c55e8b351b290d5e20c82431ae90cfe1ca833f0f1e280a1a9d27b030a3d0a197c23105fe0cba19fcd61030a390a199ca6d21f20c5492f412f825e03fc79c817923b2061493982ff2a3206bc1cc836f1b72057c36b43319c72468a171d1e302f23cfa097c12f05c603fa197d19b02f23c1a17acecd02f242ea171d60f083d0b863c68a48858f1f842cc878d14050aa67a7818525010a7614e8ecc828f10643d7412f81fe04bc0a3429d830a43b210ec39918a5051e0d7951901d25e7c0a384c130f629f406741af81d25e7cb97943310ad051eab9816102be0dfc5b4412fac1e03fe2ea80e901fe08741ca8aed0a7a07040a3815103ca0a741858311025e54ac0d78025021a5654308977d0552183c1ab88290ff2130214ec5d501fe03a410e83992dc62bb41ca853d0382051c0a881e5046a0b1c650814d066621f4436874917b2193c14e42c78baa03fc074821d072a14f40e0814702a20794326829d839220a210ecb5b1b52061475841af9e1a05fc8234147a01605fc76640ff81fe408c772819716b6051c2ea80e907325b8c57681af043a462420c8413082e3284440847117b2144421b8218843b17547729023028e065c5ad83992dc62bb40a280dd043906be0a2823501ba007c14e913512a6098c43b887d10aa21b448682c7227a1d740d7429d8486462410ec75d282103fe8118ee5032e2d6c0a385d5027205448518aed008a03fc10e8127106a0a741cc84a72dc50a7614e85d502b232840448de308020fdc8be8a9909220ffa14ec1e10ba908762ea81591942054485180890a421494293918711c62a620d7c7af2311051e0558117028e37ac06981ae828f045c055819716b617540bf80e9072a051c576853d03ca0c4c0a890a2828f045c055830b0baa0a74650817f05c2065c5ad8399072a5b8c576853d01ba0c441898147227a428c024821d153259fc3e8429d8c52045c055819716b617540bf80350cae19345ec882907320e5406f96e315da14f43b08145046a073c851952b0a8a4d2c8bb41af861605fc08b80ab032e2d6c2ea8deb035e0b8c650864d1052074414e42e3822e02ac0bf819716b60c2c0d78deb008617541708147828e18a408b80ab032e2d6c2ea817f006a0e641ca81e303c25b8c576853d046a5d2c188973b231244f44c48880835f37ac2ea92d3273e0e5429e84b103a254ac5309187035e15045ec863b19410b86290830b024a54ac851429d872a14f20f3c22b03ce244c428832e851f54842eb42778f6a613a13ad649043652b2138c0312e89094e177830083ff19fcc2f41ed83da09d4c2f41a18eaa110a0cacb27295905ee1218681298d04ee20a813a82db1954acb413b8cae2332094c57d05f103ae839902503824032056c09101d602b40948ef31c3a1874b4f886882530244a5680eb015a04a40d9813b02da1edc17a416d825206cc09d88e7015e187c2c6816d142a5f74c2c416d888206541b18fca8277041470e816b013e3a3a094c8e7015e)) (q (ReplayFast.packedGroup 6 0x1aa436295850a724b5c4018cd511fe10d421c84b511de498c33a86790efa08c42b48a82817f16840f985a12eea52340138073197a33643d697e7043212cc26b8c7f08360f4439e80bf19be18042d4847f0d5222cc45a87d114e623449b989410aba5d241a8853304160ddc18d9541173502fe26b8073004e1684bba948d00ba5a2c325953502290106a4684d70e8a182c02089a92d6a11741f54073afce0342013c5a12eea5f9ca46822706d602fc03986a90d76009c33184d702766052013c22705a6009c1d140bf8cba02fc32f425f8eee5f4c3e9413b8b8e17145c18c350d0e31a2080c13b0a1a040209dd0f11fa606cc8e84101b00243da073ce8f1d8606cc77940bfa91a13a426b864b2d160b4c07382b5017d039e2bb81752fa600bc5338596817f523401784d70c9604ec05f8903065a0e9cbf3802f2eea113a05fd48d2fce00bc26b864b09d204ecbba844f23f62f5c8c381ad2d9627e47fa4027805e15d42bb97e7291a009c2ef968b01ce02c412f96d30cbe02fc2ea84d7114a166415a40e7804e177cb45802f0aee5234073810109d2135c0ba82b52fa6166a080c5df2d1600bc2bb948d0eee197c0b981750b3603a414682b481cf009c11380be81a317242e38218817f00bc2ef948d1206591cbf3865f09ae0cb44848dd2804f15dc19e8101005e15d42bb81712fce52343aa8747009a595cbad82bb0f8e05d435d857f1492034427481730682182c3268539139a0d6c1ae85d51f42317407380bf2822009c18582d486bb3984b60850101f6027c006434189d2089c32f42bb805e15dca4687772fa6192c15d81f90b3504062ba8577068201341ae87770c965a2c080435d8aea15dc02697e7005e5dd42278171291a1f1c0ba83ed149213a4000856f0d760dac34d43418aee0cf63a393890c6205d2080d48d0276192c08042bb89d204ec3258714820300bc2bb97e7291a197c1f284d72cd207e4080402f880a15d42bb804d2fce176ca46865301821914b4586510aea15744f187770d521aec172802f1af20aea017c0c1291a323402083eb005e11341a542e598e2337c67d88cb1a650aee2bb86450ca25f9c2ed82e50ca615d4a46876902e21c34272858f067a06a43e381751612208c193834b00420b443a382ba867b05c41a3834b072606a43e3817513220f02172c171114607e445287c706790936023866284970b0c2cb4217880a1e2c1e18605056a1ac410b835d06c2092c26682c32cd2315c61785c91e620d8c2ee8396849710143c5821706ba0d841e186050d62177c23680b104960324bf3826b0eee315c68486a92ee20be2125c5df0d6210143c5846d0162078c0f082172876177c358846d03b20d741e18605056a30342ee816f0daa092c617952d1dae1d84770424b84960d842ef82f90b8e546c495893525ee21043a98341034652c417281170cdd085e202878b0786181415a86b10bbe0da426697e708da03240f081e301620f1c60685dd02de1b5417c866d17661d4c1c3824d29620adc10b8c4a878f1cbc1e74369880a1e2c1e1860518ae172415a82f90bb60f4c91d8365176604941b496e50ae634249bf83b9078e43fa1e9c5c9181a05bc336800117660e1cbf643c3880a1e2c67383c3101203221e1c2b50d62177c1dac4d7074b089c236435d86ba17fc3028b3c86bb2d342fc8b4682cb092c1ae85e702ca4c4c2b0834110361dfc49a8a9e873b475c858852723a509ae0f081e3016209ac3bb439b810e02243848a5e80f30764450817d00f10e668a3876122f90e5e0b78ee481230bac04843819a22171c17c436b82e259d43dc838706d653f4451851e86d705c41c3838486b714141da4357835618ec7d343538fb62d2219fc7e10e990cce323869485e71f84179433181be10b2197cc3d14210bd64738b2085c700046f542778a8609da01ec5e500790b7e1dd8e4e802b0054acc42c38ca210c2029c575010a022c02942a9873602c41ce425bab922e2211bc7b90aa103c60788948846707bc3628aa2845305644f2421d95d2031210ac0a9107e2034b2c41f7921607aa03ac07504221f42058c1f702aa02c20fec1fd1a46202469041fd901a203c69c41f787322a8c0fb8826835f203c4068195880a30aa058c0b12809058669e8161208a0c54801416186260c447fe413d950a2f3a097c7e114060cda01dc4c10076377a058c39905920b3c0f080610162049e2ba80cc81ff000425840cd8d961f42058c1ef023e00aca218252815302a41af835b16c502a658d8361184d00e60008de31b0e00e40d68e0680731f743f187e11bbe361c01c80a9038e39f201cc7e30fc21f7c01c84c081531e2432687cc80db538c3a4403990161c4a000c0390002593450a8e092a8e1f8c3ef87e10982377cb5c803b9012365201cc0011bc62852001cb5510122d4a000c0031dca03fcb0790a3007200ec89e806d228e03741148001072a454c8ae813f062a0994a0782c28003000c07f8039007601b4074979f035e583c8b59519000200a405080b101520adc9d1954f0ea20b5c066917d0c9e195c15e91870aa60ad2066c761228d0006001806d228e03fc01c803b227a45acb0790a3063654641148ee501ba03a4bcf977d30f637fc000917d275202c43b082d6800311cc32b84910002460a036c00301fe00e401d913d01d20554bcf960f2146) (q (ReplayFast.packedGroup 6 0x28a108c1570421114e27e8c9c8143104417384c080df01bc0509698880b1f8422983c080cb101403241fd880a07f205fc405017d0cf6202833c8277101409d42e5880a0b92292c4051bb908562028214827b101409e4003880a000a01dc40500750e0620283808a4710146ef421d880a0872290c4051cd1147e2028c8c8a3710143eb4519880a1e2a28bc4050df50b7e20282de896f101425b4515880a246a288c405190d14162028b7a864310141904503880a5de2054c405015113f6202853689e710146e744f1880a2ba2277c40530f1046e202811a89d31014ac544e7880a4d4224dc4050935113e202844e89c7101469244dd880a337a26dc405177113662028d2889af10145e744d3880a3052268c40519d9133e2028cfa8987101467b44c1880a2f2a25fc4051a5d12e62028cae896b101465944b1880a31c2251c4051a7511e62028b668823101461343fd880a34421e4c4051a690cfe2028c3486771014636422d880a2d4a0dac40516c506c62028b9a8357101466d419b880a32f20ccc4050bb104a691f81b521a5035e6f480d703620cfa06bcecf03563b9a05ccb3f045a2842021c7e1104605ac2c685a2808305541e44035a1f243ec6da847921f236d48018035033202ba01ad00321f207ec094804121f207ec8018129096a3dbc0218629006a2b9487b84a312e6143c04c833b21e20ff40cd90e50172433c86d80d7046a2092094c40521f207ec87d8db5065203a46d58a150252113c289850f0d1243c487b86570822109c918800f2ef911e623c969d096111e66da8329213228540c38ec28083101425a8f6f21f643d423c969d21f201044ec900321f2066c37590e52f3a223404c812306ca5d92020d00321f2066c37590e52f3a22340208365085112d6b4e8db5142a1baa094d0f921f60ca484c8dab025112c605781932161128e87d8f6f037642c4251969d0dd5129e0ac81468137369404d984282fb05f46e481871a9105f60be84a6895f42340c38eb8894f064c6a2442d91ce00e21d7cf7f030e3a22158ce21000107ce00088a0831f327c0c781931d5d01fe202807f161e171c581407f880a2c3c98c8b1100fe20245864127824e10b203fc4a7160e4c64588807f0e7e2c0426b873b16160b4c35d877680ff101498c8b11094e2c1c58784af160a278403f81f304760ddc1d783590e0e2dfa0f9c9e100fe129c583822708725f9c57f84af160a07cc1268b030d52157415844af894e523458344a7880a2c3c40593191621127e202849f1a5217b467d449f880a17cc3028cec83f710140fd449da50a3f3c0e690ec808b011409f898e892f4614844817f1ea1123ea3386d304065152243c1ed0609121631291f308ff19c42424023886e1c1417a825904aa008a222c153088911f63fa86970c76125446f4471a156463c28e919c88cb054c571435389f21e8c1a940d988561d4c06c439792aa0e5c7eb847d2511117644481250bda057c0ef957a88931ee43f082a70afe55ca1f8c1250a6a075c1e580c313d1072e1f890ad1f36072c8dc44318eea12bc2184445a81a1ee457c4229a94e08a2220c9470cc11086210856523c2143c8194439805e011a21bc02b004a208c01143bf877e10b63668372836b073c0e081cb036a49548a38fc1236212947104429899a56442e5972f2496182c1ae800f06aa1962174c2e90f860e1cb8a440b8bf21ec43ea85850fce102a210c5650a1a144c81c441f81d238845ab441b836e2b1220ac0611b99104e35989fd03861b52104c2091cce07ba207c41701ee007a205c2e706f213f4370840f09fa1b8a187c42909460c3c7ca43f1944e06cc45f43ef8386071c7bc43ed9f9206fc87143e5ac9253fc2b943e3858638b21dac0510cb9086e29d821a80cb229403243858b7e16ec10c4361870e0aa219fc1b71d6d0c1e14b895708b20c1a055d7911c7901fe0558bc100fe4c644058bc2815702acbcc8bbe80ff2ed40558bbf00fe0cfa055c0ab067f4c645e1423d8ada0a12055c809080a2f0203fd48d17421814bf38b7d004e02ac5d684fd28da23a49eb82272876561c5b692f100fd02aea4697e716fa08f45e080ab06c20ddc113932481571c8c055833f171502ae39197e716fa1724a468ba10fc21c5c1c283b501561d1c52c8d79059a108424597d5280e4c6a1c2c37707090ed620d97db128222ac22284b31af10d865d0807f06c20ed45c597db127a205c2e18b96876b182c1da43d78116020c1e9cdf7003d0f463e388a2879f011ca27419781ba0b120c6c231031a065cb7343c982ae01f21e3c0ef15dd05d60ba877687871b6c1a583c0872f11e423a8fd4871b2b2c3b0851486530ca40e781d103923d8a1b5cf93039a428a1b4c63b01210d760b78e21013e4b94089816a82574d6c095435187060aa203dc24300f50d068899225062a49c219ec0d119190c6e693844907910b56b4e92c0857708d41159214851b1124064425f874e139c1ed4231add225d47aa81b707190456385925c817f33e467b880b19d501ce3ef86fe80bb041470e8bbc808305bc1b2888c804f1684013804100ba0be435d82d304be4aaa02ec5a12eea5f9c60e4041804e1684bba97e700e6010466f805d089d01062d09775017e01042fd40bf8b425dd4013807319b21ceca468cbd0f5a5f9c10c862918fe106c1e88601017e) (ReplayFast.packedGroup 6 0x37c0c88359142a58bc451802d04ee449429584750662448cb85845108661184b1f88bb1172223c41586b9001602cc132826f1181035eb0780d6847f0674b078a15030a035a0cec6dd033a1954027810906b2552423b802b004a041cbbe8ab9047e0c020cec6dd009e5a7408480010cb255242278025099a5df20c4d60f142a09ec05886dd2d3a013c0c4819d030a000484990a10caa427c14c909483131b7402780b106b23af475b8ecb03120a7432a8ec91d7e0a6653e806d846a5df4239806d1c75042636e969d2a92009408497f52ef909eeb078a15034e35ca133c26711d60f0a0bcce0d1bce05e46b241d380360e820d7d39915f62fc2057c3a105ca308a00dc0b10726006c98c8363264a058405782b102b755cc2ac844529f902be98c836301620e4c00d816102b606bc05781d30ab21114a7e93990121074e34b944908cd02be98c80af09dd06be98c80af06c602c41c993250316057c00d81df2242512427791d88317305c0d78c2882b70e4c0ad82a107bd05862ac894e82b74c64058839300364c941b182b1043a0b242f082a102b6217c6f994ad18a9056ea24827b12f102be16980af028b50ec086c31f101a202c20840af815e0df498c801b0bbe0e4c058810d264a1564310815f25e2112444493d7043a21244a293090e6e138c05f81df03a5043605782d306de038e116880d036902be1c980b1015e202c404932505922d42057c37d101202c41c993252632245c0e640ad897a12ec19f401ba92e0b4c2ac8393016202b400d80af120653f2057c7b9071215fa00dc559015a006c0588afb2732503409a862b090623cc5f88890815b006c2ac8393016255cc10e814503be42f4341849f101e02fa00dc2d302b615641c980b1003604c409a9515021a586c04b401b872602c4157983711ce006c0568161015e038c20d90b1054206920b0c15b01620e4c15788e70ab20d8c20182ea815b0e4c17e95a70159006e0588393055e60dc00d80ad0036087400e834102c2038c2e9818b06263b3a0adc3930162056c0a9815705a60abcc1b829900360d0419580e28533056c0a98157072602c415798370ab20a846e98891053211fc1b1844905d613f21a0c2af11ce006c10e8161003a06f40c580ae85331d4c15082991ba656fc552833d88b6360218fcaf709a5056e61180b10726156418f94fd2732056c056c0ad06570d8c175431f81620e4c04b961b01620e4c04b892501210b9600b811285630bac16b821d06f206ba107c6b10ad611fa0e6ccdd0f4e06aa032c43500c9051610e8125017e144440784ce8227013ca99406390e24992027d43b03c6193432980b1009e15b411380510226083c121814500c60efca5582b1072a515405440638c9a194c32b80c9063e2274031972e828b15b40278653085a083c22281e300a2090c25381cd022615d4113800f0c9a195c0ac92b324e2422c906834101ca051406285b113aa09841ca9284841f07340898227009e194c2b6842d0c9a195c53387cb0f661ed422282e500b6001c88992b324e24aec09f820e85630efc1c8958d072a54ac158849c839b044c113856d009e193432980b124aa073453382e50f661f2a172c0c925ca0c7a0e6c0b10ca6013c2b6864d24aa48a408981e3044e10b425387c7242623548698315018a0e4419580c92d620c7a089c1e300a2013c329943b0ada10b4326865701622cd425387c704862354089925521a6070c0e6914706ba3f02089c76122124824910851d24d5018e1ae83dc809f089ca1d86530c9a15b400780b10cae0e0425a835d06aa22741ee8db7064e05743f081e30aba07640898063067a1acc2ba80510d52129c3e386c30d9a584441180db02d6067c3cd842708760cac06882e5009e04ec284433d867a130c25c841109461ea40b1873f024a4c04062873103690cf62e38cbb17e6337463e837d0e7e0e5c1c385b68227525c2ba833d0246044c0b5819f084d0cf6068833d096312c42e284dc896b1f840f185990b3636ac3cd878d143e23544148e3506510e060b78381263214c401d82f687030e042d785b5035510f628f84b4886b271421e84351d9111a64f9964f01a90fbe13185e884b31c0cbd9425586e60a12120c25504b210120b3c2a904820b44058807502ce0b2418194ad054608541b5c911102a38fa0ffc77703fe1dd21a9c4df07de0daa17dc2fb22563ea40e391fa85f7397417d42c1869659e42b542498f720dbc48c94fd0aea11a2038c66506a50086397824900e2008211bc38729fa35ac11b85750aee1b341b982c08a4f0e1c22444f384121c3a115c7b505b61f2a0e9c1250bda074a022c22b008913860b784e0877f1d44b55425f8b7a0d1c12f423f849a1f441df985e840b32942794065a21230ec87f400f801e078c97e40638c9a525a01cd64700c9003ebcf8155001e02c401c86530cae08fc031801f2a92081412940639caa018a11fc05102aa003c05880390116015a01ccc612ac205dc326964915ca22940aa81f92a921664016844f0072000450187c704ee1ddc64a823f0952324c64585f909bd003e452956115ca59240bb864d2d3a1664293800f0a5914c628c85b5042d14b6b24969d072a0ca4ab0864d2d3a0e54187452782ee5a741ca80fe801f0554aa4844f004a0dbc344977d1caa48c400741a5839a069227ec0e32c1e)))) (q (q (ReplayFast.packedGroup 6 0x5fd43438be4816f005438c8711163655e460d40b58e2e1422050c0150142344c03880c9016a5dfc5b2836f2876344c00a84e1185102d600a80a11a2616b403880c919f2018c1dd82c30182194c274977f016a2d9440d8935016200541b797bf06a234c42648c28814350ec0388cf9002a30a43368527018901461d18051055101c6a46806380c601c468084fb1a025e2400a835f08824c64693407180e2018c00a87a10fc202841af80b7176e326c9eb8937128a4c643f68d2712521eac54e8ab9193902de050801500e2018c3d0815f002a0d7c98c83872d92349c68f837d0e76306449e9863017e156418b40a180e2304c1288365269a4b04b7280412d3a1132038c01516a2546c49592f72632349c978978880c7171c00a403d90160052018c7890f99005608e80150062051200ac03109c600541fe837d007901761eb840e80635234038401580e20054a4684e2802b005403885f30be2058c251401580e20a9c03880150c2a12e430484e30312128c39f80c526122504018943b06fe057449e92dd082251ac39681b508de091c02e833b115655e40d59873097d017616483590e5e0a4c02e970501320972018d43b00e20a9c0c484a300e2005430a84b90e7e0314984893d25ba250445a841106fa182427180310e5a51ac23781b506b2091c16480631072028427584e3096e0cec2df8d8122f902861ac87b70c2a182427f87e11c92109422b97fd07b21cbc64b829508c602dc1e0820305b203c413440638972030caa3942d192e0cea018c15f082100560c484a300e213fc00a84b90e7e018c062948d0f560dfc98484e3128224fc45a88750316167c38186f7084a253419d84b722fe50b494780c3037e00c41c182b901425f2a0c5c1890946005425c873f00c60314984893d25ba01c4a46837f02ba50ec208872d28d606d403887b706b213fc3f0834b03ea208ca2582c900423602031c2a700e1005603882a70312128c03884ff002a0f240c5841106fa0d3c4a18849127a4b744a093d311561d4c97385a125c6057421587e1018a1cb423781b50db21b9455c87290676088425f8191095a15ac06183cb04e6075c349831500c5064619d84b3087e0ee40d5418b8312128c03884ff002a146c97392e302ba10ac4d5818b018a52341bf930909c6250c0ef884903aa030c19e863c83170bc4038418980e2059e3de86172901058e1ba84b880e30474261807109820ba41e487ad287610441c3860506fa146c3fd893d25ba0aa41b792f1036901c6038811da632128a038d43b08220c2c050837f00e222142618605127e540c36f815f068501c6468807081f30dfc975923d108a1b7cb57407190ea03140d584c307aa138c27c8071278612fc105811d0972180c07c411d818a130c09287b12b1a128c30289010a5e14d41fe855d0796182c58b81af0792385436686cb04a903e643a93c30416234409287b109f20edc0388535079212fc1e586a480eb03e403a8fd1037249d207cd1c51f3a07448e640f18df256ec3e4840d091d01f6060851880eb06f4bc6404185a600c602882c9072602c41c18387054603c4020830907620c0c41388eb033a19fc10087950f360bbc22581f5006227fc290404181e20b441c580510726062c03a81912922055c02095c90f9a0a3c6c0867f0f1210942254075870e52b4078807500a20e2c10e82a3059e0b441c980b100c2312c20c8dd100fa0624092801901f227a491784a90b16066207cc62508fe058c22940f187160e1c1c183930fa21f2c5398aa32afe055cb23816680eb0b3c1c9807501e2297c55140f180a20b3c03a88f30886022414d82a505920e4c078821107620c0ca43879506f503c63e694a70f120dea028c2c9072602c411f80f905860b3c152807500a20ed40c887cd104e1f443c4839b023a19fc078834d04f908fe058823f0499062ea53815704550436086818a847f15dc2ba806083a715b41e741a7ab824cf4235419d82a61a820c8c39306021e543874189817e045608a84d1101a133a08ac809101e33ba084c1d30551037e2ac82a88167180c267403980720aa405980df0072583c41340df8166583c01c956b060502ce01c80b31ada1e4c3cd878d14060c0a059c1fb01bd00e60fd82e5007207940a880b301bf00041a94039872a07ec07480ef00721494084960f06a500e60778081072a07ec01c96490262043c6b680de807303a40fd80390f1a35b41a941098a4a037e171882903a214f201cc2e50f99008e6b6852500460abc3c687930afd008e6c08d6d0f26035c50a8891084a1e340118d810dd21c84397803880db28541d9800b07d100e66b6878d0a4a0ddc2d0801b0ffe20dc01c89eb09ca2ab4317849f06362d4434281cc80470acc0114005800a583c36e8109072a546406f86dd0caa03a40bb811500da073c84f909521420a64849406d8dba1954074817700d9045636e865501d205dc8c2917f22920a648aa4111a11e3adc131909281bf0efc113803a80db459c8a191690532453a002c00b2c1e037c1d982270766045408494970caa03a40bb9549004a0014974803b22b601b48ac40df8016583c36e83b281af116c16e400b833a0d6450a800b034e09f2005c1a70016067408880390165002e0ce8a15047e224c06b8191224e0d6450a819d0322252c0c4800b008e02ce41b8d6c8017) (q (ReplayFast.packedGroup 6 0x214a4b87611a1e28c424241198856122c08c410f8262043c2824131ac1e109409a82a7026256840408a1f020104d627381368233109431b95970b7a109437787030dee1f8420e86372b2e583c080cd810ba9035e245817280d30424020844c8007177c41b86b108fe2fc408087d1184636dc058939f0232000c461806880071ac441b810108fe177c9cf842b17e20464a5387d1058200c4b82967925f6035c9698d970e5236dc0ae85a1093e308c09a85ed054a0434001978b059504d62ef940908fe20dc0808115023101a623f86b10856177c48a83830ea61a7c99f820f00d2079a08cc03102d104062ef86b12f8211fa073d073204a07147b040d383a20462004c5ef0396052c23380e7026a00cc0c9848d28ae3e7c0048a1d23ae08bc08080d3104904d60e5814b12fe119c07380330bde064c1178f9f0012475c1ce80d30125046608c8f6f037642c207bc329061d03d60748081026a03dc6d381130d9203d41b4412baf7e12ac39781a681eb03a407a808330ba04ac14b40a38502028a118c2dd0461042e085983517310c1e23d8a1518b10b761b883a68503264c3b2421b8436151a0d5d855178e568c857407591ce01d4c268f45142a0414140416783560b72076c7610e49035e20b80ed01ae059a152d4952b4e0ac20b1c2c302c6374c11e951482c705bcc26848b02c5066e404923d0335074608c81bd03a23d9203ec2a5007608f403e8de68603133422742fd8bbe1e243c987e1129e0b8c00b8557094221ea17cce4900c50bce4af80a085e30bc45f893f900750bc620f949700750ba605881132ac2150407482e79b361d846c742e38c46523431342d985b259ca0a7c315029d0b8633682ca82d305a46c042d98b320ce455f42d781a212c2169d48d087a171c639860519010b4691c876124fd0b3e27f93032b350056bf2801480971d5402540e38eaa038a086c75502190ac63aa82b083ff07fc00a42cd874a0052164d7d90029026e04d801482cb1d540b242a58862005207cc0f90029009e013801480e701cc00a42a1a64a005214ec307002905d60ba8014805f00bc00a42158eaa0852135c26b00290a6ebaa8014846708cc00a403b8eaa00ea065c0cb00290a661798014852b396400a4293ab0e0052148c36d00290a3e2b78014851b5f1400a42878522005213dc67d002904b6096801484f32cb400a427785a60052139c75507c509be244801484d3369400a42658eaa38ca130cb8d0029096e3aa825a84bb126400a4255964a00520b9c17300290946bc08014849f1d54281404d809a005205bc0b70029092e127801484931d546104241ad72005211dc23b0029089e1138014847f278c00a40c981920052114cbe3002908869d68014835306a400a421d864a0052108d7e70029082e9d4801484075f5c00a416982d20052100d701002907d652c801480ef01dc00a41e78eaa559a0ebc50b002905c60b8801483ab277400a41cd8d8a00520dcc6bf002906d635e8014835f1aec00a41ab8ece00520d2c7470029068e3a28014833b1c8c00a41918e4200520c7c71d0029062e368801483131b3c00a41678eaa13d2062c2cd0029030e26a801481431ddc00a4063870a0c8201ed0d5229206fc7e1401581420054a3d80c2802b028401e801529f60314205838f00c505960ac822882c7141c125414f84c2079a0a2c64f124d04760c78c9080e315640384119839e069208bc7e1086d03e6113843881e31e4c17040c985a626fa05fc42f06b502de390855a8143028401e8015098e50ec031c06317e502d605482a88143018c66e403d80c600f41c781cd007a012c05b403da63200f405b80a1016a0c2c03180150192049405f860b17e633740d786051b8203c4060828525ca444c2ae84f70fce3092078c2e703b2057c07c40bf816a018c00a8bf319ba02fc63e40c98142030e0318cba817f1e64a68403d821a02d418582d70142005401e8cf91a4e11744e7403d816a0b9c18582d7016e028400a87ab007a33ac092860506be273c0af979b063a22249eb80f908a6082c424894503b21d4c08481d7069e01040618d1f05721ed412083e10d4d028603182f902ce523405040b780c60be205ac0c5046e018ca7d81cc8143018c0e640718152037a031c0a102be018c0ef807101424c6400a80630b721e841af80b5022e02dc5e697b719362d949eb836f126e0c243f682072bbd02de03880a12632005403185b929fe0dbc5b2891702ca0ddc2248d12816b028400a835f00e24c6403185b90f420a1c0d18d13107a20ec46392f70abe273c67c82a701890286a1d80a0815301041d140a1a632018c314810c80e300f4031c0150b8e4c6405080b5018a0dfc03180710152032400a943b0cda3654604891f029e1cec0784063a63201c405480c90142018c00a8ce30b5a02dc062943b17fe0df48598249168502de0388015263202840548ce30b5a13ec967943b17fd02a6a1d80a880a3182c142404ba5820d8c025969d00a102a605480b5846e018a054d319014201c403180150f4203143d585c701520b9c1af866d02be5e6c64593e1085202d2054c0c526320b5c03880150b8e02843d587a1051a2ffc27c8125016e02fc05487ed126224ac46892d10a5e0d3c078c55d04f102fe062807105922ffc031836f0746013ca538827106e1f4408c969d0d52) (ReplayFast.packedGroup 6 0x1934023408b83c60784058808b005e193402888372ce61f4438186f728661ebc15c408b800e022401780b101160214326864f0c1201443f094fd2a56033441b96730dde50cc50f8def072a53dc279401f95e6007c83f85132539007e287850d20e9001e017864f04d600bc324864f000e215c0588172800f023401786490c9e182402887e104ee07840f180a102e6007c2ce8e1f0f36028c04b800704ee069414e82892ef90236028802f0c9e1824710969d1b6e09dc0f081e304d60284134801f011a0c9c04980a3a9fe0e541b780aa812f269421180a0812732b400a408d80a2388412e402f805e523400281132d3a01f69608047864e1f34413878f0fa20c141b7842330be03341b9402fa91a4c64023808d00a20014196802e808f02340028051065a0e7c03e95472c8e11b4023870c80fb01440468005065a0e7c04f943d2a8e01f41939705309a101408287c71b9901f6002834900a20234196839f287a551c3f0807d0b1e591c13f407d800a0144046832d073e499c042954700fa5ad41f38093116227041978ad308ea073c0de82d32175024eb238004811b4c6403e85bd01260144142808d0b960304b2380470aee15d416180290b7a010415f892d2d8203b2046c28500fa00a42de8097068e023447e850702460dbcbbb4097850a01f42de964700fa08c2049c07d0052024c017c39f005e197a049c20300fa16f416189090cba097c046c5bd064e374c452810501b501f60028903050901463058051011a0012028c05100fa00bc164408d811a0144b2385750aee01f430592c1057e492cb60816308290236305842b00a21f1c08b964700fa074c046865f0b1e1b6cc26970507b9023602882c3011a4b943cd842280a3014403ec04f00fa0b0c41b92e480fb182c03e948d000a013cb8283270856024c04f8563080a1ed4b3c87d0812701f4a46860b000a013cb8295bf0df209b43e8407d8c160b54002403982de00e2026c0cb0312013203bc16f000901760d681b322a64e64870401f837206d400f403dadce0a7c0db81bb1d09006600c89850c5a06fc1ab4035941a37e2014c0d30145002e248840907fd001601c8023000a089a003c395012d001601c8035000a583c01e4005807200d41ca80b1004607840278029000a070c0e3800b0fa2308c02e8006806b00e40588029000a07240e1807d004601dc867803505861d8487a407783c2013ca7e8ad8800f3dd43b08f68800b001c002960f007200f61ca94ff0231001e01c800502a202c403e960f0046001c50a80e910520b0c1c68174800f008c01c800502a202c4b07802901ce060c00381c50e364a5407782c3155205d2003c029000a583c07381830302001c01183bf1fea3f4416180bb00760b342914007800a042c01c40058052001c03e80f7142a00f401c818702fe269c07580b1000900f676781c11e75001e014803901620e5400390ef037e3f4403e8a151e6600a401c818719520014000400b8072008c0148227106e0e0c178400780720e54058802303c6078400380770aba00a4314800b007a0fb41138c230fa21d8416d805b012601748854093829a06fc049840f08b2090c7dc814f1f61024e11a814d037e3fbc20080e5012604949f7400b8052061403e8a15005206040058eb280ef00a403e80390046013c03b899522220e540df92831fe628540c28f5080ef583c0118039009e4224014807d092e060450a92831fe60e540e29292808f10f428f80b2805301f4023812f01ee285401180390162013c0988029229242948c28ee702820374005915f05fe45541f79136805304c4023812f01ee01dc01183bf007202c40f0804f00fa001432c80010a6203c42a997c3092229bc01482bc826301f4023812f01ee285401c80b10046089c09882f7058620a2098c0230072013c097804701ee1554113807d142a01dc1df80b1042e14642da8001058604c43b08e5122cd04c6b7c81cf212504beb07813129fe04ba098c04700fa056c097c03900fa008c0f08ad882174eec12b810a80ef011c03b80bb8072008ca46807d017603dc0ad952a8177008c01c804f106e2fc420f40778552011e01c80b10046078c0f0804f072a011c05d8337025e55fc16395490f1a0b0c015967305b205cc36a83d3019a617a023c0470f1e00e41ca802303c2013c03b805d0fa101de01c8023009e532403b80390046013c32c807d008e1e3c1ca83030162078c0f086d505ee37dc1e9822b291a0ad4365800504b501de01c8023009e01da04bd817043a07ba023c039008e008a03ec03900461e24023c04f0f9900e603e8023007235bc02387e10fbe197c11e84cd056a551c0bc407d80721bd41c486ed00821f843ef87e300fa008a023c7e1089e11dc6d0403980460a1401c80970b7a054c10d854706462be201cc0392c1e0abc50a802300820a1414183d102660bcc3ae82c3004e2f5a01cc039291a008a01cc039142a175201cc023008e111401182af142a011c1618041155a00ba011c0390046224408d800105f504661ca86aa821f066424d842c80db13c43b085a6804700e403682af0706008a036c10f0b3e141c27f878d2d961f32011c10f007216f42cd87e1004601b2087c03902321f84098810f055e16f450a82a301ae0a0c20987610f8e228c4f54131823210ac08782af0b7a0a8ca1980d70506))) (q (ReplayFast.packedGroup 6 0x1d7455a84172876196c086898d0ab2057c4bd806d2119016698c862080272244010801b0006016455680690fc22b6400981a0805701745aa880f08f1004e02c80210036000c5568455150e01543ae8ab5000a1f841d0837715be08d4034896b02864c641e284f1082e196c3ab87590242177c1ac85590f9a2b6409b87b5066600ac07e81fd195a091c1a2866705162a54086830d041a057cafe9315066a2c4c04a83a900250166034802106de22443f0855915b2358c09b400382ba00841ac806906de000c1bb83470ab24c6402c8075101e33bc60b82e1177501d603484d9099e11e40ca84d703be1a3cb9240598042000c1a3855906de1cdc404880d09a2134c45e822c80070efc010801b02ba0d64034943b09e2043415885590742326c03681d905ca000c4414057a992529c3e88837020a01a40b7984d2e0a0c9c3b8816b01b659e465680a70c4a48bc24982b8809f58ac0024043ac5e22443f089f4804302d4010815501624b4c559804f008601a408f802b04a6088c0fb94a70f6a53dc37688a2809f1f7c3d98a02808750ec01081552b2e1b740588259008605bc002862105c65024b4a922e808700843f080430f6e280a021c0210dba055405880692876267455994f72b2e583c0898003009e18945528771042a0b9a010c0b50612010c10383030f1e4c649cf80b100421f2c413816500ae01ec57281fb2a7e36041028ca6808750ec98c821500430084021943b02de224459f4043804250ec0b78005104e2b9417440218fc20084021805907d228541f2836a80b30164021802126321f84034858d27320f6c50a8d0500db13c4092811480b3010c01087e100d22cfc5089399142a02a40d54043814600860348021273e0c0c355804300b20014971826505d2308a02cc58d0a2a3604572805880874e7c05892e703f6099416840218f6e1f84010943b0171008601084ff0f6e1f84034858d059e01dc4ed943b064e5c141e1807506060bbc052809f0082010c350844700da03545ae8139046a33f43e483352cfe21f415c8d07276a173c9bb8d0c80ef1f8404c83c280434c6459f92e307d209cc42e8017004220241b3406980d20d8201cd43b007100be017807680d301a417294fc80d308dc00d95e480531f84087402395ae4692010c0ad049d005e014802300424c6400b80230b121f844ac80290b1a008425980b50036151c01983d1144500ce4c38a151559005e14c8625002e02d2014c4b30116008c2c493190fc212cc019802900d201fe16583590bbe0d8c4ac82eb28121f3431287a500fe2a9c269407f810e01fc48b84da810f057c64d888511124f5c4688849126e13b426884f907e101a6014801b004212cc3b08034807b0dbcc16403386de00a601080b4804700840148069004500a698c80230b1e1f844ac8021084a12cc1a58327012609d4b238e1d03f20414a04814b0f9a1f440448087309a1ed465683eb2d2200a44f68783007a479c516820f08961004019846b057624b44178acd0119024e3f0895900461f8405a855927320c9c21284b300360dbc084808b1342285404f82ab0566373400684cb0e09008604981130162109498c84b325a64e7c0108395012e189405595490dba0554559825302560824393846b02f61f42055c3950147044c4134097872a044c011969d104d00863f08021012e008c2c78958812f1f842c489588043024ca1d939f25a6044c05884250fc212cc04b80232e0a163cb4e83270146099c1818309004a0264b9c882f004209c40f740a3ad3a0dbc4468c23294e1f4418291e702f611aa04bc0932a564e7c96981130162109498c87e1096618942c6829901ea0ef40f28c23294e37bc3e88165060a479c50a9750812712cc02c940881170644105405985ca05643f0817725a64e7c077898112fa016418482ef05da1f2c02b81ef02f609c2036d84d033e58c40c6804280bb2024071404f80da485491590d5062a13c2025c3bb0009011602781270fa100760968d80801b0d1cb82800d06090026a468009003a0d1cb82967d064e593c325864f0776022ca7e960f1c3a0bfc02094a70fa211a402d8cad008a5bf42408c6f032611c2022c14b12fe34740228093009602348e0404b809617a413190c103663eba025c05d1f8d01160a5897f008a012c04b8ebf03663a3204bc335159a21dc1fb88551e163b2c5038f04808b3bec75c8eef1dee3bac1fb8044812734740a5897f032602346bd85812376464461f8820811b17a419a826310fa4664c1c919480973b1c0d98e90803b193c054800985520efca46964f0c96193c1dd862906de5b34a7e823b2732119c00483a10fa2072c122808d099a189c02594a7064e145c111813d06220c4c00e81931d75023632587d1082e193c1d083bb2c9e119c11d824900a2113a045c04111ce5234b27864b077618a405a8bc5068e164cb828959184659f43ce93990f6a0dbc4bf805b0fa20c14b66882f08d2047455088b118b608d41fb8acd084215a2032d6470cc5011e2808662807f0eac017401f8116011c017979d0c1236dcb4e80511c42057400386490c9a193c0ec860d0fc202c40f081e30fa21aa416d8539011a02fc10f873911860e0cae1801f0ec200fc09485090276086200fc01f0432019404982d701a2066c0d840939b66101a046ce2f00cd011e017808b2d3a) (q (ReplayFast.packedGroup 6 0x4e6431289cd05325b042348aa10bd6316a003c001287605bc0018277034a001c04c89bb01e6092c04596c0800f000c146800304ee001c4e680092d2224b406a85ea8013001ca1d800906de000c0d2827700025c1419388e7013e0aac15680d7001a1c140ff827b065a059c5378473139a000c00580e10ba617ac33d400b913208e454389cd0006002c0ee81b719c2004451c85eb07f24372008ca87004628ec566400b84722a1c4e6800323be002c011919d042646d400891aa8017226451c896501ba0cd475c8ef71e023bac43b852b11c1002600182a0800f01a4000945901024e640018290800b001401f83bb007100160008005020a1d7c0028001000650ec70e802f04ee002414780a101f609340ab8146800b50ec0018293000200bc004948d000a2b4c0b780512e0a000c126965111620fd40248277154201a49cc8327139a316c11a81a5079a07fc01b40058006000410896c08003001c00280030002067400581a5018a0dbc12880b7078d001600182930003005c0008003000a089c07c85d4800b000c98c80050026002c00c81910ab209e200cc0032632004c00c8559054200d46c0804e8033005c0098001072a040200bc00302e209dc00585e1000201a40d281d5002a01ac04181f1035e0282009c001002e0fa4002800b000609dc18183090f2a0bb498c8013034a07fc327814525a609bc0c781ee802f00140058003016a54b4b358191013a01cc009c0030422090412a86228017000400187010df2004c00b801900160fa200cc0170df21c04001800b00261be43808001000601a413b80710192098402a82a115be07b4182878f184611944e685eb0556035200bc03d0027000400986f90006005c1ca8277019209840578486802f005c0018226802f000c969823280271c04381800303e9002e035809a800300040258001000a000c00982df00d252b40b89319002e1a5c00c800b2c5e055c02187c71b0225f40128221010a033a005c6970fea18ec23e88df0c4a002c4d84019802e4c64034943b0121005e00080032632005c0b882a305660aac00e401780060004002801302e201a4a568277002e232405a836f08f6321406a80710c4a17ac06189810291005e03494ad002626140018001000a05c42d08277119202840c481af08f602d411a898100be00640a5801b0c46005c6c0401b800602840d78189031608fc262898500d211cc0d181d7052a0eb40cc89390c2a0fec9958318802701a40028001000605540b6939f2632006c0d48981281218940d1804c800f000c0b84001802600040038ab2802701a4a56801303e6000c0134013a63201a40098103000600140f986210c4a0a64031401380d252b40f9811b0a52018a000c00300020804002801300064c6414d82e28027001498c8e488003001c0318007005201a4a56800503e603fc00080b1072a36343c38c53001e2824089853f1145001e03494ad0006009c0f980b1000a5234001931900d207cc000864f0142001c1718295267e0a3a007c14d0bd6000e001802b077600840348031295a00cc007824d02ae22942ba811f020e0afc03089871aee17840098046801f000c015803101625524012802d291a003c01083bb00664c64a1d81e3008a007c3e8803b2cf60b8c1cc8acf089d00ceb4e8064806350ec0018069004200ac0188033049a15dc2ba948d27320eec0b782bf00a202d40298041287a56e42f74053800600ac0188033291a398447383bb0042014c0238c051a05014e001802b077600844ae4033a91a044c03e4031800600aca4693190776008403480330062044ca1d81e103c60114058803b18461f4418194a7060a0e642118067072a07c40f6844f2da20ada018c00300560eec0108069006100ce001802b07760084034801f0063093448e80530aee25ac020874e803f000c01583bb291a044c00f883718cd00aea1d802f00050086001802b0c9e0082015d319000601a40158031295a00ca018c28500120b0c59f80310ba900ce00182c300560a14004805900662d0450a80a90d2d00ce142803180620dbc0194059800600ac14280090586523413e82ff0fa220dc3e684170f6a016cb32800300120b0c0f9805906020b8a02cc003058607cc0be8307029601442ce8c670916092403c80d512fe317c25783af148606fc0468ed280670024161806b017a124c3e6863305c500ae001864b004350ec017401b8f12010c018401382fa1bf2001c01300064c64015800103f64c6401580210006004c1b785e10036000400285d502fa0be424a8d7707a2156441b804e805700ac2ac80208057004c0018005004201a43108625009e152401a801b006600aa01ac113106d00ce0f9898700c6117c06c402b8f1a1f3445295330ba9004e0018005004201a4009939f25a60e54058816106de0b9405783bf01be529c3e880f50c4a365cbcf830503e219fc3408d81052e178403784a4802700840018069002652b4019800505be50ec33487b70f660bfc1b7801b006a261c036810d005632140af8110806b01a40108003002652b4019800505be19a43d981090f6e01642d087b500be189417f836f003617840f484a1055a0bcc4f9889907a2052c6c0807f002e077c01a884f151e023477c4033800a1f7c17e401380060014010806900360dbc00988910fc24c640198c8500aa) (ReplayFast.packedGroup 3 0x50ec98c8005000e000400182290551001e1b782e5000600041938c230fa20734c2f969d06090016000800300d250ec0038105295a3874c26827701aa001449680012d22003cb238782800b000ca1d806904ee00040038105309a1dc400a8e1d050e069417a818f03d603540b5808f295a5c14193816f11ce0014a248593051a156413d86690c4a015c34c87b508e60f44c27822312fe08940048481058a219c41680c707e63a240ed8a388013035400496fd18de28ec0c98f99215604fc51b400992fe000c0cb8867105a031c1f98a3903b63d9409f8f9a800f00140018007000250eca24816f00d209dc14682930ab2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38125 : (runProg 6 (evenMask 217) (s38125,get4 s38125 0) p38125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h90 h96 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38125 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3259 u128 128),Z7043,(R u1 Z5 1)⟩,⟨(R u90 Z899 90),(R Z4476 u106 106),(R Z7490 u92 92),(R u90 Z899 90)⟩,⟨(R u4 Z1836 4),Z5557,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2418,Z6328,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z168 68),Z3589,Z7159,(R u68 Z168 68)⟩,⟨Z1116,Z4597,Z7759,Z1116⟩,⟨Z2001,(R Z5716 u106 106),Z2001,Z2001⟩,⟨Z2602,Z6702,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z398 1),Z3787,Z7269,(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z5091,(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R u121 Z2123 121),Z5819,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2750 117),Z6791,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u14 Z658 14),Z4182,Z7386,(R u14 Z658 14)⟩,⟨(R u96 Z1580 96),Z5450,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2318,Z6078,Z2318,Z2318⟩,⟨(R u57 Z2921 57),Z6919,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,Z7063,(R u65 Z26 65)⟩,⟨(R u87 Z961 87),Z4508,Z7619,(R u87 Z961 87)⟩,⟨(R u117 Z1900 117),Z5577,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2450 u79 79),Z6456,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u65 Z213 65),Z3647,Z7183,(R u65 Z213 65)⟩,⟨(R u87 Z1161 87),Z4629,Z7805,(R u87 Z1161 87)⟩,⟨Z2021,Z5737,Z2021,Z2021⟩,⟨Z2661,Z6736,Z2661,Z2661⟩⟩,⟨⟨Z493,Z3840,Z7298,Z493⟩,⟨Z1385,Z5131,Z1385,Z1385⟩,⟨Z2189,Z5845,Z2189,Z2189⟩,⟨(R u117 Z2782 117),(R Z6830 u92 92),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u14 Z674 14),Z4345,Z7414,(R u14 Z674 14)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5475,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2348,Z6156,Z2348,Z2348⟩,⟨(R u57 Z2952 57),Z6938,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3456,(R Z7084 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z4540,Z7657,(R u68 Z1008 68)⟩,⟨Z1946,(R Z5667 u106 106),Z1946,Z1946⟩,⟨(R u64 Z2474 64),Z6554,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z280 u78 78),Z3696,Z7211,(R Z280 u78 78)⟩,⟨Z1182,Z4666,Z1182,Z1182⟩,⟨Z2052,(R Z5761 u106 106),Z2052,Z2052⟩,⟨(R u124 Z2700 124),Z6754,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z555 4),Z3884,Z7333,(R u4 Z555 4)⟩,⟨Z1472,Z5159,Z1472,Z1472⟩,⟨Z2222,Z5962,Z2222,Z2222⟩,⟨(R u117 Z2833 117),Z6860,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z717 15),Z4378,(R Z7440 u92 92),(R u15 Z717 15)⟩,⟨(R Z1760 u106 106),Z5497,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u14 Z2364 14),Z6221,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u121 Z3039 121),Z6978,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3531,Z7128,(R u4 Z151 4)⟩,⟨Z1087,(R Z4568 u106 106),(R Z7702 u92 92),Z1087⟩,⟨Z1967,Z5692,Z1967,Z1967⟩,⟨(R Z2505 u128 128),Z6630,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z3735,(R Z7244 u92 92),(R u4 Z351 4)⟩,⟨(R u96 Z1226 96),Z4696,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2070,Z5789,Z2070,Z2070⟩,⟨(R u53 Z2731 53),Z6773,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4154,Z7360,(R u15 (R u14 Z603 14) 15)⟩,⟨(R u14 Z1520 14),Z5185,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2244,Z6016,Z2244,Z2244⟩,⟨(R u64 Z2879 64),Z6898,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4402,Z7463,(R u96 Z803 96)⟩,⟨Z1803,Z5536,Z1803,Z1803⟩,⟨Z2402,Z6278,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7010,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3266 64),Z7048,(R u1 Z13 1)⟩,⟨Z913,Z4482,Z7553,Z913⟩,⟨(R u68 Z1851 68),Z5562,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2428,Z6337,Z2428,Z2428⟩⟩,⟨⟨(R u68 Z172 68),Z3595,Z7164,(R u68 Z172 68)⟩,⟨Z1121,Z4604,Z7776,Z1121⟩,⟨Z2005,Z5720,Z2005,Z2005⟩,⟨(R Z2611 u122 122),Z6716,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z3794,Z7279,(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z5096,(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R Z2131 u106 106),Z5827,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2754 53),Z6809,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z662 14),Z4187,Z7393,(R u14 Z662 14)⟩,⟨(R u96 Z1586 96),Z5457,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2322,Z6090,Z2322,Z2322⟩,⟨(R u121 Z2935 121),Z6923,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z7069,(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4514 u106 106),(R Z7639 u92 92),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),Z5583,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2454,Z6478,Z2454,Z2454⟩⟩,⟨⟨Z225,Z3674,Z7189,Z225⟩,⟨(R u87 Z1167 87),Z4642,Z7823,(R u87 Z1167 87)⟩,⟨Z2025,Z5742,Z2025,Z2025⟩,⟨Z2666,Z6740,Z2666,Z2666⟩⟩,⟨⟨Z523,Z3868,Z7302,Z523⟩,⟨(R Z1390 u92 92),Z5137,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2200,Z5852,Z2200,Z2200⟩,⟨(R u117 Z2786 117),(R Z6836 u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z678 14),Z4354,Z7425,(R u14 Z678 14)⟩,⟨(R u1 Z1672 1),Z5480,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u14 Z2352 14),Z6170,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u57 Z3011 57),Z6942,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3465,(R Z7107 u92 92),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1030 53),Z4549,Z7665,(R u53 Z1030 53)⟩,⟨Z1950,Z5673,Z1950,Z1950⟩,⟨Z2484,Z6578,Z2484,Z2484⟩⟩,⟨⟨(R u87 Z310 87),Z3712,Z7223,(R u87 Z310 87)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z4673,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2056,(R Z5767 u106 106),Z2056,Z2056⟩,⟨Z2705,Z6758,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z563 4),Z3926,Z7340,(R u4 Z563 4)⟩,⟨Z1479,Z5166,Z1479,Z1479⟩,⟨Z2228,Z5972,Z2228,Z2228⟩,⟨(R u117 Z2843 117),Z6870,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z721 15),Z4386,Z7448,(R u15 Z721 15)⟩,⟨(R Z1764 u106 106),Z5502,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u14 Z2368 14),Z6236,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),(R Z6989 u92 92),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3546,Z7134,(R u4 Z156 4)⟩,⟨Z1099,(R Z4574 u106 106),(R Z7718 u92 92),Z1099⟩,⟨Z1972,Z5700,Z1972,Z1972⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6644,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z3741,Z7251,(R u68 Z365 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4705,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2076,Z5796,Z2076,Z2076⟩,⟨(R u117 Z2737 117),Z6777,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z645,Z4161,Z7365,Z645⟩,⟨(R u90 Z1531 90),Z5423,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2268 u60 60),Z6034,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2898,Z6905,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z825 1),Z4406,Z7470,(R u1 Z825 1)⟩,⟨Z1814,Z5541,Z1814,Z1814⟩,⟨Z2406,Z6286,Z2406,Z2406⟩,⟨(R u64 Z3171 64),Z7019,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 (R (R Z3290 u32 32) u60 60) 64),Z7053,(R u1 Z17 1)⟩,⟨(R Z940 u23 23),Z4489,Z7568,(R Z940 u23 23)⟩,⟨(R u68 Z1859 68),Z5567,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2433,Z6370,Z2433,Z2433⟩⟩,⟨⟨(R u1 Z176 1),Z3632,Z7175,(R u1 Z176 1)⟩,⟨Z1125,Z4614,Z7787,Z1125⟩,⟨Z2010,Z5725,Z2010,Z2010⟩,⟨Z2635,Z6724,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z430 65),Z3808,Z7284,(R u65 Z430 65)⟩,⟨Z1346,Z5101,Z1346,Z1346⟩,⟨Z2151,Z5833,Z2151,Z2151⟩,⟨(R u53 Z2758 53),Z6819,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4329 u106 106),(R Z7400 u92 92),(R u14 Z666 14)⟩,⟨(R u87 Z1597 87),Z5463,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2330,Z6108,Z2330,Z2330⟩,⟨(R u121 Z2939 121),Z6927,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z7073,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4521,Z7644,(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z5658,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u64 Z2464 64),Z6486,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u14 Z248 14),Z3680,Z7193,(R u14 Z248 14)⟩,⟨(R u87 Z1174 87),Z4650,Z7834,(R u87 Z1174 87)⟩,⟨Z2029,Z5749,Z2029,Z2029⟩,⟨(R Z2691 u60 60),Z6744,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z541 u79 79),Z3876,(R Z7309 u92 92),(R Z541 u79 79)⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z5149 u106 106),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2213,Z5859,Z2213,Z2213⟩,⟨Z2805,Z6844,Z2805,Z2805⟩⟩,⟨⟨(R u15 Z709 15),Z4362,Z7430,(R u15 Z709 15)⟩,⟨(R u65 Z1698 65),Z5486,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2356,Z6186,Z2356,Z2356⟩,⟨(R u57 Z3015 57),Z6956,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3493,Z7114,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4557 u106 106),Z7674,(R u117 Z1058 117)⟩,⟨Z1955,Z5679,Z1955,Z1955⟩,⟨Z2491,Z6594,Z2491,Z2491⟩⟩,⟨⟨Z334,Z3719,Z7232,Z334⟩,⟨(R u96 (R u87 Z1216 87) 96),Z4678,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2060,(R Z5772 u106 106),Z2060,Z2060⟩,⟨(R u124 Z2710 124),Z6762,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4130,(R Z7347 u92 92),(R u68 Z577 68)⟩,⟨Z1496,Z5174,Z1496,Z1496⟩,⟨Z2236,(R Z5986 u92 92),Z2236,Z2236⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6875,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u15 Z725 15),Z4392,Z7453,(R u15 Z725 15)⟩,⟨Z1782,(R Z5522 u106 106),Z1782,Z1782⟩,⟨Z2388,(R Z6250 u92 92),Z2388,Z2388⟩,⟨(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z6998,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3551,Z7141,(R u68 Z160 68)⟩,⟨Z1104,(R Z4584 u106 106),(R Z7727 u92 92),Z1104⟩,⟨Z1976,Z5707,Z1976,Z1976⟩,⟨Z2560,Z6662,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z372 68),Z3775,Z7257,(R u68 Z372 68)⟩,⟨(R u121 Z1274 121),Z4716,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2080,Z5802,Z2080,Z2080⟩,⟨(R u117 Z2741 117),Z6783,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4166,Z7371,(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5427,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u124 Z2276 124),Z6042,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z2907 u128 128),Z6909,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4416,Z7475,(R u65 Z851 65)⟩,⟨Z1818,(R Z5546 u106 106),Z1818,Z1818⟩,⟨(R u15 Z2410 15),(R Z6306 u92 92),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7027,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,Z7058,(R u65 Z22 65)⟩,⟨(R u87 Z950 87),Z4498,(R Z7582 u92 92),(R u87 Z950 87)⟩,⟨(R u68 Z1864 68),Z5572,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2441,Z6426,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z206 65),Z3641,Z7179,(R u65 Z206 65)⟩,⟨(R u87 Z1156 87),Z4624,Z7799,(R u87 Z1156 87)⟩,⟨Z2014,Z5732,Z2014,Z2014⟩,⟨Z2648,Z6732,Z2648,Z2648⟩⟩,⟨⟨(R u14 Z453 14),Z3833,Z7294,(R u14 Z453 14)⟩,⟨Z1355,Z5110,Z1355,Z1355⟩,⟨Z2159,Z5839,Z2159,Z2159⟩,⟨(R u53 Z2762 53),Z6825,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u14 Z670 14),Z4336,Z7406,(R u14 Z670 14)⟩,⟨(R u96 Z1646 96),(R Z5469 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2344,Z6138,Z2344,Z2344⟩,⟨(R u121 Z2943 121),Z6934,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3430,Z7077,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4530,Z7648,(R u4 Z990 4)⟩,⟨Z1938,(R Z5663 u106 106),Z1938,Z1938⟩,⟨(R u64 Z2470 64),(R Z6518 u92 92),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3690,Z7197,(R Z275 u78 78)⟩,⟨(R u87 Z1178 87),Z4657,Z7843,(R u87 Z1178 87)⟩,⟨Z2033,(R Z5755 u106 106),Z2033,Z2033⟩,⟨Z2696,Z6749,Z2696,Z2696⟩⟩,⟨⟨Z546,Z3880,(R Z7321 u92 92),Z546⟩,⟨Z1459,(R Z5155 u106 106),Z1459,Z1459⟩,⟨Z2217,Z5868,Z2217,Z2217⟩,⟨(R u53 Z2809 53),Z6852,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z713 15),Z4368,(R Z7435 u92 92),(R u15 Z713 15)⟩,⟨Z1729,Z5492,Z1729,Z1729⟩,⟨Z2360,Z6206,Z2360,Z2360⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6968,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3503,(R Z7119 u92 92),(R u4 Z147 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4562 u106 106),Z7685,(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1963,Z5687,Z1963,Z1963⟩,⟨(R Z2501 u128 128),Z6610,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z3727,(R Z7238 u92 92),(R u4 Z341 4)⟩,⟨Z1221,Z4689,Z1221,Z1221⟩,⟨Z2065,(R Z5781 u106 106),Z2065,Z2065⟩,⟨(R u53 Z2725 53),(R Z6768 u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4142,Z7356,(R u68 Z590 68)⟩,⟨Z1500,Z5179,Z1500,Z1500⟩,⟨Z2240,Z6002,Z2240,Z2240⟩,⟨(R u64 Z2874 64),Z6886,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z758,Z4397,Z7457,Z758⟩,⟨Z1790,Z5528,Z1790,Z1790⟩,⟨(R Z2398 u78 78),Z6260,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7004,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3582,Z7149,(R u68 Z164 68)⟩,⟨Z1110,Z4589,Z7749,Z1110⟩,⟨Z1986,(R Z5711 u106 106),Z1986,Z1986⟩,⟨Z2583,Z6682,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z379 68),Z3782,Z7261,(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),Z4729,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z5813,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2745 117),Z6787,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z654 14),Z4170,Z7380,(R u14 Z654 14)⟩,⟨(R u15 Z1565 15),Z5445,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2290 u106 106),Z6054,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z2911 u128 128),Z6913,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z887,Z4469,Z7480,Z887⟩,⟨(R u4 Z1828 4),Z5552,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u15 Z2414 15),Z6316,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 Z3221 64),Z7037,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3260 u128 128),Z7044,(R u1 Z6 1)⟩,⟨(R u90 Z901 90),Z4477,Z7502,(R u90 Z901 90)⟩,⟨(R u4 Z1837 4),Z5558,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u15 Z2419 15),Z6330,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R u68 Z169 68),Z3591,Z7160,(R u68 Z169 68)⟩,⟨Z1117,Z4598,Z7760,Z1117⟩,⟨Z2002,Z5717,Z2002,Z2002⟩,⟨Z2605,Z6713,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z415 65),Z3789,Z7274,(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z5092 u106 106),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R u121 Z2125 121),Z5821,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2751 117),Z6798,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z659 14),Z4184,Z7388,(R u14 Z659 14)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5452,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2319,Z6082,Z2319,Z2319⟩,⟨(R u57 Z2922 57),Z6920,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,Z7064,(R u65 Z27 65)⟩,⟨Z967,Z4509,Z7620,Z967⟩,⟨(R u117 Z1903 117),Z5579,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2451 u79 79),Z6462,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u65 Z214 65),Z3649,Z7184,(R u65 Z214 65)⟩,⟨(R u87 Z1163 87),Z4633,Z7812,(R u87 Z1163 87)⟩,⟨Z2022,Z5738,Z2022,Z2022⟩,⟨Z2662,(R Z6737 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u15 Z500 15),Z3854,Z7299,(R u15 Z500 15)⟩,⟨Z1386,Z5132,Z1386,Z1386⟩,⟨Z2194,Z5846,Z2194,Z2194⟩,⟨(R u117 Z2783 117),(R Z6833 u92 92),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u14 Z675 14),Z4346,Z7419,(R u14 Z675 14)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z5476,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2349,Z6158,Z2349,Z2349⟩,⟨(R u57 Z2954 57),Z6939,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3458,(R Z7096 u92 92),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z4545,Z7660,(R u68 Z1012 68)⟩,⟨Z1947,(R Z5668 u106 106),Z1947,Z1947⟩,⟨Z2476,Z6556,Z2476,Z2476⟩⟩,⟨⟨Z281,Z3707,Z7212,Z281⟩,⟨(R (R Z1203 u23 23) u32 32),Z4668,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2053,(R Z5762 u106 106),Z2053,Z2053⟩,⟨(R u124 Z2701 124),Z6755,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z557 4),Z3885,Z7334,(R u4 Z557 4)⟩,⟨Z1473,Z5161,Z1473,Z1473⟩,⟨Z2223,Z5966,Z2223,Z2223⟩,⟨(R u117 Z2834 117),Z6865,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z718 15),Z4380,(R Z7441 u92 92),(R u15 Z718 15)⟩,⟨Z1761,Z5498,Z1761,Z1761⟩,⟨Z2365,Z6222,Z2365,Z2365⟩,⟨(R u121 Z3040 121),Z6979,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3533,Z7131,(R u4 Z152 4)⟩,⟨Z1088,(R Z4569 u106 106),(R Z7705 u92 92),Z1088⟩,⟨Z1968,Z5696,Z1968,Z1968⟩,⟨(R Z2506 u128 128),Z6634,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z3737,(R Z7245 u92 92),(R u4 Z352 4)⟩,⟨(R u96 Z1228 96),Z4701,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2071,Z5792,Z2071,Z2071⟩,⟨(R u53 Z2732 53),Z6774,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u14 Z609 14),Z4156,Z7362,(R u14 Z609 14)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5188,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2246,Z6018,Z2246,Z2246⟩,⟨Z2891,Z6901,Z2891,Z2891⟩⟩,⟨⟨(R u96 Z804 96),Z4403,Z7464,(R u96 Z804 96)⟩,⟨Z1805,Z5537,Z1805,Z1805⟩,⟨Z2403,Z6280,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7012,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3267 64),Z7049,(R u1 Z14 1)⟩,⟨Z917,Z4484,Z7554,Z917⟩,⟨(R u68 Z1853 68),Z5564,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2429,Z6338,Z2429,Z2429⟩⟩,⟨⟨(R u68 Z173 68),Z3596,Z7167,(R u68 Z173 68)⟩,⟨Z1122,Z4605,Z7779,Z1122⟩,⟨Z2007,Z5721,Z2007,Z2007⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z424 65),Z3799,Z7280,(R u65 Z424 65)⟩,⟨Z1341,Z5097,Z1341,Z1341⟩,⟨Z2141,Z5828,Z2141,Z2141⟩,⟨(R u53 Z2755 53),Z6813,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z663 14),Z4188,Z7395,(R u14 Z663 14)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5458,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2323,Z6092,Z2323,Z2323⟩,⟨(R u121 Z2936 121),Z6924,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,Z7070,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R Z4516 u106 106),(R Z7640 u92 92),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),Z5586,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u64 Z2457 64),Z6480,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z228,Z3675,Z7190,Z228⟩,⟨(R u87 Z1169 87),Z4644,Z7824,(R u87 Z1169 87)⟩,⟨Z2026,Z5745,Z2026,Z2026⟩,⟨Z2667,Z6741,Z2667,Z2667⟩⟩,⟨⟨Z529,Z3873,Z7303,Z529⟩,⟨(R Z1391 u92 92),Z5142,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2207,Z5855,Z2207,Z2207⟩,⟨(R u117 Z2787 117),Z6839,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z706 15),Z4355,Z7427,(R u15 Z706 15)⟩,⟨(R u65 Z1689 65),Z5481,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2353,Z6172,Z2353,Z2353⟩,⟨(R u57 Z3012 57),Z6943,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3467,Z7108,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),Z4552,Z7670,(R u53 Z1032 53)⟩,⟨Z1951,Z5675,Z1951,Z1951⟩,⟨Z2485,Z6588,Z2485,Z2485⟩⟩,⟨⟨(R u87 Z317 87),Z3713,Z7224,(R u87 Z317 87)⟩,⟨(R u87 Z1211 87),Z4674,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2057,(R Z5768 u106 106),Z2057,Z2057⟩,⟨(R u124 Z2706 124),Z6759,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3934 u106 106),Z7341,(R u4 Z564 4)⟩,⟨Z1481,Z5170,Z1481,Z1481⟩,⟨Z2230,Z5974,Z2230,Z2230⟩,⟨(R u117 Z2844 117),Z6871,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z722 15),Z4388,Z7449,(R u15 Z722 15)⟩,⟨Z1765,Z5504,Z1765,Z1765⟩,⟨Z2376,Z6238,Z2376,Z2376⟩,⟨(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z6992,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3547,Z7135,(R u4 Z157 4)⟩,⟨Z1100,(R Z4576 u106 106),(R Z7719 u92 92),Z1100⟩,⟨Z1973,Z5701,Z1973,Z1973⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6654,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z3756,Z7252,(R u68 Z366 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4708,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2077,Z5798,Z2077,Z2077⟩,⟨(R u117 Z2738 117),Z6780,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4162,Z7366,(R (R Z646 u78 78) u79 79)⟩,⟨(R u90 Z1533 90),Z5424,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2273,Z6036,Z2273,Z2273⟩,⟨Z2901,(R Z6906 u92 92),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z840 65),Z4408,Z7471,(R u65 Z840 65)⟩,⟨Z1815,(R Z5543 u106 106),Z1815,Z1815⟩,⟨Z2407,Z6294,Z2407,Z2407⟩,⟨(R u64 Z3174 64),Z7020,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z7055,(R u1 Z18 1)⟩,⟨Z941,Z4490,Z7574,Z941⟩,⟨(R u68 Z1860 68),Z5568,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2435,Z6378,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z186 1),Z3633,Z7176,(R u1 Z186 1)⟩,⟨Z1126,Z4616,Z7788,Z1126⟩,⟨Z2011,Z5728,Z2011,Z2011⟩,⟨Z2639,Z6725,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z431 65),Z3809,Z7287,(R u65 Z431 65)⟩,⟨Z1347,Z5107,Z1347,Z1347⟩,⟨Z2154,Z5834,Z2154,Z2154⟩,⟨(R u53 Z2759 53),Z6820,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4330 u106 106),Z7402,(R u14 Z667 14)⟩,⟨(R u96 Z1634 96),(R Z5465 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2334,Z6110,Z2334,Z2334⟩,⟨(R u121 Z2940 121),Z6928,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,Z7074,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4524,Z7645,(R u4 Z986 4)⟩,⟨Z1924,Z5659,Z1924,Z1924⟩,⟨Z2465,(R Z6494 u92 92),Z2465,Z2465⟩⟩,⟨⟨Z251,Z3683,Z7194,Z251⟩,⟨(R u87 Z1175 87),Z4652,Z7837,(R u87 Z1175 87)⟩,⟨Z2030,Z5752,Z2030,Z2030⟩,⟨(R Z2692 u60 60),Z6745,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z543,Z3877,Z7311,Z543⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5150 u106 106),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2214,Z5862,Z2214,Z2214⟩,⟨Z2806,Z6845,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z710 15),Z4364,Z7431,(R u15 Z710 15)⟩,⟨(R u65 Z1700 65),Z5487,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u14 Z2357 14),Z6194,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6960 u92 92),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3495,Z7115,(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R Z4558 u106 106),Z7675,(R u117 Z1059 117)⟩,⟨Z1959,Z5680,Z1959,Z1959⟩,⟨Z2493,Z6601,Z2493,Z2493⟩⟩,⟨⟨(R u4 Z335 4),Z3721,Z7234,(R u4 Z335 4)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z4685,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2061,(R Z5773 u106 106),Z2061,Z2061⟩,⟨Z2715,Z6764,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z581 68),Z4131,(R Z7349 u92 92),(R u68 Z581 68)⟩,⟨Z1497,Z5176,Z1497,Z1497⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6878,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u15 Z728 15),Z4393,Z7454,(R u15 Z728 15)⟩,⟨Z1787,Z5523,Z1787,Z1787⟩,⟨(R Z2395 u106 106),Z6254,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3105,Z7001,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3574,Z7142,(R u68 Z161 68)⟩,⟨Z1105,(R Z4585 u106 106),Z7737,Z1105⟩,⟨Z1977,(R Z5708 u106 106),Z1977,Z1977⟩,⟨Z2576,Z6666,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z373 68),Z3776,Z7258,(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),Z4717,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2081,Z5806,Z2081,Z2081⟩,⟨(R u117 Z2742 117),Z6784,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z650 u78 78),Z4167,Z7373,(R Z650 u78 78)⟩,⟨(R u96 Z1541 96),Z5429,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u124 Z2278 124),Z6044,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z2908,Z6910,Z2908,Z2908⟩⟩,⟨⟨Z864,Z4417,Z7476,Z864⟩,⟨(R u4 Z1822 4),(R Z5547 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u15 Z2411 15),Z6310,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R Z3207 u122 122) u128 128),Z7028,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,Z7059,(R u65 Z23 65)⟩,⟨Z952,Z4500,(R Z7584 u92 92),Z952⟩,⟨(R u53 Z1874 53),Z5573,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2444,Z6430,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z207 65),Z3642,Z7180,(R u65 Z207 65)⟩,⟨(R u87 Z1157 87),Z4625,Z7800,(R u87 Z1157 87)⟩,⟨Z2016,Z5733,Z2016,Z2016⟩,⟨Z2649,Z6733,Z2649,Z2649⟩⟩,⟨⟨(R Z464 u26 26),Z3835,Z7295,(R Z464 u26 26)⟩,⟨Z1358,Z5111,Z1358,Z1358⟩,⟨Z2160,Z5841,Z2160,Z2160⟩,⟨(R u53 Z2763 53),Z6826,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z671 14),Z4338,Z7407,(R u14 Z671 14)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z5471 u106 106),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨Z2345,Z6140,Z2345,Z2345⟩,⟨(R u121 Z2944 121),(R Z6935 u92 92),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3451,Z7078,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4533,Z7649,(R u68 Z999 68)⟩,⟨Z1939,(R Z5664 u106 106),Z1939,Z1939⟩,⟨(R u64 Z2471 64),(R Z6520 u92 92),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3691,Z7198,(R Z276 u78 78)⟩,⟨(R u87 Z1179 87),Z4658,Z7849,(R u87 Z1179 87)⟩,⟨Z2038,(R Z5757 u106 106),Z2038,Z2038⟩,⟨(R u124 Z2697 124),Z6751,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3881,Z7323,(R u4 Z548 4)⟩,⟨Z1469,(R Z5156 u106 106),Z1469,Z1469⟩,⟨Z2219,Z5871,Z2219,Z2219⟩,⟨(R u53 Z2817 53),Z6853,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z714 15),Z4373,(R Z7437 u92 92),(R u15 Z714 15)⟩,⟨Z1734,Z5493,Z1734,Z1734⟩,⟨(R u14 Z2361 14),Z6210,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u121 Z3036 121),Z6972,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3505,(R Z7123 u92 92),(R u4 Z148 4)⟩,⟨(R u117 Z1067 117),(R Z4564 u106 106),(R Z7693 u92 92),(R u117 Z1067 117)⟩,⟨Z1964,Z5688,Z1964,Z1964⟩,⟨Z2502,Z6614,Z2502,Z2502⟩⟩,⟨⟨(R u4 Z345 4),Z3729,(R Z7239 u92 92),(R u4 Z345 4)⟩,⟨(R u96 Z1222 96),Z4690,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2066,(R Z5784 u106 106),Z2066,Z2066⟩,⟨(R u53 Z2726 53),Z6769,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z595 u92 92),Z4148,Z7357,(R Z595 u92 92)⟩,⟨(R u14 Z1508 14),Z5181,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2241,Z6006,Z2241,Z2241⟩,⟨(R u64 Z2876 64),Z6892,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4398,Z7458,(R u15 (R u14 Z759 14) 15)⟩,⟨Z1791,Z5530,Z1791,Z1791⟩,⟨(R (R Z2399 u78 78) u106 106),Z6262,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7005,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3583,Z7154,(R u68 Z165 68)⟩,⟨Z1113,Z4592,Z7750,Z1113⟩,⟨Z1988,(R Z5712 u106 106),Z1988,Z1988⟩,⟨Z2585,Z6690,Z2585,Z2585⟩⟩,⟨⟨Z384,Z3783,Z7262,Z384⟩,⟨(R u90 Z1319 90),Z4730,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u57 Z2089 57),Z5816,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2747 117),Z6788,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z655 14),Z4173,Z7383,(R u14 Z655 14)⟩,⟨Z1566,Z5447,Z1566,Z1566⟩,⟨Z2295,(R Z6058 u92 92),Z2295,Z2295⟩,⟨(R u57 Z2914 57),Z6914,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z888 u26 26),Z4472,Z7483,(R Z888 u26 26)⟩,⟨(R u4 Z1831 4),Z5553,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2415,Z6318,Z2415,Z2415⟩,⟨Z3237,Z7038,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3261 u128 128),Z7046,(R u1 Z7 1)⟩,⟨(R u90 Z905 90),Z4480,Z7505,(R u90 Z905 90)⟩,⟨(R u4 Z1838 4),Z5559,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u15 Z2420 15),Z6334,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u68 Z170 68),Z3593,Z7161,(R u68 Z170 68)⟩,⟨Z1118,Z4600,Z7763,Z1118⟩,⟨Z2003,Z5718,Z2003,Z2003⟩,⟨(R Z2607 u122 122),Z6714,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z3791,Z7275,(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5093,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u121 Z2126 121),Z5822,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2752 117),Z6801,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z660 14),Z4185,Z7389,(R u14 Z660 14)⟩,⟨(R u96 Z1583 96),Z5453,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2320,Z6086,Z2320,Z2320⟩,⟨(R u57 Z2928 57),(R Z6921 u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,Z7065,(R u65 Z28 65)⟩,⟨Z970,Z4512,Z7627,Z970⟩,⟨(R u117 Z1905 117),Z5580,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2452 u79 79),Z6470,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u65 Z218 65),Z3651,Z7185,(R u65 Z218 65)⟩,⟨(R u87 Z1164 87),Z4634,Z7819,(R u87 Z1164 87)⟩,⟨Z2023,Z5739,Z2023,Z2023⟩,⟨Z2663,Z6738,Z2663,Z2663⟩⟩,⟨⟨(R u15 Z512 15),Z3861,Z7300,(R u15 Z512 15)⟩,⟨(R Z1388 u92 92),Z5134,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2196,Z5848,Z2196,Z2196⟩,⟨(R u117 Z2784 117),(R Z6834 u92 92),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z676 14),Z4349,(R Z7423 u92 92),(R u14 Z676 14)⟩,⟨Z1659,Z5477,Z1659,Z1659⟩,⟨Z2350,Z6160,Z2350,Z2350⟩,⟨Z2999,Z6940,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3462,Z7098,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z4546,Z7661,(R u68 Z1015 68)⟩,⟨Z1948,(R Z5670 u106 106),Z1948,Z1948⟩,⟨Z2481,Z6560,Z2481,Z2481⟩⟩,⟨⟨(R u15 Z290 15),Z3708,(R Z7216 u92 92),(R u15 Z290 15)⟩,⟨(R (R Z1207 u23 23) u32 32),Z4669,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2054,(R Z5764 u106 106),Z2054,Z2054⟩,⟨(R u124 Z2703 124),Z6756,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z560 4),Z3886,Z7337,(R u4 Z560 4)⟩,⟨Z1475,Z5163,Z1475,Z1475⟩,⟨Z2224,Z5968,Z2224,Z2224⟩,⟨(R u117 Z2835 117),Z6866,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4382 u106 106),Z7444,(R u15 Z719 15)⟩,⟨(R Z1762 u106 106),Z5499,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u14 Z2366 14),Z6224,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u121 Z3041 121),(R Z6983 u92 92),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3534,Z7132,(R u4 Z153 4)⟩,⟨Z1090,(R Z4572 u106 106),(R Z7709 u92 92),Z1090⟩,⟨Z1970,Z5697,Z1970,Z1970⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6638,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z3738,Z7248,(R u4 Z353 4)⟩,⟨Z1235,Z4702,Z1235,Z1235⟩,⟨Z2072,Z5794,Z2072,Z2072⟩,⟨(R u53 Z2735 53),Z6775,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z615 15),Z4157,Z7363,(R u15 Z615 15)⟩,⟨(R u96 Z1528 96),Z5189,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2264,Z6020,Z2264,Z2264⟩,⟨Z2895,Z6902,Z2895,Z2895⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4404,Z7465,(R (R Z806 u78 78) u79 79)⟩,⟨Z1808,Z5538,Z1808,Z1808⟩,⟨Z2404,Z6282,Z2404,Z2404⟩,⟨Z3158,Z7014,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3272 64),Z7050,(R u1 Z15 1)⟩,⟨Z932,Z4485,Z7561,Z932⟩,⟨(R u68 Z1854 68),Z5565,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2430,Z6340,Z2430,Z2430⟩⟩,⟨⟨(R u68 Z174 68),Z3613,Z7173,(R u68 Z174 68)⟩,⟨Z1123,Z4608,Z7783,Z1123⟩,⟨Z2008,Z5723,Z2008,Z2008⟩,⟨Z2623,(R Z6720 u92 92),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z427 65),Z3800,Z7281,(R u65 Z427 65)⟩,⟨Z1343,Z5098,Z1343,Z1343⟩,⟨Z2147,Z5830,Z2147,Z2147⟩,⟨(R u53 Z2756 53),Z6814,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u14 Z664 14),Z4321,Z7398,(R u14 Z664 14)⟩,⟨(R u87 Z1590 87),Z5460,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2325,Z6094,Z2325,Z2325⟩,⟨(R u121 Z2937 121),Z6925,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R Z7071 u92 92),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4517,(R Z7641 u92 92),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),Z5654,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u64 Z2460 64),Z6482,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u14 Z242 14),Z3677,(R Z7191 u92 92),(R u14 Z242 14)⟩,⟨(R u87 Z1172 87),Z4645,Z7827,(R u87 Z1172 87)⟩,⟨Z2027,Z5746,Z2027,Z2027⟩,⟨Z2670,Z6742,Z2670,Z2670⟩⟩,⟨⟨Z535,Z3874,Z7304,Z535⟩,⟨(R Z1392 u92 92),Z5146,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2210,Z5856,Z2210,Z2210⟩,⟨(R u117 Z2788 117),Z6842,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z707 15),Z4356,Z7428,(R u15 Z707 15)⟩,⟨(R u65 Z1692 65),Z5482,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2354,Z6174,Z2354,Z2354⟩,⟨(R u57 Z3013 57),Z6944,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3488,Z7109,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4553 u106 106),Z7671,(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1952,Z5676,Z1952,Z1952⟩,⟨Z2487,Z6590,Z2487,Z2487⟩⟩,⟨⟨(R u87 Z323 87),Z3716,Z7228,(R u87 Z323 87)⟩,⟨(R u87 Z1212 87),Z4676,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2058,(R Z5769 u106 106),Z2058,Z2058⟩,⟨(R u124 Z2707 124),Z6760,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z566 4),Z3966,(R Z7343 u92 92),(R u4 Z566 4)⟩,⟨Z1487,Z5171,Z1487,Z1487⟩,⟨Z2233,Z5978,Z2233,Z2233⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6872,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u15 Z723 15),Z4389,Z7450,(R u15 Z723 15)⟩,⟨Z1770,Z5505,Z1770,Z1770⟩,⟨Z2377,Z6242,Z2377,Z2377⟩,⟨(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z6995,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3548,Z7139,(R u4 Z158 4)⟩,⟨Z1101,(R Z4581 u106 106),(R Z7720 u92 92),Z1101⟩,⟨Z1974,Z5703,Z1974,Z1974⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6658,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z3761,Z7253,(R u68 Z367 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4713,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2078,Z5800,Z2078,Z2078⟩,⟨(R u117 Z2739 117),Z6781,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4164,Z7367,(R (R Z647 u78 78) u79 79)⟩,⟨Z1535,Z5425,Z1535,Z1535⟩,⟨(R u124 Z2274 124),Z6038,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2904,Z6907,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z843 65),Z4413,Z7472,(R u65 Z843 65)⟩,⟨Z1816,(R Z5544 u106 106),Z1816,Z1816⟩,⟨(R u15 Z2408 15),Z6298,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3183,Z7023,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,Z7056,(R u65 Z20 65)⟩,⟨(R Z942 u23 23),Z4493,Z7575,(R Z942 u23 23)⟩,⟨(R u68 Z1862 68),Z5570,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2438,Z6410,Z2438,Z2438⟩⟩,⟨⟨(R u1 Z188 1),Z3637,(R Z7177 u92 92),(R u1 Z188 1)⟩,⟨Z1127,Z4617,Z7791,Z1127⟩,⟨Z2012,Z5730,Z2012,Z2012⟩,⟨Z2645,Z6727,Z2645,Z2645⟩⟩,⟨⟨Z436,Z3823,Z7290,Z436⟩,⟨Z1349,Z5108,Z1349,Z1349⟩,⟨Z2157,Z5837,Z2157,Z2157⟩,⟨(R u53 Z2760 53),Z6821,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4332 u106 106),Z7404,(R u14 Z668 14)⟩,⟨(R u96 Z1635 96),(R Z5466 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2336,Z6122,Z2336,Z2336⟩,⟨(R u121 Z2941 121),Z6929,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3427,Z7075,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4528,Z7646,(R u4 Z987 4)⟩,⟨Z1935,Z5661,Z1935,Z1935⟩,⟨(R u64 Z2466 64),(R Z6502 u92 92),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z264,Z3684,Z7195,Z264⟩,⟨(R u87 Z1176 87),Z4653,Z7838,(R u87 Z1176 87)⟩,⟨Z2031,(R Z5753 u106 106),Z2031,Z2031⟩,⟨Z2693,Z6746,Z2693,Z2693⟩⟩,⟨⟨(R Z544 u79 79),Z3878,Z7316,(R Z544 u79 79)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R Z5151 u106 106),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨Z2215,Z5864,Z2215,Z2215⟩,⟨(R u53 Z2807 53),Z6850,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z711 15),Z4365,Z7432,(R u15 Z711 15)⟩,⟨Z1706,Z5488,Z1706,Z1706⟩,⟨(R u14 Z2358 14),Z6200,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6961,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3498,Z7116,(R u4 Z145 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4560 u106 106),Z7682,(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1961,Z5685,Z1961,Z1961⟩,⟨Z2495,Z6602,Z2495,Z2495⟩⟩,⟨⟨(R u4 Z339 4),Z3722,Z7235,(R u4 Z339 4)⟩,⟨(R u87 Z1218 87),Z4686,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2062,(R Z5777 u106 106),Z2062,Z2062⟩,⟨(R u53 Z2722 53),Z6766,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4134,(R Z7350 u92 92),(R u68 Z583 68)⟩,⟨Z1498,Z5177,Z1498,Z1498⟩,⟨Z2238,Z5994,Z2238,Z2238⟩,⟨Z2859,Z6884,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z729 15),Z4394,Z7455,(R u15 Z729 15)⟩,⟨Z1788,Z5525,Z1788,Z1788⟩,⟨(R (R Z2396 u78 78) u106 106),Z6256,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7002,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3575,Z7146,(R u68 Z162 68)⟩,⟨Z1107,(R Z4586 u106 106),Z7738,Z1107⟩,⟨Z1982,(R Z5709 u106 106),Z1982,Z1982⟩,⟨Z2581,Z6674,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z377 68),Z3778,Z7259,(R u68 Z377 68)⟩,⟨(R u121 Z1277 121),Z4719,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2082,Z5809,Z2082,Z2082⟩,⟨(R u117 Z2743 117),Z6785,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z651 u79 79),Z4168,Z7374,(R Z651 u79 79)⟩,⟨(R u90 Z1544 90),Z5430,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u124 Z2285 124),Z6046,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z2909 u128 128),Z6911,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z877,Z4418,Z7477,Z877⟩,⟨(R u4 Z1825 4),(R Z5549 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2412,Z6312,Z2412,Z2412⟩,⟨(R Z3208 u128 128),Z7031,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3341,Z7061,(R u65 Z24 65)⟩,⟨(R u87 Z954 87),Z4505,(R Z7586 u92 92),(R u87 Z954 87)⟩,⟨(R u53 Z1879 53),Z5575,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2448,Z6440,Z2448,Z2448⟩⟩,⟨⟨(R u65 Z208 65),Z3644,Z7181,(R u65 Z208 65)⟩,⟨(R u87 Z1158 87),Z4626,Z7803,(R u87 Z1158 87)⟩,⟨Z2018,Z5734,Z2018,Z2018⟩,⟨Z2658,Z6734,Z2658,Z2658⟩⟩,⟨⟨(R u90 Z469 90),Z3837,(R Z7296 u92 92),(R u90 Z469 90)⟩,⟨Z1367,Z5114,Z1367,Z1367⟩,⟨Z2161,Z5842,Z2161,Z2161⟩,⟨(R u117 Z2780 117),Z6827,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u14 Z672 14),Z4342,Z7411,(R u14 Z672 14)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z5472 u106 106),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2346,Z6146,Z2346,Z2346⟩,⟨(R (R u121 Z2945 121) u122 122),Z6936,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3454,Z7079,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z4537,Z7650,(R u68 Z1002 68)⟩,⟨Z1942,(R Z5665 u106 106),Z1942,Z1942⟩,⟨Z2472,(R Z6524 u92 92),Z2472,Z2472⟩⟩,⟨⟨Z277,Z3692,Z7199,Z277⟩,⟨(R u87 Z1180 87),Z4660,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2044,(R Z5759 u106 106),Z2044,Z2044⟩,⟨Z2698,Z6752,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z551 4),Z3882,Z7328,(R u4 Z551 4)⟩,⟨Z1470,Z5157,Z1470,Z1470⟩,⟨Z2220,Z5954,Z2220,Z2220⟩,⟨(R u53 Z2818 53),Z6856,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z715 15),Z4374,(R Z7438 u92 92),(R u15 Z715 15)⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨Z2362,Z6214,Z2362,Z2362⟩,⟨(R u121 Z3037 121),Z6973,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3527,(R Z7124 u92 92),(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),(R Z4565 u106 106),(R Z7694 u92 92),(R u117 Z1069 117)⟩,⟨Z1965,Z5689,Z1965,Z1965⟩,⟨(R Z2503 u128 128),Z6618,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z3730,(R Z7241 u92 92),(R u4 Z346 4)⟩,⟨(R u96 Z1223 96),Z4692,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2067,(R Z5785 u106 106),Z2067,Z2067⟩,⟨(R u53 Z2728 53),Z6770,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z599,(R Z4149 u106 106),Z7358,Z599⟩,⟨Z1509,Z5182,Z1509,Z1509⟩,⟨Z2242,Z6010,Z2242,Z2242⟩,⟨(R u64 Z2877 64),Z6895,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4400,Z7459,(R u15 (R u14 Z760 14) 15)⟩,⟨Z1796,Z5531,Z1796,Z1796⟩,⟨(R (R Z2400 u78 78) u106 106),Z6266,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7006,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3585,Z7155,(R u68 Z166 68)⟩,⟨Z1114,Z4593,Z7751,Z1114⟩,⟨Z1995,(R Z5713 u106 106),Z1995,Z1995⟩,⟨Z2598,Z6692,Z2598,Z2598⟩⟩,⟨⟨Z387,Z3784,Z7266,Z387⟩,⟨(R u90 Z1320 90),Z4732,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u57 Z2095 57),Z5817,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2748 117),Z6789,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z656 14),Z4174,Z7384,(R u14 Z656 14)⟩,⟨(R u15 Z1569 15),Z5448,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2299,Z6070,Z2299,Z2299⟩,⟨(R u57 Z2917 57),Z6915,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z890 u26 26),(R Z4473 u106 106),Z7484,(R Z890 u26 26)⟩,⟨(R u4 Z1833 4),Z5554,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u15 Z2416 15),Z6322,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3256,Z7040,Z3256,Z3256⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3263,Z7047,(R u1 Z11 1)⟩,⟨(R u90 Z908 90),Z4481,Z7535,(R u90 Z908 90)⟩,⟨(R u68 Z1848 68),Z5561,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u15 Z2421 15),Z6336,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u68 Z171 68),Z3594,Z7163,(R u68 Z171 68)⟩,⟨Z1119,Z4601,Z7772,Z1119⟩,⟨Z2004,Z5719,Z2004,Z2004⟩,⟨(R Z2608 u122 122),Z6715,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z3793,Z7278,(R u65 Z421 65)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5095,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u121 Z2128 121),Z5826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2753,Z6802,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z661 14),Z4186,Z7392,(R u14 Z661 14)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5455,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2321,Z6088,Z2321,Z2321⟩,⟨(R u57 Z2929 57),Z6922,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z7066,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4513 u106 106),(R Z7633 u92 92),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z5582,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2453 u79 79),Z6474,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u65 Z219 65),Z3671,Z7186,(R u65 Z219 65)⟩,⟨(R u87 Z1165 87),Z4641,Z7820,(R u87 Z1165 87)⟩,⟨Z2024,Z5741,Z2024,Z2024⟩,⟨Z2665,Z6739,Z2665,Z2665⟩⟩,⟨⟨Z517,Z3866,Z7301,Z517⟩,⟨(R Z1389 u92 92),Z5136,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2198,Z5849,Z2198,Z2198⟩,⟨(R u117 Z2785 117),(R Z6835 u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z677 14),Z4353,Z7424,(R u14 Z677 14)⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2351,Z6162,Z2351,Z2351⟩,⟨(R u57 Z3010 57),Z6941,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3463,Z7103,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z4548,Z7663,Z1023⟩,⟨Z1949,(R Z5671 u106 106),Z1949,Z1949⟩,⟨Z2482,Z6570,Z2482,Z2482⟩⟩,⟨⟨(R Z304 u23 23),Z3710,Z7220,(R Z304 u23 23)⟩,⟨(R Z1208 u32 32),Z4672,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2055,(R Z5766 u106 106),Z2055,Z2055⟩,⟨Z2704,Z6757,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z561 4),Z3887,Z7339,(R u4 Z561 4)⟩,⟨Z1476,Z5164,Z1476,Z1476⟩,⟨Z2225,Z5970,Z2225,Z2225⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6869,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4384 u106 106),Z7447,(R u15 Z720 15)⟩,⟨(R Z1763 u106 106),Z5501,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u14 Z2367 14),Z6234,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u124 Z3086 124),(R Z6988 u92 92),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3545,Z7133,(R u4 Z154 4)⟩,⟨Z1097,(R Z4573 u106 106),(R Z7715 u92 92),Z1097⟩,⟨Z1971,Z5698,Z1971,Z1971⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6642,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z3739,Z7250,(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),Z4704,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2073,Z5795,Z2073,Z2073⟩,⟨(R u53 Z2736 53),Z6776,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z644,Z4158,Z7364,Z644⟩,⟨(R u96 Z1530 96),Z5192,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2267 u60 60),Z6022,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2897,Z6904,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z814 1),Z4405,Z7466,(R u1 Z814 1)⟩,⟨Z1813,Z5540,Z1813,Z1813⟩,⟨(R u15 Z2405 15),Z6284,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3170 64),Z7018,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3278 64),Z7051,(R u1 Z16 1)⟩,⟨(R Z938 u23 23),Z4488,(R Z7567 u92 92),(R Z938 u23 23)⟩,⟨(R u68 Z1857 68),Z5566,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2432,Z6342,Z2432,Z2432⟩⟩,⟨⟨Z175,Z3620,Z7174,Z175⟩,⟨Z1124,Z4613,Z7784,Z1124⟩,⟨Z2009,Z5724,Z2009,Z2009⟩,⟨Z2634,Z6722,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z428 65),Z3806,Z7283,(R u65 Z428 65)⟩,⟨Z1344,Z5100,Z1344,Z1344⟩,⟨Z2149,Z5831,Z2149,Z2149⟩,⟨(R u53 Z2757 53),(R Z6818 u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 Z665 14),Z4322,Z7399,(R u14 Z665 14)⟩,⟨(R u87 Z1594 87),Z5462,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2328,Z6106,Z2328,Z2328⟩,⟨(R u121 Z2938 121),Z6926,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,Z7072,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4520,Z7643,(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),Z5656,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u64 Z2462 64),Z6484,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u14 Z243 14),Z3679,Z7192,(R u14 Z243 14)⟩,⟨(R u87 Z1173 87),Z4648,Z7833,(R u87 Z1173 87)⟩,⟨Z2028,Z5748,Z2028,Z2028⟩,⟨(R Z2690 u60 60),Z6743,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z540 u79 79),Z3875,Z7305,(R Z540 u79 79)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5147,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2212,Z5858,Z2212,Z2212⟩,⟨(R u117 Z2789 117),Z6843,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z708 15),Z4361,Z7429,(R u15 Z708 15)⟩,⟨(R u65 Z1694 65),Z5484,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u14 Z2355 14),Z6176,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u57 Z3014 57),Z6955,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3489,Z7112,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4556 u106 106),Z7673,(R u117 Z1056 117)⟩,⟨Z1954,Z5678,Z1954,Z1954⟩,⟨Z2489,Z6592,Z2489,Z2489⟩⟩,⟨⟨(R Z329 u79 79),Z3718,Z7229,(R Z329 u79 79)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z4677,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2059,(R Z5770 u106 106),Z2059,Z2059⟩,⟨(R u124 Z2709 124),Z6761,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z574 68),Z3970,(R Z7344 u92 92),(R u68 Z574 68)⟩,⟨Z1495,Z5172,Z1495,Z1495⟩,⟨Z2234,Z5982,Z2234,Z2234⟩,⟨(R u117 Z2846 117),Z6874,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z724 15),Z4390,Z7451,(R u15 Z724 15)⟩,⟨Z1773,Z5508,Z1773,Z1773⟩,⟨Z2382,Z6246,Z2382,Z2382⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),Z6997,(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3550,Z7140,(R u68 Z159 68)⟩,⟨Z1102,(R Z4582 u106 106),(R Z7723 u92 92),Z1102⟩,⟨Z1975,Z5704,Z1975,Z1975⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6660,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z371 68),Z3763,Z7254,(R u68 Z371 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4714,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2079,Z5801,Z2079,Z2079⟩,⟨(R u117 Z2740 117),(R Z6782 u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4165,Z7368,(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 (R u90 Z1537 90) 96),Z5426,(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2275,Z6040,Z2275,Z2275⟩,⟨(R Z2906 u128 128),Z6908,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4414,Z7474,(R u65 Z845 65)⟩,⟨Z1817,(R Z5545 u106 106),Z1817,Z1817⟩,⟨Z2409,Z6302,Z2409,Z2409⟩,⟨(R (R Z3205 u122 122) u128 128),Z7024,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R Z7057 u92 92),(R u65 Z21 65)⟩,⟨(R u87 Z948 87),Z4497,Z7576,(R u87 Z948 87)⟩,⟨(R u68 Z1863 68),Z5571,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2439,Z6418,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z202 65),Z3639,Z7178,(R u65 Z202 65)⟩,⟨Z1128,Z4620,Z7797,Z1128⟩,⟨Z2013,Z5731,Z2013,Z2013⟩,⟨Z2647,Z6728,Z2647,Z2647⟩⟩,⟨⟨Z440,Z3830,Z7293,Z440⟩,⟨Z1353,Z5109,Z1353,Z1353⟩,⟨Z2158,Z5838,Z2158,Z2158⟩,⟨(R u53 Z2761 53),Z6823,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 Z669 14),Z4334,Z7405,(R u14 Z669 14)⟩,⟨(R u96 Z1640 96),(R Z5467 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2342,Z6130,Z2342,Z2342⟩,⟨(R u121 Z2942 121),Z6933,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3428,Z7076,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4529,Z7647,(R u4 Z989 4)⟩,⟨Z1937,Z5662,Z1937,Z1937⟩,⟨(R u64 Z2468 64),(R Z6510 u92 92),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z270,Z3686,Z7196,Z270⟩,⟨(R u87 Z1177 87),Z4656,Z7840,(R u87 Z1177 87)⟩,⟨Z2032,(R Z5754 u106 106),Z2032,Z2032⟩,⟨(R u124 Z2694 124),Z6748,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z545 u79 79),Z3879,Z7317,(R Z545 u79 79)⟩,⟨Z1447,(R Z5153 u106 106),Z1447,Z1447⟩,⟨Z2216,Z5865,Z2216,Z2216⟩,⟨(R u53 Z2808 53),Z6851,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z712 15),Z4366,(R Z7434 u92 92),(R u15 Z712 15)⟩,⟨Z1712,Z5490,Z1712,Z1712⟩,⟨Z2359,Z6202,Z2359,Z2359⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6964,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3500,(R Z7118 u92 92),(R u4 Z146 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4561 u106 106),Z7683,(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1962,Z5686,Z1962,Z1962⟩,⟨Z2498,Z6606,Z2498,Z2498⟩⟩,⟨⟨(R u4 Z340 4),Z3725,Z7236,(R u4 Z340 4)⟩,⟨(R u96 Z1219 96),Z4688,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2064,(R Z5778 u106 106),Z2064,Z2064⟩,⟨(R u53 Z2724 53),Z6767,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4141,Z7353,(R u68 Z587 68)⟩,⟨Z1499,Z5178,Z1499,Z1499⟩,⟨Z2239,Z5998,Z2239,Z2239⟩,⟨(R u64 Z2868 64),Z6885,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u15 Z731 15),Z4396,Z7456,(R u15 Z731 15)⟩,⟨Z1789,Z5527,Z1789,Z1789⟩,⟨(R (R Z2397 u78 78) u106 106),Z6258,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7003,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3581,Z7148,(R u68 Z163 68)⟩,⟨Z1108,(R Z4588 u106 106),Z7742,Z1108⟩,⟨Z1984,(R Z5710 u106 106),Z1984,Z1984⟩,⟨Z2582,Z6678,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z378 68),Z3780,Z7260,(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),Z4720,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5812,Z2083,Z2083⟩,⟨(R u117 Z2744 117),Z6786,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u14 Z653 14),Z4169,Z7379,(R u14 Z653 14)⟩,⟨Z1553,(R Z5444 u106 106),Z1553,Z1553⟩,⟨(R u124 Z2287 124),Z6050,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z2910 u128 128),Z6912,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z885 u26 26),Z4420,Z7479,(R Z885 u26 26)⟩,⟨(R u4 Z1827 4),(R Z5550 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2413,Z6314,Z2413,Z2413⟩,⟨Z3211,Z7034,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,Z7062,(R u65 Z25 65)⟩,⟨Z958,Z4506,Z7602,Z958⟩,⟨(R u53 Z1885 53),Z5576,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2449 u79 79),Z6454,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u65 Z212 65),Z3645,Z7182,(R u65 Z212 65)⟩,⟨(R u87 Z1160 87),Z4628,Z7804,(R u87 Z1160 87)⟩,⟨Z2020,Z5736,Z2020,Z2020⟩,⟨Z2660,Z6735,Z2660,Z2660⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3839,Z7297,(R (R Z488 u78 78) u106 106)⟩,⟨Z1379,(R Z5128 u106 106),Z1379,Z1379⟩,⟨Z2162,Z5843,Z2162,Z2162⟩,⟨(R u117 Z2781 117),(R Z6829 u92 92),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u14 Z673 14),Z4344,(R Z7412 u92 92),(R u14 Z673 14)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5474,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2347,Z6154,Z2347,Z2347⟩,⟨(R u57 Z2951 57),Z6937,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3455,Z7080,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4538,Z7656,(R u68 Z1006 68)⟩,⟨Z1945,(R Z5666 u106 106),Z1945,Z1945⟩,⟨(R u64 Z2473 64),Z6538,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R Z279 u78 78),Z3694,Z7200,(R Z279 u78 78)⟩,⟨(R u87 Z1181 87),Z4665,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2051,(R Z5760 u106 106),Z2051,Z2051⟩,⟨Z2699,(R Z6753 u92 92),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z554 4),Z3883,Z7329,(R u4 Z554 4)⟩,⟨Z1471,Z5158,Z1471,Z1471⟩,⟨Z2221,Z5958,Z2221,Z2221⟩,⟨(R u53 Z2820 53),Z6859,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z716 15),Z4376,(R Z7439 u92 92),(R u15 Z716 15)⟩,⟨Z1750,Z5495,Z1750,Z1750⟩,⟨(R u14 Z2363 14),Z6218,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u121 Z3038 121),Z6976,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3530,(R Z7125 u92 92),(R u4 Z150 4)⟩,⟨Z1076,(R Z4566 u106 106),(R Z7701 u92 92),Z1076⟩,⟨Z1966,Z5691,Z1966,Z1966⟩,⟨(R Z2504 u128 128),Z6622,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z3733,(R Z7243 u92 92),(R u4 Z347 4)⟩,⟨Z1224,Z4693,Z1224,Z1224⟩,⟨Z2068,(R Z5788 u106 106),Z2068,Z2068⟩,⟨(R u53 Z2729 53),Z6772,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4150 u106 106),Z7359,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u14 Z1510 14),Z5183,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2243,Z6014,Z2243,Z2243⟩,⟨Z2878,Z6897,Z2878,Z2878⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4401,Z7461,(R u15 (R u14 Z762 14) 15)⟩,⟨Z1802,Z5535,Z1802,Z1802⟩,⟨Z2401,Z6270,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7009,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3586,Z7158,(R u68 Z167 68)⟩,⟨Z1115,Z4596,Z7755,Z1115⟩,⟨Z1998,(R Z5715 u106 106),Z1998,Z1998⟩,⟨Z2599,Z6694,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z389 1),Z3786,Z7268,(R u1 Z389 1)⟩,⟨(R u90 Z1331 90),Z5090,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u121 Z2121 121),Z5818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2749 117),Z6790,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u14 Z657 14),Z4181,Z7385,(R u14 Z657 14)⟩,⟨(R u15 Z1572 15),Z5449,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2316,Z6074,Z2316,Z2316⟩,⟨(R u57 Z2918 57),Z6917,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u90 Z895 90),(R Z4474 u106 106),Z7486,(R u90 Z895 90)⟩,⟨(R u4 Z1834 4),Z5555,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u15 Z2417 15),Z6326,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3258 u128 128),(R Z7042 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38125 ok38125)
