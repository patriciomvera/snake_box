import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s38231 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326217) (lf 8117540257918819696672) (lf 90117)) (node (lf 11476983971) (lf 918839886025949248) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 8486529200181396406336) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825364353055) (lf 1044959919126413348) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1384601) (lf 3473719) (lf 1384601) (lf 1384601)) (node (lf 12685025421) (lf 16912539772) (lf 12685025421) (lf 12685025421)) (node (lf 7047159881) (lf 139652607492186) (lf 7047159881) (lf 7047159881)) (node (lf 15638257833) (lf 891816086956720188) (lf 15638257833) (lf 15638257833))) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930803) (lf 1116998268757737518) (lf 34638441930803) (lf 34638441930803)) (node (lf 122609573945543) (lf 1130506870092955662) (lf 122609573945543) (lf 122609573945543)) (node (lf 811059) (lf 8117423153333391573004) (lf 811059) (lf 811059))) (node (node (lf 14832377997) (lf 1026907585519583262) (lf 14832377997) (lf 14832377997)) (node (lf 12685107381) (lf 1144027563506122806) (lf 12685107381) (lf 12685107381)) (node (lf 135804250415255) (lf 1022438071759241238) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456441) (lf 8117288049742616723476) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597575) (lf 3293461) (lf 8117459196424061763622) (lf 1597575)) (node (lf 56628540153895) (lf 1144019867394883648) (lf 56628540153895) (lf 56628540153895)) (node (lf 97322144410151951708749891) (lf 136353133035596) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144036915530023070) (lf 1130522264866586662) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 9887797105876965343236) (lf 3178821) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450033) (lf 1144052852273938439) (lf 1450033) (lf 1450033)) (node (lf 6107521035) (lf 9372081023002843512934) (lf 6107521035) (lf 6107521035)) (node (lf 1007727) (lf 1022425979815510078) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 3228009) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 16912449582) (lf 66524279136309) (lf 66524279136309)) (node (lf 1513254010252525640) (lf 1044959917650018318) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1859763) (lf 6936651389728249266190) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165851) (lf 136348502523950) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738356244535) (lf 1117018059967332406) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900403601495359512) (lf 124808529051674) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007675) (lf 999881586956779542) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1613957) (lf 3211553) (lf 8117504244514963456060) (lf 1613957)) (node (lf 7046766631) (lf 688135) (lf 7046766631) (lf 7046766631)) (node (lf 125907840344261) (lf 136353267253326) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 1130512369932877872) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 711647915559436422) (lf 3408207) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550840499) (lf 105563719991326) (lf 12550840499) (lf 12550840499)) (node (lf 100344237589254090412032012) (lf 1022420478901846028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1126030763894587562) (lf 1022438074846249028) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 1677910037) (lf 3506547) (lf 1677910037) (lf 1677910037)) (node (lf 1116998273120764056) (lf 8412580087702768582708) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 6107619411) (lf 1022425976996937748) (lf 6107619411) (lf 6107619411)) (node (lf 16712114357) (lf 6493974567954688507918) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014166282391) (lf 1035926879402246196) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216672815) (lf 12482936890) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608357357961242) (lf 1022420480244023328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523604031) (lf 8117414151631694954518) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 335897) (lf 3359023) (lf 8191345275000580702288) (lf 335897)) (node (lf 15637881001) (lf 14630838362) (lf 15637881001) (lf 15637881001)) (node (lf 127008023109831) (lf 17046683732) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288167) (lf 1130512370469748792) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9731956877) (lf 3473751) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 8486529181489698734110) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990906280989720716) (lf 1130484879860072462) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040927441) (lf 1022438075651555408) (lf 16040927441) (lf 16040927441))) (node (node (lf 14563877013) (lf 3359103) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559979) (lf 9372080995515052818484) (lf 105016045559979) (lf 105016045559979)) (node (lf 48934106587159) (lf 1022413882503069718) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114800375) (lf 8117414147233648443406) (lf 17114800375) (lf 17114800375))) (node (node (lf 35736342749201) (lf 139646903238710) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356228129) (lf 7896134310629814681664) (lf 35738356228129) (lf 35738356228129)) (node (lf 68725718556749) (lf 1022439171941974048) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195139) (lf 999895880608120858) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286731) (lf 3260685) (lf 7010609514903689986084) (lf 286731)) (node (lf 55528894275619) (lf 105562042433600) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691323553) (lf 9372081002112122585152) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612375) (lf 1130504672680280102) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1138699) (lf 3227961) (lf 1138699) (lf 1138699)) (node (lf 103365905563788) (lf 17046757502) (lf 103365905563788) (lf 103365905563788)) (node (lf 15638012103) (lf 136354743648356) (lf 15638012103) (lf 15638012103)) (node (lf 15638241449) (lf 1022431477239513148) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161207443) (lf 3391845) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 1117004865827602478) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609439695047) (lf 1022425976594284558) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056437) (lf 8191345237617185357836) (lf 2056437) (lf 2056437))) (node (node (lf 14832607381) (lf 1144001175831429150) (lf 14832607381) (lf 14832607381)) (node (lf 16980091067) (lf 138546787287094) (lf 16980091067) (lf 16980091067)) (node (lf 135804653068439) (lf 1044959918186889238) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905641107641) (lf 8117396136133673811988) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335443) (lf 3227927) (lf 7231970454783723536440) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1144026464598868044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 9150621000632472748108) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1130525563401519142) (lf 843875) (lf 843875))) (node (node (lf 13758472331) (lf 3293509) (lf 13758472331) (lf 13758472331)) (node (lf 1369129474381381648) (lf 98966650126366) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 13758980235) (lf 1022398488668962828) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1022435875420307518) (lf 811051) (lf 811051))) (node (node (lf 84023517438318590189256710) (lf 3359083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94300641405253634983526424) (lf 1144052852273938478) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1513254010118275088) (lf 1022407285298987028) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8389599349) (lf 8191029986742780477454) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121423) (lf 98964972421172) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356211759) (lf 1144052852273938486) (lf 35738356211759) (lf 35738356211759)) (node (lf 136354006221000) (lf 124809334456346) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056379) (lf 7010483406417541988374) (lf 2056379) (lf 2056379)))) (node (node (node (lf 581639) (lf 3326241) (lf 7969885257028256448574) (lf 581639)) (node (lf 3825606697) (lf 126452897726548) (lf 3825606697) (lf 3825606697)) (node (lf 1026932878448541828) (lf 9372081009808703979598) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705543946405) (lf 1022438073504071728) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 927828394254614662) (lf 3211601) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12550824083) (lf 113260301500446) (lf 12550824083) (lf 12550824083)) (node (lf 114912724082885) (lf 1022425976460066828) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 1044959921273897028) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797333) (lf 3408249) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 113261777895476) (lf 1531963) (lf 1531963)) (node (lf 14698569923) (lf 1022435872601735188) (lf 14698569923) (lf 14698569923)) (node (lf 1135043461982748852) (lf 7231844330904412749838) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 122608365609119) (lf 105562042269750) (lf 122608365609119) (lf 122608365609119)) (node (lf 140200686117051) (lf 125356808634426) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610379350227) (lf 1022424878290599968) (lf 122610379350227) (lf 122610379350227)) (node (lf 1148555360443678942) (lf 8117450180428713984022) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1106053) (lf 3506479) (lf 1106053) (lf 1106053)) (node (lf 3154468875) (lf 15301910628) (lf 3154468875) (lf 3154468875)) (node (lf 8486466157489772093574) (lf 9298140915524447191126) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8781695141208057757862) (lf 1022435875017654328) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10805715085) (lf 3227993) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 105557411676206) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028331806791) (lf 137998238957582) (lf 61028331806791) (lf 61028331806791)) (node (lf 15973810384) (lf 1044959922079203408) (lf 15973810384) (lf 15973810384))) (node (node (lf 50031738740763) (lf 3473791) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004373065261226) (lf 1135009369000722486) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 48934106488855) (lf 1022420479572934678) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 7969876223440722624526) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297071879269629968) (lf 927843786880041018) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4362592289) (lf 9150512907644345892928) (lf 4362592289) (lf 4362592289)) (node (lf 16980353229) (lf 1022418281489170468) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 972885277557686298) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548899) (lf 3244303) (lf 7674674288259443916838) (lf 548899)) (node (lf 88255274414891845003001860) (lf 12885991488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115288670369) (lf 13690896460) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612319) (lf 1022421580158320678) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1812062219) (lf 3391803) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 1135032459483644004) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564335817) (lf 138553901154406) (lf 14564335817) (lf 14564335817)) (node (lf 16712016041) (lf 1130522266342981692) (lf 16712016041) (lf 16712016041))) (node (node (lf 10182836929063844724740) (lf 3359079) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307680279) (lf 1144027563506122798) (lf 34638307680279) (lf 34638307680279)) (node (lf 8191291231262545068174) (lf 972855591482097678) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056439) (lf 6124985643284297842702) (lf 2056439) (lf 2056439))) (node (node (lf 120958896832660) (lf 113258757996590) (lf 120958896832660) (lf 120958896832660)) (node (lf 1581245) (lf 1035947767908483126) (lf 1581245) (lf 1581245)) (node (lf 9076798002144061571222) (lf 124805710135322) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521802424) (lf 720658405899059222) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1089541) (lf 3162395) (lf 8117540271112959230008) (lf 1089541)) (node (lf 1035920284480454790) (lf 13825531982) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55530505150531) (lf 13825114190) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892579) (lf 846773493613166640) (lf 1892579) (lf 1892579))) (node (node (lf 1171471) (lf 3227975) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 1026907583170396190) (lf 12953460905) (lf 12953460905)) (node (lf 14698504387) (lf 1130491476795719692) (lf 14698504387) (lf 14698504387)) (node (lf 2056431) (lf 1130525565012131902) (lf 2056431) (lf 2056431))) (node (node (lf 118208171548823) (lf 3506539) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 1035926877187260468) (lf 106115288703129) (lf 106115288703129)) (node (lf 14027432137) (lf 1022418280415428628) (lf 14027432137) (lf 14027432137)) (node (lf 8389566565) (lf 828740400520052750) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882915351) (lf 98961684070407) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823350956063) (lf 8412580091001303466042) (lf 69823350956063) (lf 69823350956063)) (node (lf 1117012018962432152) (lf 1130493677161185312) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389500989) (lf 8117288050842128351254) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1630343) (lf 3260709) (lf 8191291221909447508030) (lf 1630343)) (node (lf 11879653543) (lf 14362402902) (lf 11879653543) (lf 11879653543)) (node (lf 56630687899719) (lf 1035945568885194836) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099004218327990436) (lf 1044959919931719728) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 3288473615) (lf 3375445) (lf 3288473615) (lf 3288473615)) (node (lf 33538661834773) (lf 10603888670) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510062301381) (lf 1022435872064864268) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 1130522267014070342) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972959257) (lf 3219847) (lf 5972959257) (lf 5972959257)) (node (lf 33539064422427) (lf 119858847760436) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133264076821) (lf 1044959918052671508) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 6789149494732342476814) (lf 8121147479) (lf 8121147479))) (node (node (lf 122608365592719) (lf 1089590) (lf 122608365592719) (lf 122608365592719)) (node (lf 139650863194298) (lf 139650460008506) (lf 139650863194298) (lf 139650863194298)) (node (lf 1126021967399051474) (lf 1022431475360464928) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9408965512754617893054) (lf 846764694902669338) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1646727) (lf 3309873) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 15436144742) (lf 12550758563) (lf 12550758563)) (node (lf 5436416071) (lf 138552827412566) (lf 5436416071) (lf 5436416071)) (node (lf 13282128667113555558440) (lf 1022439173552586808) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14027071633) (lf 3359067) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025317) (lf 139646432886830) (lf 134702591025317) (lf 134702591025317)) (node (lf 43435743043599) (lf 1022408384407977998) (lf 43435743043599) (lf 43435743043599)) (node (lf 15570960560) (lf 1044953867785887832) (lf 15570960560) (lf 15570960560))) (node (node (lf 10404368998033136959498) (lf 3309953) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738222026805) (lf 1026926274868150326) (lf 35738222026805) (lf 35738222026805)) (node (lf 103367511432038939215151126) (lf 1022424877619511318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147497) (lf 8191345238716696985614) (lf 8121147497) (lf 8121147497))) (node (node (lf 12953329823) (lf 12483354682) (lf 12953329823) (lf 12953329823)) (node (lf 35738221944865) (lf 8043744292016778559552) (lf 35738221944865) (lf 35738221944865)) (node (lf 69825364451415) (lf 1022421580024102948) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 6789149504627947126816) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 7305766428382346068006) (lf 1335429)) (node (lf 15369412773) (lf 1035933476337795136) (lf 15369412773) (lf 15369412773)) (node (lf 869299194036617376) (lf 119860458373196) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202699514015) (lf 1130512369261789222) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 13624270987) (lf 3522875) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1135033558995271782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302231115) (lf 139654889193596) (lf 5302231115) (lf 5302231115)) (node (lf 1007725) (lf 1044938474623098940) (lf 1007725) (lf 1007725))) (node (node (lf 10182981059645284720644) (lf 3506535) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730988573316399126) (lf 14630469678) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8781650092016033906830) (lf 1022438071222370318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056419) (lf 675618011176157198) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 1105966) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 16643981366) (lf 16980091061) (lf 16980091061)) (node (lf 1777753) (lf 124807320944666) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 855766396733440022) (lf 2056315) (lf 2056315)))) (node (node (node (lf 565253) (lf 3408159) (lf 8191210156016643063868) (lf 565253)) (node (lf 1384489) (lf 1144027564110495822) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 119860592590926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971973) (lf 1130507971886301232) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 81605370651179753903570950) (lf 3375437) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959857203) (lf 9371783745845017919518) (lf 3959857203) (lf 3959857203)) (node (lf 44535388872717) (lf 1130500272888872972) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 1022431477776384068) (lf 1859755) (lf 1859755))) (node (node (lf 963853893275631750) (lf 3359091) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136902151184553) (lf 9371783757939645825076) (lf 136902151184553) (lf 136902151184553)) (node (lf 5839167571) (lf 1130506870495608852) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 972855590743392270) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882882575) (lf 12080701492) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638576082975) (lf 9298077849736501100602) (lf 34638576082975) (lf 34638576082975)) (node (lf 52233044189211) (lf 1130500274231050272) (lf 52233044189211) (lf 52233044189211)) (node (lf 139105000128700) (lf 7674593214670058078230) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 335877) (lf 3227943) (lf 8117504248913009967172) (lf 335877)) (node (lf 12416524453) (lf 1144031962157006934) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 15301640276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 1022421581366280248) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 3490133) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 126454441230366) (lf 31339638464533) (lf 31339638464533)) (node (lf 990906280989769924) (lf 1022439170599796748) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1958095) (lf 1130525565549002822) (lf 1958095) (lf 1958095))) (node (node (lf 12416393367) (lf 3441021) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 138550545711156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 102762974726248130400632852) (lf 1130491477466808342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 7010591488410552565774) (lf 8523800631) (lf 8523800631))) (node (node (lf 999903581619609742) (lf 126452763508790) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 139650796044446) (lf 9372080998813587701818) (lf 139650796044446) (lf 139650796044446)) (node (lf 1810525) (lf 1130522264463933472) (lf 1810525) (lf 1810525)) (node (lf 8389599297) (lf 972865486348091418) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1646725) (lf 3522869) (lf 1646725) (lf 1646725)) (node (lf 11879669901) (lf 16644104312) (lf 11879669901) (lf 11879669901)) (node (lf 5973286981) (lf 125358956118106) (lf 5973286981) (lf 5973286981)) (node (lf 15638257893) (lf 1130507972691607612) (lf 15638257893) (lf 15638257893))) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 927847081589604398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364644899552838074382) (lf 1022418280012775438) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974947) (lf 1044959922884509788) (lf 974947) (lf 974947))) (node (node (lf 10805747853) (lf 86870478979102) (lf 10805747853) (lf 10805747853)) (node (lf 106115557187765) (lf 1035940071326974006) (lf 106115557187765) (lf 106115557187765)) (node (lf 122610110881991) (lf 1130517865746268182) (lf 122610110881991) (lf 122610110881991)) (node (lf 8120901689) (lf 8117243013746342936596) (lf 8120901689) (lf 8120901689))) (node (node (lf 864779649745617040) (lf 1035930177937129530) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4362543153) (lf 126456722931776) (lf 4362543153) (lf 4362543153)) (node (lf 69825364451359) (lf 1022431475628900388) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211529) (lf 8117396142730743578656) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 6789149506826970382372) (lf 90119)) (node (lf 12013854883) (lf 918839886160166976) (lf 12013854883) (lf 12013854883)) (node (lf 106115691421857) (lf 9298185939426093072448) (lf 106115691421857) (lf 106115691421857)) (node (lf 12913148743045081579550) (lf 1022413883576811558) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1646745) (lf 3506487) (lf 1646745) (lf 1646745)) (node (lf 12684927117) (lf 17046683653) (lf 12684927117) (lf 12684927117)) (node (lf 13490512069) (lf 8486529214475047567450) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 1022425979681292348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013707411) (lf 3342687) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1135012667535654958) (lf 31339772796967) (lf 31339772796967)) (node (lf 131405666967751) (lf 1130507969604599822) (lf 131405666967751) (lf 131405666967751)) (node (lf 679987) (lf 8191210129628363997196) (lf 679987) (lf 679987))) (node (node (lf 14832607393) (lf 1035914784774340638) (lf 14832607393) (lf 14832607393)) (node (lf 139100906021045) (lf 119852807913526) (lf 139100906021045) (lf 139100906021045)) (node (lf 122609976631447) (lf 1130524462816133142) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775325369) (lf 7010501419716539875348) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1204363) (lf 3326229) (lf 8191345251910836518950) (lf 1204363)) (node (lf 30239724199971) (lf 1144019867529101376) (lf 30239724199971) (lf 30239724199971)) (node (lf 13356277955) (lf 138552156323916) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915261587614) (lf 1022438072832983078) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 1207006482650996740) (lf 3195205) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 11215908654132681310224) (lf 1144052852877934716) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 13893214411) (lf 138001326563388) (lf 13893214411) (lf 13893214411)) (node (lf 909387) (lf 1022431477373730878) (lf 909387) (lf 909387))) (node (node (lf 30238650343447) (lf 3260777) (lf 30238650343447) (lf 30238650343447)) (node (lf 66524816023607) (lf 17046683694) (lf 66524816023607) (lf 66524816023607)) (node (lf 12396576851988690042896) (lf 1022399588717477908) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 7010438366023221690382) (lf 1728691) (lf 1728691))) (node (node (lf 18144022421519) (lf 138547525812270) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738356244527) (lf 1144039658134208566) (lf 35738356244527) (lf 35738356244527)) (node (lf 12691900403601361141784) (lf 138002668584986) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2072827) (lf 6493974572352735019030) (lf 2072827) (lf 2072827)))) (node (node (node (lf 122887) (lf 3244321) (lf 8191345264005464424508) (lf 122887)) (node (lf 3288670245) (lf 1106004) (lf 3288670245) (lf 3288670245)) (node (lf 918844288368394372) (lf 138552290541646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076771388835266596) (lf 1022431476434206768) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7600770206283894702214) (lf 3457359) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170915) (lf 9298023791147809767454) (lf 12148170915) (lf 12148170915)) (node (lf 100344827939109294114947084) (lf 1022421578413490188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501029) (lf 1130524465903140932) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797335) (lf 3539315) (lf 2214797335) (lf 2214797335)) (node (lf 1116994424494424216) (lf 9298023803242437673012) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14698602707) (lf 1130512368053829652) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 6789122473134578204686) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 1135006071204577332) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216672799) (lf 117660227125306) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608357357895706) (lf 1130506871300915232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457101795695841518534718) (lf 7674701301061115166742) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598041) (lf 3408175) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 1035947770123173978) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 1117018059967332436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 1022431476971077688) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715087) (lf 3490135) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 12080021550) (lf 101716973740197) (lf 101716973740197)) (node (lf 1695823) (lf 1022399588314824718) (lf 1695823) (lf 1695823)) (node (lf 16040927409) (lf 1130524466708447312) (lf 16040927409) (lf 16040927409))) (node (node (lf 12416458905) (lf 3383707) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276715) (lf 864793387331960886) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232775721031) (lf 1130500273559961622) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 7305766415188206534670) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625612834976808763408) (lf 139647037456438) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362592313) (lf 8043708263219759530048) (lf 4362592313) (lf 4362592313)) (node (lf 139103053766861) (lf 1130525562998865952) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227907) (lf 990895278289027098) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3326221) (lf 6936804525309719674918) (lf 548875)) (node (lf 55528894308389) (lf 105562176651328) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171377) (lf 113263388508236) (lf 106115557171377) (lf 106115557171377)) (node (lf 122610245099679) (lf 846767996055027750) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1006739467) (lf 3277113) (lf 1006739467) (lf 1006739467)) (node (lf 103365502861452) (lf 1035953267547095140) (lf 103365502861452) (lf 103365502861452)) (node (lf 14027399365) (lf 138553766936676) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 1130517868296405052) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 945853788350218387) (lf 3424613) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65425170178103) (lf 1144026463994478638) (lf 65425170178103) (lf 65425170178103)) (node (lf 122609439662223) (lf 1130512367651176462) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007267) (lf 5534689832924518449166) (lf 2007267) (lf 2007267))) (node (node (lf 14832607373) (lf 102263641554990) (lf 14832607373) (lf 14832607373)) (node (lf 12953559221) (lf 14362001462) (lf 12953559221) (lf 12953559221)) (node (lf 135804116066455) (lf 124805307432986) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 7010609506107596963860) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597587) (lf 3277079) (lf 7305766438277950718008) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 113258758045774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 9371981929517390020684) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 1044959919260631078) (lf 811075) (lf 811075))) (node (node (lf 1187981) (lf 3342661) (lf 1187981) (lf 1187981)) (node (lf 1450153) (lf 8412526032412612132894) (lf 1450153) (lf 1450153)) (node (lf 13893198019) (lf 1022399588180606988) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 1130522266477199422) (lf 614443) (lf 614443))) (node (node (lf 84023517546404981246148614) (lf 3391851) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94300641436780481776779288) (lf 918833285130797108) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 14027448525) (lf 1022408384810631188) (lf 14027448525) (lf 14027448525)) (node (lf 8121131109) (lf 720654007852548110) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165839) (lf 837768495797583924) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738356211743) (lf 7600923351756606799930) (lf 35738356211743) (lf 35738356211743)) (node (lf 119311374549144) (lf 124809468690458) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072701) (lf 7231844335302459260950) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1171591) (lf 3178789) (lf 8191246185913173721150) (lf 1171591)) (node (lf 7046832169) (lf 138547525812308) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878649892996) (lf 981902372551442516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1099005867797004484) (lf 1130524464560963632) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1187857) (lf 3244369) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 8486430102297896402974) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510062301387) (lf 1130512367516958732) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 1022431477910601798) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410069) (lf 3424633) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399027) (lf 12080283700) (lf 34638710399027) (lf 34638710399027)) (node (lf 14698569875) (lf 1022438071625023508) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 7969714093854136991758) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 105562176487478) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117023) (lf 126456320278586) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610379350219) (lf 1130511269347491872) (lf 122610379350219) (lf 122610379350219)) (node (lf 1148555360443678910) (lf 8117540252421261557782) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1187975) (lf 3522863) (lf 1187975) (lf 1187975)) (node (lf 1400995) (lf 15301927012) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 125358687682646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 990893079735795768) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3277145) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 442414) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523106831) (lf 1022405085873045518) (lf 44535523106831) (lf 44535523106831)) (node (lf 15973810352) (lf 1022438076188426328) (lf 15973810352) (lf 15973810352))) (node (node (lf 50031738707987) (lf 3506559) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486450858) (lf 1144016568389681206) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 65427317907527) (lf 1130506870629826582) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781975) (lf 8117450176030667472910) (lf 16577781975) (lf 16577781975))) (node (node (lf 10625612834976808763408) (lf 963872583899070522) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738222010417) (lf 12885590080) (lf 35738222010417) (lf 35738222010417)) (node (lf 138553297944780) (lf 1130504672546062372) (lf 138553297944780) (lf 138553297944780)) (node (lf 3416479) (lf 990899676335603738) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 8560118003799113007142) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 12886007872) (lf 12148056227) (lf 12148056227)) (node (lf 869299194305118384) (lf 1144026463994544204) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140202699579599) (lf 1130507971215212582) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 5033385995) (lf 3440955) (lf 5033385995) (lf 5033385995)) (node (lf 34637904994319) (lf 1144039658604183652) (lf 34637904994319) (lf 34637904994319)) (node (lf 15638077641) (lf 139653412798566) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 990895278759051324) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10182981044251920580612) (lf 3408231) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 688174) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781587041621250719886) (lf 1022435872199081998) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023651) (lf 7231790287708884205582) (lf 2023651) (lf 2023651))) (node (node (lf 120958896832652) (lf 9060384814) (lf 120958896832652) (lf 120958896832652)) (node (lf 16980123837) (lf 1144034160575987766) (lf 16980123837) (lf 16980123837)) (node (lf 9076770979996205891734) (lf 124806381305882) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9187586568371679461560) (lf 792716001010728982) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 106501) (lf 3195163) (lf 7231979464182001549372) (lf 106501)) (node (lf 1035920284480454790) (lf 1026933973798649934) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 46734412161093) (lf 1135020364117213262) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 1022420481317765168) (lf 1859779) (lf 1859779))) (node (node (lf 25840603766799) (lf 3260743) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953460881) (lf 1144001175226859550) (lf 12953460881) (lf 12953460881)) (node (lf 14698504331) (lf 1022407284762116108) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 1044959920871243838) (lf 1958091) (lf 1958091))) (node (node (lf 118208171532435) (lf 3539307) (lf 118208171532435) (lf 118208171532435)) (node (lf 136902151184565) (lf 1135006070465806388) (lf 136902151184565) (lf 136902151184565)) (node (lf 14027432081) (lf 1130504671472320532) (lf 14027432081) (lf 14027432081)) (node (lf 8389566549) (lf 846754799297970190) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870927) (lf 98965106884660) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576148527) (lf 9298023806540972556346) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354006106264) (lf 1022408385615937568) (lf 136354006106264) (lf 136354006106264)) (node (lf 8389369917) (lf 8191075027137100775446) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 139271) (lf 3309861) (lf 8117540274411494113342) (lf 139271)) (node (lf 12416524455) (lf 1035945571099918422) (lf 12416524455) (lf 12416524455)) (node (lf 56630687948871) (lf 1135024762163740756) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427989127239) (lf 846777891659677752) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5435957263) (lf 3391829) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 117658348077086) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724033677) (lf 1130522263121756172) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 1022438074980466758) (lf 7449731119) (lf 7449731119))) (node (node (lf 5973155865) (lf 3375485) (lf 5973155865) (lf 5973155865)) (node (lf 32439015923739) (lf 125356405981236) (lf 32439015923739) (lf 32439015923739)) (node (lf 48933972254741) (lf 124804636295190) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 6936723447322287325198) (lf 8121147447) (lf 8121147447))) (node (node (lf 855771900802154638) (lf 1105974) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1144019871287689374) (lf 8486529196882861523002) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1126021967399051466) (lf 1130517866417356832) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 8523849849) (lf 855771894291628058) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1187973) (lf 3375413) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 16643981317) (lf 12550758539) (lf 12550758539)) (node (lf 5973286983) (lf 139652339056726) (lf 5973286983) (lf 5973286983)) (node (lf 108807751456828358694338600) (lf 1130525564609478712) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14027202705) (lf 3391835) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 12482723886) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232104501263) (lf 1130494775464869902) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 1044959922616074328) (lf 958563) (lf 958563))) (node (node (lf 10404369013426501148690) (lf 126452897726469) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311931) (lf 1135012667535654966) (lf 68723839311931) (lf 68723839311931)) (node (lf 103367511432038389123694614) (lf 1022425977131155478) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440295513) (lf 675621309711040532) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 106113677910169) (lf 1026922978548154426) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362575921) (lf 117660629778496) (lf 4362575921) (lf 4362575921)) (node (lf 52232909938719) (lf 1130507971080994852) (lf 52232909938719) (lf 52232909938719)) (node (lf 3547567) (lf 6789194540624220913696) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 7674701309857208188966) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1035933476472012864) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869298094524989600) (lf 9371927886321861476428) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1144036915530088654) (lf 1022431475763118118) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 909820592747806859) (lf 3350935) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 91277957943850287122169870) (lf 1144040758115811430) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107537483) (lf 9150621013826612281444) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 1130531062436134972) (lf 893003) (lf 893003))) (node (node (lf 12147925139) (lf 3539303) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 15301640238) (lf 1515577) (lf 1515577)) (node (lf 1712209) (lf 1130524462279262222) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 5903633721598635327502) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454295) (lf 125353251864622) (lf 18144022454295) (lf 18144022454295)) (node (lf 16980091061) (lf 16912449590) (lf 16980091061) (lf 16980091061)) (node (lf 66526426882133) (lf 138001460477978) (lf 66526426882133) (lf 66526426882133)) (node (lf 1024123) (lf 882787994900316182) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1155205) (lf 3490079) (lf 8560145037491505184828) (lf 1155205)) (node (lf 2751782949) (lf 117656804573268) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115941660810297348) (lf 9298140911126400680014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430971941) (lf 1022424879364341808) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 81605370723237347941498886) (lf 3457357) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959873587) (lf 7527136360068471586846) (lf 3959873587) (lf 3959873587)) (node (lf 51132727140365) (lf 1022418279878557708) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056395) (lf 1130517868833275972) (lf 2056395) (lf 2056395))) (node (node (lf 963857191877664902) (lf 3391859) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 136902151184537) (lf 7527136372163099492404) (lf 136902151184537) (lf 136902151184537)) (node (lf 6107603027) (lf 1022421578950361108) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 990869989521309710) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664369572614550798350) (lf 1026919680013271092) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 69823216705583) (lf 9371864826031473524794) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909905947) (lf 1022418281220735008) (lf 52232909905947) (lf 52232909905947)) (node (lf 139104999932092) (lf 8191102048734865047574) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 204817) (lf 3260711) (lf 8191291225207982391364) (lf 204817)) (node (lf 15637749925) (lf 14630469637) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821735768226848774) (lf 15435874388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 1130507972423172152) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288604689) (lf 3359063) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 136350046027806) (lf 33538661720085) (lf 33538661720085)) (node (lf 936861435992506508) (lf 1130525561656688652) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 1044959921408114758) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563877015) (lf 3473789) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 139650057355316) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 102762974726246480931749908) (lf 1022407285433204758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 7969822180245194080270) (lf 7986798679) (lf 7986798679))) (node (node (lf 8191210140627843072142) (lf 126452897726518) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 51133398294605) (lf 990879885596262432) (lf 51133398294605) (lf 51133398294605)) (node (lf 211114689232960) (lf 990879885126008858) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 1253521) (lf 3359031) (lf 1253521) (lf 1253521)) (node (lf 11476967565) (lf 16912449541) (lf 11476967565) (lf 11476967565)) (node (lf 7047028805) (lf 126458467762266) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 882808887701962812) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812111379) (lf 3539291) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 963875879145439278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912858300615) (lf 1130504671069667342) (lf 114912858300615) (lf 114912858300615)) (node (lf 974899) (lf 1044959923018727518) (lf 974899) (lf 974899))) (node (node (lf 12684894357) (lf 981871589245796382) (lf 12684894357) (lf 12684894357)) (node (lf 12953559227) (lf 1117004865827602486) (lf 12953559227) (lf 12953559227)) (node (lf 135804653084887) (lf 972859989528608790) (lf 135804653084887) (lf 135804653084887)) (node (lf 66527500640313) (lf 720657306387431444) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2617548835) (lf 1135009369739460666) (lf 2617548835) (lf 2617548835)) (node (lf 4362543137) (lf 136352327729216) (lf 4362543137) (lf 4362543137)) (node (lf 69825364418639) (lf 1022435873675477028) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 7674701306558673305632) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548871) (lf 3195149) (lf 7010510435711887654948) (lf 548871)) (node (lf 8338730055520019054755) (lf 927847085280706624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389105) (lf 9371972915721065496640) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913288357382309134366) (lf 1130500274633703462) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1646761) (lf 3522871) (lf 1646761) (lf 1646761)) (node (lf 103365905563812) (lf 17046741118) (lf 103365905563812) (lf 103365905563812)) (node (lf 14027399367) (lf 9372081016405773746266) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915945) (lf 1130512370738184252) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 1144019866924613678) (lf 31339772796951) (lf 31339772796951)) (node (lf 114912858267791) (lf 1022424877082640398) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 8191237151226128269324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684796045) (lf 1134993976576671774) (lf 12684796045) (lf 12684796045)) (node (lf 1548475) (lf 688182) (lf 1548475) (lf 1548475)) (node (lf 118211661586583) (lf 1022439171270885398) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 7010510426915794632724) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1335435) (lf 3162391) (lf 6936804530807277813808) (lf 1335435)) (node (lf 56628540203047) (lf 112159246417996) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 139651667968076) (lf 13624713411) (lf 13624713411)) (node (lf 9371950412022486253726) (lf 1130524463889874982) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1155211) (lf 3227973) (lf 1155211) (lf 1155211)) (node (lf 1369121227842846736) (lf 10603577374) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 13758980291) (lf 1022395190134030348) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 1130517868430622782) (lf 909355) (lf 909355))) (node (node (lf 47832447049751) (lf 3309929) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023605) (lf 1144039658134208558) (lf 66524816023605) (lf 66524816023605)) (node (lf 1513254010252525584) (lf 1022405086275698708) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 9224480056518695862450) (lf 7231799294908138962958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636831121431) (lf 139646903238702) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738356244511) (lf 1117019159478976566) (lf 35738356244511) (lf 35738356244511)) (node (lf 136903762043081) (lf 124809065988122) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089211) (lf 6789122477532624715798) (lf 2089211) (lf 2089211)))) (node (node (node (lf 188423) (lf 3277089) (lf 8117450202418946539582) (lf 188423)) (node (lf 3825541157) (lf 125353251864660) (lf 3825541157) (lf 3825541157)) (node (lf 8412634141899923931268) (lf 139651802185806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644005) (lf 1022435874480783408) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 927820697673220230) (lf 3490127) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170899) (lf 112160789856286) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939107644646129676) (lf 1130507969470382092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 1022439174357893188) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 3252619) (lf 3825410071) (lf 3825410071)) (node (lf 1116998273120665752) (lf 9371810779537410097204) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 14430134467) (lf 1022431474555158548) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 6936696425724523053070) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282383) (lf 102263507337270) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216607263) (lf 119859250413626) (lf 69823216607263) (lf 69823216607263)) (node (lf 104576584816600607743361050) (lf 1022421579755667488) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310257855) (lf 7969849206241004863510) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 598057) (lf 3440943) (lf 598057) (lf 598057)) (node (lf 3154468899) (lf 1144034161180262490) (lf 3154468899) (lf 3154468899)) (node (lf 8486430125394151096454) (lf 1135033558256894036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 1130517868027969592) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456911) (lf 3178841) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 1026919677798285358) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523139655) (lf 1130485979371716622) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040730801) (lf 1022439175163199568) (lf 16040730801) (lf 16040730801))) (node (node (lf 14563942553) (lf 3408255) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029098) (lf 963872580610506806) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 65427317923927) (lf 1130504671606538262) (lf 65427317923927) (lf 65427317923927)) (node (lf 16712130775) (lf 7674701296663068655630) (lf 16712130775) (lf 16712130775))) (node (node (lf 1297054836638023696) (lf 864793391962521658) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 35738356162593) (lf 113262583201856) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 1044959918857977888) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 936853181466918938) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 7010591501604692099110) (lf 286739)) (node (lf 10773132748219717271556) (lf 963875882433953856) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 106115557171361) (lf 9371873843126332932172) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202699612367) (lf 1022420480646676518) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1812045835) (lf 3309881) (lf 1812045835) (lf 1812045835)) (node (lf 103365905514636) (lf 1035953267681312868) (lf 103365905514636) (lf 103365905514636)) (node (lf 14564270277) (lf 139653278580836) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 972880880249536572) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 13825065006) (lf 31339772698647) (lf 31339772698647)) (node (lf 131406606491791) (lf 1022431474152505358) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007251) (lf 666610811921399822) (lf 2007251) (lf 2007251))) (node (node (lf 103364831641740) (lf 105562042269742) (lf 103364831641740) (lf 103364831641740)) (node (lf 12953559221) (lf 1135024762163740726) (lf 12953559221) (lf 12953559221)) (node (lf 9076798002144061571270) (lf 137999446966298) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521933528) (lf 7969885233938512265236) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597603) (lf 3293463) (lf 7674701319752812838968) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 963883579015348302) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8338874188302428700867) (lf 9372062994310682837068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 1022418282294476848) (lf 811043) (lf 811043))) (node (node (lf 13758505101) (lf 3162439) (lf 13758505101) (lf 13758505101)) (node (lf 1581233) (lf 837756396002263070) (lf 1581233) (lf 1581233)) (node (lf 14698537163) (lf 124803965206540) (lf 14698537163) (lf 14698537163)) (node (lf 109412288176133264657432618) (lf 999903577525436478) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84023517546408279848181766) (lf 3441003) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 94300641436780481642561560) (lf 98961684086836) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14027448521) (lf 1022413882368851988) (lf 14027448521) (lf 14027448521)) (node (lf 8121131093) (lf 747675606019424270) (lf 8121131093) (lf 8121131093))) (node (node (lf 17044242358287) (lf 864790093427638324) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823350956087) (lf 864793388674187322) (lf 69823350956087) (lf 69823350956087)) (node (lf 136354006220952) (lf 138003608223770) (lf 136354006220952) (lf 136354006220952)) (node (lf 8389566525) (lf 7674566193072293806102) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1237127) (lf 3195173) (lf 7969930293024530235454) (lf 1237127)) (node (lf 7046897705) (lf 139647037456468) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 14362001492) (lf 1630279) (lf 1630279)) (node (lf 1099005867797004452) (lf 1022439173015715888) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1140973581) (lf 3260753) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 9371873817837565493278) (lf 1482805) (lf 1482805)) (node (lf 114912724082829) (lf 1022431474018287628) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 1130517868967493702) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893717) (lf 3449251) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399003) (lf 1026919677798547508) (lf 34638710399003) (lf 34638710399003)) (node (lf 48933972369477) (lf 1022439171136667668) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 8117288046444081840142) (lf 8523817079) (lf 8523817079))) (node (node (lf 122606218043535) (lf 113258757996598) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200551866527) (lf 136351925076026) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245066955) (lf 1022425977802244128) (lf 122610245066955) (lf 122610245066955)) (node (lf 1148555360443547838) (lf 792721498568917018) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1253511) (lf 3211569) (lf 1253511) (lf 1253511)) (node (lf 1532075) (lf 15435874309) (lf 1532075) (lf 1532075)) (node (lf 1646665) (lf 126458199326806) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1022438074040942648) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3293529) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447573) (lf 126450682740782) (lf 103916265447573) (lf 103916265447573)) (node (lf 61029271347279) (lf 1130491476929937422) (lf 61029271347279) (lf 61029271347279)) (node (lf 130857454665904) (lf 1130524467245318232) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 50031738707979) (lf 3539327) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126004372998078634) (lf 963875879145439286) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232641372183) (lf 1022421579084578838) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144050661371723990) (lf 8117540248023215046670) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1297071879269580816) (lf 12482723845) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 35738222010401) (lf 1035933474257272896) (lf 35738222010401) (lf 35738222010401)) (node (lf 1826911) (lf 846766896543399972) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 990910671452045338) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 8560136018197622521894) (lf 1138821)) (node (lf 12148088997) (lf 1026926277083037760) (lf 12148088997) (lf 12148088997)) (node (lf 869299194305118368) (lf 117661435084876) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 122609976598687) (lf 1022424878693253158) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 9597722763) (lf 3473723) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 1144039658738401380) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638143177) (lf 138555109113976) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 1022438074309378108) (lf 909421) (lf 909421))) (node (node (lf 83418980840614172431630340) (lf 3424615) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 138546787287086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8781650092566125297806) (lf 1130522263255973902) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023635) (lf 7969660050658608447502) (lf 2023635) (lf 2023635))) (node (node (lf 120958896734348) (lf 117656804573230) (lf 120958896734348) (lf 120958896734348)) (node (lf 16980123837) (lf 15301640246) (lf 16980123837) (lf 16980123837)) (node (lf 9076798002144061472918) (lf 103360737280026) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531562716496056) (lf 828744798566563862) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 172037) (lf 3244315) (lf 7674701321951836094524) (lf 172037)) (node (lf 126455112851590) (lf 1035941173053407310) (lf 126455112851590) (lf 126455112851590)) (node (lf 55531042086981) (lf 117661569302606) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 1130506872374657072) (lf 1859747) (lf 1859747))) (node (node (lf 43433863667727) (lf 3293511) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 102265185058846) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 1022408384273760268) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 1022425980218163268) (lf 1958059) (lf 1958059))) (node (node (lf 711652314142883974) (lf 3285391) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136901614280873) (lf 7527109350565335220276) (lf 136901614280873) (lf 136901614280873)) (node (lf 941365585509941392) (lf 846758100450377748) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566517) (lf 855761998686928910) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 963869285364187188) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638576148511) (lf 9371810782835944980538) (lf 34638576148511) (lf 34638576148511)) (node (lf 1794139) (lf 1130494776672829472) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 6789149499130388987926) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 204807) (lf 3162407) (lf 8191327250706466537534) (lf 204807)) (node (lf 15637749927) (lf 1117010363385823237) (lf 15637749927) (lf 15637749927)) (node (lf 98530627489893313900199942) (lf 14630469716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 1022420481854636088) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 3424597) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 119857371365406) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510062301325) (lf 1022438071088152588) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958119) (lf 1130524466037358662) (lf 1958119) (lf 1958119))) (node (node (lf 10268893333) (lf 3391869) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 126455917625396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51132995510293) (lf 137998775828502) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800679) (lf 7010510423617259749390) (lf 8523800679) (lf 8523800679))) (node (node (lf 999887088878010510) (lf 125353251864630) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1144019871287689374) (lf 9371972912422530613306) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1126020867820241098) (lf 972865487086747680) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8523849793) (lf 882793492458504218) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1253509) (lf 3424565) (lf 1253509) (lf 1253509)) (node (lf 11879669925) (lf 16644087928) (lf 11879669925) (lf 11879669925)) (node (lf 7047028807) (lf 8486529212276024311894) (lf 7047028807) (lf 7047028807)) (node (lf 13282196222757367775272) (lf 1044959920468590648) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7674638256168252850316) (lf 3440987) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 6936804533563976614036) (lf 1135009369000722478) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364644900102929465358) (lf 1022413881966198798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958547) (lf 1022439175968505948) (lf 958547) (lf 958547))) (node (node (lf 10404369013426501148682) (lf 86870478667806) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 68723570860085) (lf 1144019866924613686) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610110882003) (lf 1130512368188047382) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121032793) (lf 5903633724897170210836) (lf 8121032793) (lf 8121032793))) (node (node (lf 12953329817) (lf 1026922978682372154) (lf 12953329817) (lf 12953329817)) (node (lf 4362575905) (lf 119859653066816) (lf 4362575905) (lf 4362575905)) (node (lf 69825364451407) (lf 1022424878559035428) (lf 69825364451407) (lf 69825364451407)) (node (lf 3383707) (lf 6936768493214165762080) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 7969849215037097885734) (lf 1204359)) (node (lf 1368103) (lf 1116998269764829248) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 125358016593996) (lf 4765294659) (lf 4765294659)) (node (lf 1004422578034032798) (lf 1130517866820010022) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 1144040758250029158) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107553867) (lf 9298194966416557129828) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 1022424880303865918) (lf 892971) (lf 892971))) (node (node (lf 12147957909) (lf 3178857) (lf 12147957909) (lf 12147957909)) (node (lf 35737953558581) (lf 15435874350) (lf 35737953558581) (lf 35737953558581)) (node (lf 44535523156041) (lf 1022439170734014478) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056371) (lf 6493929531958414721038) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 125353386082350) (lf 18144022454287) (lf 18144022454287)) (node (lf 2072765) (lf 17046683702) (lf 2072765) (lf 2072765)) (node (lf 12691760790363645214744) (lf 124807723647002) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 936831191234068502) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1220741) (lf 3522847) (lf 8117450201319434911804) (lf 1220741)) (node (lf 3288670247) (lf 688133) (lf 3288670247) (lf 3288670247)) (node (lf 112713432342723) (lf 125358150811726) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 1130511270421233712) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370723245044590043142) (lf 3490125) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3691405347) (lf 864777995511398430) (lf 3691405347) (lf 3691405347)) (node (lf 51132458639373) (lf 1130504670935449612) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056363) (lf 1022435875822960708) (lf 2056363) (lf 2056363))) (node (node (lf 963857191810515078) (lf 3424627) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864792845361676440) (lf 864790090139303988) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5704933443) (lf 1130507970007253012) (lf 5704933443) (lf 5704933443)) (node (lf 16980582645) (lf 999877188910268430) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572614550765582) (lf 1026919680147488820) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 69823216705567) (lf 113262180548666) (lf 69823216705567) (lf 69823216705567)) (node (lf 50033349713947) (lf 1130504672277626912) (lf 50033349713947) (lf 50033349713947)) (node (lf 1139548161054572732) (lf 7674674279463350894614) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 335889) (lf 3309863) (lf 8191345268403510935620) (lf 335889)) (node (lf 12416589993) (lf 14630821978) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768159698950) (lf 16643981396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 1022424879901212728) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436088337) (lf 3408215) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 138549069316126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990906280989769868) (lf 1044959917515800588) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040911055) (lf 1022435876628267088) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780629) (lf 3506557) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 8486529193584326639668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1761367) (lf 1022408384944848918) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 7010609502809062080526) (lf 7986798647) (lf 7986798647))) (node (node (lf 999903581552427150) (lf 136348502523958) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356260897) (lf 9150503900445091135552) (lf 35738356260897) (lf 35738356260897)) (node (lf 68725718605909) (lf 1022438072430329888) (lf 68725718605909) (lf 68725718605909)) (node (lf 211114555015232) (lf 999887084514967578) (lf 211114555015232) (lf 211114555015232)))) (node (node (node (lf 1384593) (lf 3408183) (lf 1384593) (lf 1384593)) (node (lf 12685025445) (lf 16912523388) (lf 12685025445) (lf 12685025445)) (node (lf 5973352521) (lf 136354072559706) (lf 5973352521) (lf 5973352521)) (node (lf 16712016103) (lf 1022424880169648188) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812127763) (lf 3162463) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 12885426222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609573945547) (lf 846754801915494414) (lf 122609573945547) (lf 122609573945547)) (node (lf 1007667) (lf 7969633027961332547596) (lf 1007667) (lf 1007667))) (node (node (lf 14832378005) (lf 10604290078) (lf 14832378005) (lf 14832378005)) (node (lf 12953559227) (lf 1144026463994478646) (lf 12953559227) (lf 12953559227)) (node (lf 122610110881943) (lf 1022435872735952918) (lf 122610110881943) (lf 122610110881943)) (node (lf 113643491687329514818043960) (lf 882786895388688404) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11208532131) (lf 1144016568860000314) (lf 11208532131) (lf 11208532131)) (node (lf 4362477601) (lf 138551351017536) (lf 4362477601) (lf 4362477601)) (node (lf 52232641437727) (lf 1022438072698765348) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260681) (lf 7969849211738563002400) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155659) (lf 3244301) (lf 7010591500505180471332) (lf 155659)) (node (lf 1351717) (lf 927847085414924352) (lf 1351717) (lf 1351717)) (node (lf 106115691389089) (lf 9298194946625347829824) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610245099727) (lf 1022418281623388198) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7379454317793767374980) (lf 3211577) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96768433094796) (lf 17046683655) (lf 96768433094796) (lf 96768433094796)) (node (lf 14564270279) (lf 126459138850916) (lf 14564270279) (lf 14564270279)) (node (lf 16712016101) (lf 936852083230507068) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013723795) (lf 3375461) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 13690830894) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609573945487) (lf 1130511268139532302) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023669) (lf 8191291194421656813580) (lf 2023669) (lf 2023669))) (node (node (lf 14832279693) (lf 1144001175697211422) (lf 14832279693) (lf 14832279693)) (node (lf 16980091067) (lf 126450682986550) (lf 16980091067) (lf 16980091067)) (node (lf 122609976533143) (lf 1130525562327777302) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641238713) (lf 7010591491709087449108) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597579) (lf 3211543) (lf 7010609525898806263864) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 13691314252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 9298185946023162839116) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1022439172344627238) (lf 827491) (lf 827491))) (node (node (lf 13758472331) (lf 3260741) (lf 13758472331) (lf 13758472331)) (node (lf 11215908654132681310224) (lf 1116979577059917854) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698520779) (lf 1130481581190922252) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 972881979761164350) (lf 811083) (lf 811083))) (node (node (lf 84022336846697872777953286) (lf 3342697) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94298575369917379513745432) (lf 1135033558256893998) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1513254010252492816) (lf 1130491477332590612) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007157) (lf 8117243010447808053262) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165847) (lf 139647037456430) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823350956091) (lf 1135033558256894006) (lf 69823350956091) (lf 69823350956091)) (node (lf 136903762043033) (lf 138003205521434) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056411) (lf 6936696430122569564182) (lf 2056411) (lf 2056411)))) (node (node (node (lf 319495) (lf 3293473) (lf 7674737351848366751806) (lf 319495)) (node (lf 7046766629) (lf 125353386082388) (lf 7046766629) (lf 7046766629)) (node (lf 1026930679425286276) (lf 8486529207877977800782) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 1130522265537675312) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 927828394321764486) (lf 3178833) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12550824099) (lf 9371864810638310735902) (lf 12550824099) (lf 12550824099)) (node (lf 100344827939109294114897932) (lf 1022424876948422668) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501005) (lf 1130525565414785092) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972893719) (lf 3375481) (lf 5972893719) (lf 5972893719)) (node (lf 9150449853405299277976) (lf 112162266251316) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14430134419) (lf 1130517865612050452) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 7010483402019495477262) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326799) (lf 102263641554998) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115691405471) (lf 9298140900131284402234) (lf 106115691405471) (lf 106115691405471)) (node (lf 104576584825607806998102042) (lf 1130507970812559392) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140203773386943) (lf 7969876227838769135638) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 79791760605869320014184452) (lf 3457327) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 15301640197) (lf 3959808043) (lf 3959808043)) (node (lf 8486466154191170060422) (lf 119861129461846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 972878681226281016) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940559) (lf 3211609) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995749) (lf 102258474139694) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232238784583) (lf 124804099424270) (lf 52232238784583) (lf 52232238784583)) (node (lf 15638077617) (lf 1130525566220091472) (lf 15638077617) (lf 15638077617))) (node (node (lf 14564139161) (lf 3441023) (lf 14564139161) (lf 14564139161)) (node (lf 1126004373065261234) (lf 12482723894) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232775720983) (lf 846759199962005526) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783975) (lf 8191210130727875624974) (lf 17114783975) (lf 17114783975))) (node (node (lf 1297071879269629976) (lf 864793392096739386) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362592305) (lf 8486430120989594075200) (lf 4362592305) (lf 4362592305)) (node (lf 16980353243) (lf 1022408385884373028) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 972881979022753818) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 7231952430489609371686) (lf 548883)) (node (lf 10773348921001831055364) (lf 981890280943468608) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115557105825) (lf 963882476215369804) (lf 106115557105825) (lf 106115557105825)) (node (lf 122610245034143) (lf 1130506871703568422) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 2885787659) (lf 3359035) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994343) (lf 1135032459349426276) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638012101) (lf 136354877866086) (lf 15638012101) (lf 15638012101)) (node (lf 16712016073) (lf 1022435875286089788) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801122323) (lf 3506533) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307680295) (lf 1135020364117164078) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781650092566125297862) (lf 1130517865209397262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 5903624714399380570126) (lf 2007219) (lf 2007219))) (node (node (lf 120957017686156) (lf 105562176487470) (lf 120957017686156) (lf 120957017686156)) (node (lf 139101174472885) (lf 14630469686) (lf 139101174472885) (lf 139101174472885)) (node (lf 8191327264458147414166) (lf 124805575901210) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521933496) (lf 7969930269934786052116) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 7969849224932702535736) (lf 7158066364012550996100)) (node (lf 92370185240710) (lf 981897977524863054) (lf 92370185240710) (lf 92370185240710)) (node (lf 1613893) (lf 9372081008709192351820) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1130504673351368752) (lf 1876195) (lf 1876195))) (node (node (lf 1679501) (lf 3211591) (lf 1679501) (lf 1679501)) (node (lf 1450129) (lf 10603642910) (lf 1450129) (lf 1450129)) (node (lf 13893197963) (lf 1022405085738827788) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 1022439173955239998) (lf 1958115) (lf 1958115))) (node (node (lf 118207768879251) (lf 3457387) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703145) (lf 12080037940) (lf 106115288703145) (lf 106115288703145)) (node (lf 14027448465) (lf 1130500273425743892) (lf 14027448465) (lf 14027448465)) (node (lf 8121131061) (lf 792711602964217870) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636696870935) (lf 864790093561856052) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823350956079) (lf 105565599039546) (lf 69823350956079) (lf 69823350956079)) (node (lf 1117012018962432152) (lf 1022407286104293408) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389501021) (lf 7969714098252183502870) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1368199) (lf 3227941) (lf 8117504245614475083838) (lf 1368199)) (node (lf 11342766245) (lf 981902375571374166) (lf 11342766245) (lf 11342766245)) (node (lf 47834058006599) (lf 1026938369496236116) (lf 47834058006599) (lf 47834058006599)) (node (lf 1044961022799544484) (lf 1130525564072607792) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 2214731791) (lf 3342673) (lf 2214731791) (lf 2214731791)) (node (lf 33538661834789) (lf 981871586225848350) (lf 33538661834789) (lf 33538661834789)) (node (lf 112713566560397) (lf 1130517865075179532) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 1022435875957178438) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825475609) (lf 3187075) (lf 3825475609) (lf 3825475609)) (node (lf 33539064487963) (lf 117659824472116) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133264076869) (lf 1130525562193559572) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 8191075022739054264334) (lf 8121147495) (lf 8121147495))) (node (node (lf 122608365592727) (lf 117656804573238) (lf 122608365592727) (lf 122608365592727)) (node (lf 105565935583390) (lf 138550948364346) (lf 105565935583390) (lf 105565935583390)) (node (lf 9224371956933029675210) (lf 1130512368859136032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555359906676926) (lf 828750296124751898) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1384583) (lf 3260721) (lf 1384583) (lf 1384583)) (node (lf 1400971) (lf 15436128358) (lf 1400971) (lf 1400971)) (node (lf 4899528773) (lf 136353804124246) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 1130524465097834552) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 3342681) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 138546787041326) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232238784527) (lf 1022407284896333838) (lf 52232238784527) (lf 52232238784527)) (node (lf 15973613744) (lf 1022439175700070488) (lf 15973613744) (lf 15973613744))) (node (node (lf 10404224882845061103626) (lf 3277185) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1548349) (lf 12885426230) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151174) (lf 1130507970141470742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 8191327224318187470862) (lf 2039929) (lf 2039929))) (node (node (lf 10805829777) (lf 12482723847) (lf 10805829777) (lf 10805829777)) (node (lf 4362575929) (lf 1116998268757901376) (lf 4362575929) (lf 4362575929)) (node (lf 52232909938767) (lf 1022420480512458788) (lf 52232909938767) (lf 52232909938767)) (node (lf 3482023) (lf 999920069864292378) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 7231979452087373643814) (lf 1204357)) (node (lf 15369314469) (lf 1026926277217255488) (lf 15369314469) (lf 15369314469)) (node (lf 869299194305052832) (lf 9371909871923351961676) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 140202699579551) (lf 1022425978204897318) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 11476787339) (lf 3506491) (lf 11476787339) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 1117019160485757030) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 139654620758136) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 999902478013808700) (lf 893027) (lf 893027))) (node (node (lf 10182981059645083369476) (lf 3457383) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855638) (lf 14362001454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8781650092566125265038) (lf 990869989991612430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023603) (lf 8117234003248553295886) (lf 2023603) (lf 2023603))) (node (node (lf 990895282853150860) (lf 1089582) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1548469) (lf 15435874358) (lf 1548469) (lf 1548469)) (node (lf 9076798001593970114710) (lf 124807186710554) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121530463204868280) (lf 846759197344481302) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 303109) (lf 3277083) (lf 7969849227131725791292) (lf 303109)) (node (lf 126455045701766) (lf 1135020364855738446) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926090784102505085681668) (lf 9298122896727891165262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1022421580829409328) (lf 1876069) (lf 1876069))) (node (node (lf 81604190059559036492267526) (lf 3342663) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691421747) (lf 9150422816960100646942) (lf 3691421747) (lf 3691421747)) (node (lf 51132727140421) (lf 1022413881831981068) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 1130512371275055172) (lf 1859787) (lf 1859787))) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136901614280857) (lf 102266661453876) (lf 136901614280857) (lf 136901614280857)) (node (lf 1728595) (lf 1022420479438716948) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 882783596853805070) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696838159) (lf 12080685108) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705591) (lf 112162668904506) (lf 69823216705591) (lf 69823216705591)) (node (lf 52233044189267) (lf 1022413883174158368) (lf 52233044189267) (lf 52233044189267)) (node (lf 139105000128732) (lf 7010510428015306260502) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 204805) (lf 3211559) (lf 8117459212916736180292) (lf 204805)) (node (lf 11879653541) (lf 1135024762902249558) (lf 11879653541) (lf 11879653541)) (node (lf 98531217785703672605851654) (lf 1026940568519524436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 1130506872911527992) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 3473749) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 125354929586206) (lf 33538930286613) (lf 33538930286613)) (node (lf 121509793800333) (lf 1130524462145044492) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089199) (lf 1022439174492110918) (lf 2089199) (lf 2089199))) (node (node (lf 10805780631) (lf 3416479) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 136351522422836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 102762974726248130400632900) (lf 1022405086409916438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800663) (lf 6936804512115580141582) (lf 8523800663) (lf 8523800663))) (node (node (lf 999903581619609750) (lf 125353386082358) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139650863194270) (lf 9298194943326812946490) (lf 139650863194270) (lf 139650863194270)) (node (lf 1126021967331868874) (lf 1022435873407041568) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8523817025) (lf 936836688792256538) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1384581) (lf 3473717) (lf 1384581) (lf 1384581)) (node (lf 12685025451) (lf 16643981319) (lf 12685025451) (lf 12685025451)) (node (lf 5436416069) (lf 9372081014206750490710) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757233557544) (lf 855787289937690684) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1204243) (lf 3473755) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1144016568389681198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100949364644900102929432590) (lf 1130500273023090702) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 958515) (lf 1130525567025397852) (lf 958515) (lf 958515))) (node (node (lf 10404369013426299748362) (lf 927828393717252126) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 68723839311925) (lf 13690830902) (lf 68723839311925) (lf 68723839311925)) (node (lf 119311441748119) (lf 1022431474689376278) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121032761) (lf 7231799298206673846292) (lf 8121032761) (lf 8121032761))) (node (node (lf 12953329809) (lf 1035930177802911802) (lf 12953329809) (lf 12953329809)) (node (lf 35737953509409) (lf 125357211287616) (lf 35737953509409) (lf 35737953509409)) (node (lf 52232909873183) (lf 1022425978070679588) (lf 52232909873183) (lf 52232909873183)) (node (lf 3178761) (lf 6936804522011184791584) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 8117450189224807006246) (lf 1335431)) (node (lf 30239724216359) (lf 1135012668274344000) (lf 30239724216359) (lf 30239724216359)) (node (lf 5570650179) (lf 126457528238156) (lf 5570650179) (lf 5570650179)) (node (lf 1144036915530088606) (lf 1022435873809694758) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1206973497100812292) (lf 3359043) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943849737030778894) (lf 1135043454599921784) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107521091) (lf 9371981942711529554020) (lf 6107521091) (lf 6107521091)) (node (lf 909411) (lf 1130511271360757822) (lf 909411) (lf 909411))) (node (node (lf 810731505810817156) (lf 3211625) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813353) (lf 16643981358) (lf 31339772813353) (lf 31339772813353)) (node (lf 44535523155985) (lf 1130525561790906382) (lf 44535523155985) (lf 44535523155985)) (node (lf 1859795) (lf 6789077437138304417806) (lf 1859795) (lf 1859795))) (node (node (lf 34636831121435) (lf 126452897726510) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564735) (lf 1035953265466703926) (lf 1564735) (lf 1564735)) (node (lf 103972048106303450790821912) (lf 124807857881114) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007707) (lf 990874387567820822) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1351813) (lf 3178785) (lf 8117459208518689669180) (lf 1351813)) (node (lf 3825541159) (lf 1089620) (lf 3825541159) (lf 3825541159)) (node (lf 125907840311491) (lf 126457662455886) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 1022425978875985968) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 113810124972175) (lf 3359055) (lf 113810124972175) (lf 113810124972175)) (node (lf 3691405331) (lf 8043645194133278556190) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939109294114947140) (lf 846753702403866636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1663147) (lf 1130522266879852612) (lf 1663147) (lf 1663147))) (node (node (lf 1253401) (lf 3473779) (lf 1253401) (lf 1253401)) (node (lf 1116998273120764072) (lf 105565196386356) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 5704933395) (lf 1022424877485293588) (lf 5704933395) (lf 5704933395)) (node (lf 16712114405) (lf 6125039686479826386958) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357582479) (lf 1035926879268028468) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638307647519) (lf 9371873833230728282170) (lf 34638307647519) (lf 34638307647519)) (node (lf 104576584825608357357961290) (lf 846764697520144416) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089087) (lf 7010609507207108591638) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598033) (lf 3326247) (lf 8191345269503022563398) (lf 598033)) (node (lf 15637815465) (lf 14630469639) (lf 15637815465) (lf 15637815465)) (node (lf 127008023060679) (lf 16912449620) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777063) (lf 1022425979412856888) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436219409) (lf 3424599) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 139648580960286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990904631520952460) (lf 1022398488803180558) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718415) (lf 1130522267685158992) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416393365) (lf 3539325) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559987) (lf 9371972909123995729972) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232775721043) (lf 1130494776001740822) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986667575) (lf 7969840194643703595022) (lf 7986667575) (lf 7986667575))) (node (node (lf 1318945) (lf 138547525812278) (lf 1318945) (lf 1318945)) (node (lf 4362592317) (lf 9371864829330008408128) (lf 4362592317) (lf 4362592317)) (node (lf 68725718605901) (lf 1130524463487221792) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 999890383049900058) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646737) (lf 3424567) (lf 1646737) (lf 1646737)) (node (lf 11879620749) (lf 16912449543) (lf 11879620749) (lf 11879620749)) (node (lf 7047094345) (lf 138553095848026) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 1130511271226540092) (lf 15638257865) (lf 15638257865))) (node (node (lf 5570256915) (lf 3244383) (lf 5570256915) (lf 5570256915)) (node (lf 9002857885867424645268) (lf 1035933474257109038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912858300559) (lf 1022420479036063758) (lf 114912858300559) (lf 114912858300559)) (node (lf 811091) (lf 999876089398640652) (lf 811091) (lf 811091))) (node (node (lf 12684894349) (lf 10604306462) (lf 12684894349) (lf 12684894349)) (node (lf 139101174472891) (lf 13825065014) (lf 139101174472891) (lf 139101174472891)) (node (lf 119311441649815) (lf 1130522263792844822) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 990873288056193044) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013838499) (lf 1144016568994218042) (lf 12013838499) (lf 12013838499)) (node (lf 106115691421881) (lf 139650862661696) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364418591) (lf 1022439172210409508) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293449) (lf 8117450185926272122912) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p38231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x301460090bf0c521b243aa873505720b7432c915d10ed327e35e8d2f1c8e381417f82870316392c2a88c5897472dc41f383e91b712dc63d287a9176230141db8b7084431e948c183ff232e2a548c28c9f1746039c1108235164a33cc70282931c25465e3d291830f5242ec0358bc9190e2e541db8221231f08d470950bba17629a4043918f0096267471c8e130522340a8c1d1831919464e33e840b23254656840887ca32742dc3d287a907a2460c6028bd51746327c1d082211c2546468c280870faa285a8c7c7a5067646143d490ad13ea0eec4ce518d8b461ff603387fd11d5462e3fd8945119546261578086a30f460464587a50e221ac438486eb0dd21e34205825d01e612440b391832309213e4a2884ea30b2a4c54a8086a3071f545fb51818e321ac438486870dd609f4326517f8f4a1ea41ea517d81ce021a8bdc167010d23e63ab85f10a82170447c8905112e25ac1ac86a50f8530de2fa8c36a2f30acc1588086a2ef0d648b685c6a2eb150c2158462a2e7453c2ea86c10a961524137826b005d41f61c2907ca2e30b241639116a2df1e7c15d8169211617048b6c899113a23ea8b5c7a50ece1b6c3e5514d8ebe45328b4c0ef03f144e689c87ca91bf253446f5167920a23128b2c16704ba458e0798086a2c3227444c515f9102457649b8916a2031ab48808894a1ff1e841db90fea2b71e8415d83b506a945662308664a2af426c4a951558f420e8487f50b38f420e940b4915306ae1aac8595153874a41ba8a4c7a9229122fe4b188bea21318a4884515181ca030a8a7c6b70e3e17528a6c1250631452e2298656a2930d9438787b8a28f09741a351458a56144a87dc48f010d24ae479892b21f5450e3d4906706d641a416382c9223520c64a78830a283211489fc7fd00cd419e3d486bf04e209cc8334889928a2222446c901111944f62a08570a277198c34951398e2e0d92497c92f0d59446636b87c892ab1ea439182c7059244642eb47eb8fd6255289bc26d070a44d6057828891e3258c47851338da242aa898c7a904e60daa897c3890f5217a43dd512d8dae1f3a2d6c6d921a916a62d480830b5916563d491128b1f165438a858e895f1b6436044ab895e12ac017465b8c52196a895c7690f9144a612a824f0c99449e3188635046143ee2df86ff0d5924a626190fb11721bfc3fac7f512521ab2892c6ad053224ac4ab8862a2471ab44a98963125141d6317870f20ea430412a864ca24323e483590aa8fe31fc447c511f815e0a2a88ec95711e5446e2599119896200ba88bc4a9094a00ba84cd09911e5245648a8966a22b18cc31a802ea227150c30585d6917724dc45d51058a76176c2df486b8c5e43523f7c6290d5a24ac3f588631226259414f865b09e61f0a278c629112222543f587ef10c6244c497829f0cb613c435647f38fe621aa3f6c79d0f86259c3f6887f12ca1fac4488267057644141aa911187d60c52887c65910cb219448ac94d12294436133829886830d04356510b872642ba884c4530cb5441e48b893711c144163e190f50531440e35688f7220324dc49750ff85760d5287ec26705760d7287dc5bf098623c44b188b8a1f323c44b1895290cf24dc43350f78f3a099c1dd829f0f8643d6433893712d143ce06480c7004601ec09b50f18202047a877c04f045d0cae195806711161ff649a87fca1db108c232465f809e197c11842ff807e093c0fe821a85eb0bd438782fea1d7013c128822ea1d3052407d811103ce439e40d90e592a221020bac5430ba105ce0ba800702e5041606a81e2820704140818724a1c70b041b250e18e2e1c8c2c6457b8aea15ec39250df807a057c04350dd8cc6122486550db80a210a42518462a1b3013c1358230a1af094412782848a131424831846908ce140421184d8a0c7120c24284d88a13142483150d58f5209b436050d382ce125486850cb809e432a868c04f04a6021a867c4a70d8143364a8886ca19708cc0168466a19301442448086a18f18c43d287670e4943161a2833d0e820bf2861c17902fe0bf237ec7010dfa1bec35686591256255c489484d92a2213285cc04f2171430612790bca17f0cdc3438b40a17b013c0fe8232a177013c12990b98466006404350b7809e094411a48ad929e22b237bc79b216a170c1ab88f10dee1fd44a987b4a16b1e6c44788970fea1fc44a988f90b82170c37a869b0f6906ee1dc80b5037542ce38185c4a16309b41b550af8f461d0c3dc50ad86720cec04350ab8f3a1d641e187c2a153124c04350a78e661e743ab8539214b428c3da89530fea223c49c83550d521c12851c6970d3a1c141aa90a1927a2534449509f878e425a84ec07b0b5541e62a187a720f2175c2588464a137258c44750998fd62592832d0650bad425e3d4826d06f60da284ac2c105f9424e478853b086a1fd44688556a12318bc325508f86660be2846c48d0f19422e0b4835ca11307d410a8086a10f1e9c2a18607095a173a842c7a70a86181c25685d6a1072594840c957112141fe15c8354a0fb09b41b4507b901a253c4635079895a150c2eb50778d5a25941a0c95712550cfe1a08081067d41d61638232a0e71e7c29d85dd0b7d41c621184830e7e111a837c79f02d20d62836c96312c141ae3f8896aa0d31754391836aa0cf1754832c5490a9600ba831c42908d5) (ReplayFast.packedGroup 6 0x2dca5a1c3a7075a2da2534cdc71be634f473c83f505b62d0a175c7550d92164c175859090ef1d5436485150a260bae2f6844d0f86245432b41198d2219f438887090f22321c3d48119080a45e485b89fb1532268c4ef83bb10ed0466348867d0e221c243c88c870dce1ea471a90b71cfe04645eb8bb315ea2da41d78d2e823342dc73f808701ca03bc07580cb023229a46038b73077634ba08cc7a50f520f441668637074e2dc47558ea51b8e3314681804708fa0fd40a88033011639e417582ed1be634f411d80670ff22544402881b0142046474dc4b5086a112c74f4e7f8f4a1ea41e88a991346287c4ef83af10ed38d6373866d0c4e1e6438d87110d761ac43d482af010e4324026804b13f62a644d18a1f1386164c28986c90eaa0ebc13383710572295c51b83552296370e8ae88949a73210c0f24c878f4a2a8c64391790f4a1ea45ec8b2918120e8c6508aa31a5e2ea2643c7a5165232843d48bd9067642dc6048ba907a20e8c43b4a8f8f4a2a3c64c4c038eb615bc883865697ab2324592c95110092bbe73783fb1bbd2a3e3d38a8f18fd2a460728086951f26bc33e86910442189c4cd87990f522f3c64886c90eaa2a3c2d38c7118be17c42a08737055a2ff41d387c312ce253449e870505762e6a547ca81231129a68bc8b0294cf169c522d17907a127d60b289f381de021a4ebc3bb15dd26be4cd87110d621c2437586e90f1e29a412e80f3135e29f45408086935f1e944d782ad14221f5454249af81e61c24388878f04ba29a404389d7055a26ba4ebc7a5137b1f5454449af8d621c6438890d10cce097404389ab943623e63d28a230f52279c4c783bb07a2272c43bc2251c2508864cd87190e221ac43d48709044223e443b86870dd61ba4325878f0c9a09740798041010e43440288667055a275c4d589e7143626f41ba8219135d26ae35887190e22199c02887a50f5226ac4de87d5153926ae1bb8373043226aa4ebc6b10e321c4433380510f522a644fd8a1f137a0dc410c89c2937b3a6c70786551d0921de4cd86b114ce21dc12e899d8d221baa4cdc7110d621c2434786e9125712443c6487794ce23e41108a9112562a3c3d287a9133a2c9443b82b3133610148c283bb1cf12676157899c92572a4453388f904421af435887a90dde1bac33e878b191624ac4ce80ed051126764ce8a15142e021a4cec333133a42b44f98375137526764fa8375137924ae3d29183125642e47078a45151a275c112899c948b3a4485690df008234e473f8553148924ae3d2918301e224ac20b4bb181e2021a548cc8b07b62c92533c8f904421e9438887090f1e1a443478bb11cae299c1fc83fb1c6a321c6e14a6791f21c24388878f0d221a3c5338bd5151f2a3c548917918052f563d290bb2305299e11088f90e121c443c786910d1e1ac43778a67151e2a4460190bf010d2ec611088f90e121c443c786910d1e46045d88bd506ea322a8c0c7a507e60fd41f78e2f1b7a321e07791850faa2a3c548808697631ac43d48bb113ea27cc43b9181010d2f5638e86bd0e122f5464382f8a3031bbc85fc0f10835321e01e86bd190e285c0438ba3855e2e8a643c6bd055a106c0bc828897ab26f44dd8b41010e45e45d1c0ab051123e6534868711f129a638887090f1a059c3c748f984421ac447c86ef19161e94156918291f3322c3d28c8d0faa23e419d8bf691f31c44384878f0f221b9c0b2841b17ed08863d387a50e221c248c08c8b04421e4447c8a690b4e05945d18bd518f231ac62c85f10bba378c6ef861b0a5617aa5d1c7110e121e443c7867d0d1e1a443d286b10dde32343ea90bf17ed29a6384871104421e3c33e868f0d221e448c08c8b0f4a1ac453386ef14d246143ea90bf142a4642534c2b31649299e38487110f1e19f434786910f4a1b9c8c18db101e21064495c92b191925860228827025123e6110918119161e945d18c8d07b6077c38487110f1e19f434786910f220dbc35890bf0dde10641cf88f912570e7c3d387990f522f246438a6914d631e43648755010e14bc2998c3d183a17d424e86c70bbe1f0c4b289571256099c58d48f98b321e9c3cc87a90b4e2f246438a6718f231ac62c86c90eaa17c429c87330bba1f0c85288f912c20ae40b490e912c615664688558a17f0dbc3d387990f5242ec2d38bc9190e31e458d8c6b18b21d541dd8539172a1ccc2ee82bb214942ee1598db194d229ac043499b933a266c8bc487793ea27cc8bc4221a302322c3d2918704c21a3c33e822110ee460a697c22516e121de35883ff08161bbc5ea90bb0f5201ac07388771c72340c11a8b1b0522384a5eac7a519192e8e8c08c8b164b1e948c1487797920edc5ca42218442461c3c5867d04c2460464587a50f5201b409f816306762c945d1887717aa327e1e88dc697ab036c1fe82a910e207b4480884696e31e943d483d1231d2c963d287a90dce0a0413e83d1046a2c947558c9f1c252c963d287a916e21f545ea83a31649327e0238ea5198a37cc23e803301b207ec033820f180b21343fc48778f520cec0b191810f4a2e8c6024221a30e19f434782612302322c3d286b10f52464c377822102c60cec5d18877047a30161e88e3890ef0984347867d0442057c0b183370f160dbc64f824310ee0ff46d882ff1b6921de19d867d0cda0c6c3d287a91762)) (q (ReplayFast.packedGroup 6 0x1342b484531ac633946af8291132126563d387a50f321ea451d8a5913d6265452789b50bba14ec1dd82bb06ea4292714c7a70f4a1e6438d87110f5236e4026804f00a229c42c9899913a608947108d5f1c3238962b48a509b73021c85683371b721f7470287d50bba32026dcce051c4a2ffc5fc8baf17ea2cfc5b787550a7636e2712c7d507d20fd46408bd119262d6c5ce853b05721d748524e0598c2360e3ea8bea8a9b1c44384899b044226bc08c83050f221b9c398867d0c6e1e9c3d287990f521dbc06580f10a5e14cc22585eb19b63bb47618e4b1bbe0ff46c1854d086a307c5ed8c25176e1d541998b4716ee36e615c8375076e42926c1c1510f4e1e9466b8c551862318447485f5128a361c4218621033207aa68dc61b1a3534be40290cd0551346e65c8ed899af11e42d14aef964a1fe2547c84303d90c16373867d0d2218dc3d3876f0f160c1403580cb01da03c4073852f0a662a3c22585eb1a5e361c66d8aef1c9639bc68d8ddf19ae092402181ab0116389411a89d69a5f15f4697857919b63b52697ccdb00922bbc7618d831c9639bc01c846f028a092419582351a5d361e77b8cdb9a9e38ba547c0cb00d61e9c3d2861b08d232e466d8a8f1ce6393c76c8de31a3e022c12480491b72361c0d18e051c4b0a9c05b8871120220526dcc06b1b72381614882351c5136e612480cb00f601ac15388711202205405b819902750c163c586e70cfa1a4418249d79c96346c1488e24860b1cc436187a7060a14d42f586370896275c043815b1c0a36e4717c7a71c1331542f08c189c0b353c6dccec3046a34bc5bb84351709353e2ef85dd182134be7128d83061a39ba4ebc7a50d761ac43d4804b00a201b428c85ab133217b430a89d7151227c452189d312fe0eec13385dd0a7645ba4ebc7a714c10c163d387a50f321ea4295830514c226645448a71146227c44e983bb0da21d5424e8267044a1fba37bc0f902510c163d387a50ede021c09f85a702ca056c0b0861b08d232e47398e4f1bc6361c6a78ed90dee2a3c4eb841908360e7c18246f798f630e42298c66860b0dbc01a804501b6092465c87a50f321ea467b8305186230d461f8bbd0bba429c22882bb06550c1601a849d060a31345e18c6d0bba14ec3aa86f7214a066c15c90e8860b0114229844f1796316c19585dd060a429a67bcc4518e6114c6494cb98f4a32e4670cce1188a17bc6394ce18be217d461a4cb98f4e1e94643cc81174f30e42fd8c6694d31e9c3d28bff17ea17c45f949d78f4e39cc7278de31b0e353c76c824901b6011401a87dd1dee1344763846f06560c341848b708fbb2fd42ee8bea823326bc33e86910442266c35881190dde275c3ee8a6896d331fc61185db18bd29a65348b438f4a1ea41e84b0382b604d23eec3db0e221c243c88a810c6e2c843ee80e7010e04fc2d3816502c22c0c3d387a5193231fc2f88c7096071e9c581852b0a0e112c2f58d4f1d8e3bdc2aa8c5e9607039c3d387a5018a031c29a861b011202540cc84b51c9e378c6a78cdb01b600d457ac0a103c625be87288048fbb1c44384879114d21e943d38a81046a0f6c31b876f0fba2c0c5a18087019603b4078852f0a6625bc1488e2f1c9e188430d81cf0af2358c225830d15e925be02387a70f4a1dbc6768cfb1a3e329c0a7823f0c42186c01981cf0af233942258d0b061a25bc6834b43808e1e9c3d2876f027e169c0b2815b02c22d0c6768cfb19ee339468f8ce101b608fc186861b0a0200d45d38b8d1a1611441954b438f4e1e941488e2f1b72393c6b180cf0c361404186852b08962bd2581c7110e121e443d287a90bda2d0c581852f010e05940ad81d507b12d0e3d385a7010e03b4299844b0bd62da41488e4b1c7a2d0c65c4b69994e346c6838b43897a308a57ac0471c5e36e471e8e41047e053c01c896f88de0caa3eece091c0a33cc124876f01a21f744b7893510de0aa2534c7110e121e445348e3915ea10640b280f1010e012c0278d031c260a444d14af58e221c243c88a691cb638e41fc8bfc94d31e943d4839f190e29a4043816508322bd2534c39f01e210645a149d793ae29a25a1c7a50f522bd65a18c0917b20e845d449d78f4a1ea44eb8b6917b20f0457a4b69876e0ecc59449d78f4a1ea45b489d71751321e3d287a9154627ec1db89de94d326bc08c867d0d22088431b899b0d7a29a4199833b190e42b4868801f1532277c10d89a3050a08941ff8e12990f1ac437786bd01da039c144828707fe0bfc71c8e131a060a445904b3385720aec5994c7792ce31264a6887e94d326bc08c867d0d22266c5348c4918ed29a608c86b10dde03c403589af0cfa1a445344c778f4a021c8688e7f154531a639c893d929a24f43824c4980da058c5344c3b928a23a261bc83f180f253c4064bd783ca2ece4748b73928a210a547ca8f1bc52c0e3d387a51606321462485ef18ed2c0e5818c3718d12c0e2f885fb18752a3e1fe8e4e94d31e943d483d116e238e46e383fd160504664d7867d0d2208844cd87a50e221ea438486e7151e1e44643811900da04fc19b816302be0cec0ac8b4307a22dc47558ea51b8e35bc69e847d01ba03e4534827d1cf20fd4581cc07160608945b94a699a7a00d402386371be629a411d828100ce33143fc8951100a206c0518e9b02252d0e5a18bb3076e) (q (ReplayFast.packedGroup 6 0xbae0ac8086804f138c11089af02320c142a686b10dde19f431b899b0f4e1e9438886bb0e120acc8bc90ad0f22169c234861b197226ac77384eb1a3e03140138095088e136c2f58d868463138c3848711133626bc34886b1060a1bbc11081190a9a195c33e84e508ca009c1758dd3046245446d18d0f033a1892118c67d21da3aec38487110d22195c6e984690aba119401680270f4a1ea43b7819909d208c470e804714ce1e4476f815108f21684472894f104a2914098815f1af21bdc6a344e98332374c2ae876f1d4a0fa42748d0f019e168c76f85790afe076a2d1c15108f207ac5d985a085d7266c27189af0cfa088408c83050a9a139423280270d621bbc17584e981ca0312175c99b135e1a4408c83050d621bbc110854d09ca138c33e846908ca009c27485a30c4a266c1108627135e046418286b10dde1534272869109c619f42348465004e13a42d180dd0aba19b43d387a50f521dbc40285790b0e0bac3ea8a8717a2320438d8d7f1b4e050c0b581e511f204a238dc0dd08fa05444da42eb8f4a1e6438d87110f522ffc5fc8baf05d60eec57e48058e121c4434886570f4a1ea40ea81d902622912312c7a515821f5456f45a38b4613bc0d08ce88b47168c68f8ce90b0e066c67245a3834606746aa85871b5913a627187090e22195c2d184e903324544312465793ea24443c846259bc636346768587035a35622d1c71b0e221c242f684ef0c4a1e442c8891102b2168a312c9f50b4e168e5488cec89d31c4438484e90f2227d42bc8de289d315743b7878b122237646f1847d0b0e356402281470b4223944a78825025203f46c644e589c608844d78119060a153435886ef0d8619f4348862713361e9c3d287110e121dbc32b804909ca1e4448884e90b4611c427584e7100a37646768de301ca189404390df0332073409f8d271ab203e42b485a1025227ce47288e9929e2092402c7110e121e442d184e709d6138c39887a70f4a2014072861b1a3d201638887090f221e9c3d287990f5236e22d1c9110092138c3d387a50f521dbc76f8dd308e605442d1808721be05646a38d790ad21684472894f104a1bdc0cc81a5034e18941e98eb08b47054423984e30c6e1e9c3d280cb01d603946678d0f0066022c2798ee70c4a06640f28841108625444a2880511d202842d184b5086a112c75d44e9933626bc34886b1060a1bbc11081190a9a1c4438486270d86195c272879112221c6c3b7855d0b26056404380cb01d603942748edf1ba611cc0a885a111d2251442189e7860a266c4d786910d621bbc11081190a9a24446e981ed03ca0fa40cc917f1d4913a631b847109d634546768ca702a216844748945119614a425a84b90896341a272c67d0d221e9c3d287990f521e2c4fa89f30b4e021c06580eb01ca279c50684eb09d213942738ced07f62ebc7028afd17ea41cc1339102941b138c3d387a51ba6333c68783fb029e00cc04584f30fba3b9c77186210bd6066425a8af493e7138c3d28cf70faa2fcc2298bf88caf08844d78119060a153435886ef0cfa1a44336862713361e9c3d289f30f1627d47308dcf07f62fe45ff8bf51c0a1b2c3aa85f5093a41cc32b89ffa2ba23da4f9c3051d9a08844d781190a9a1ac437786910c6e266c38d87110e121dbc3c88ed108fa24446e780dd02a227cc2ae85930b4205644748087128a03ac4658ccb0a5212e425a844b1d6d27ce27189aa936b2f5c2d049ab8f4e1e9468d491182c627ca2a6c6b10dde1cc4361867d0cda189c3d287990e361c4435d804d00960144289854d06de26ac3c5840b0b2627fc4da86cb141a114c7668ed10eb6452c4888963120e254c31f87b5085e176425b854f09b2289249dc95712761c12506ca590faa28324ffc7a5149228e24d5c6bb00961ac40288513009e01343d289d3135635946bc8ce51aea357c18384eb1ade27fc51c4a498faa281a4d5c6bb00961ac402885130f4a1ea44d58a3913d20edc524830d13fe396a524c7a51472013c70989ff8faa100450349ab9356013c02589e7061a38742758cf293cf39942758cfa935701440278e61061a38622a6c6bb00961ac40288513009e013433e854d13563a2c72b8d011c1e3a146b5830d13af13ac4e649ab855a013c4d587a50f52279a2a6c67d0f4a1ea43c582ad0a9a275c4f3c9ff0faa279a4ebc04f13570dcc4d5454d8e36013402887110b261aec02586b10a263a2c7488d011d0a35ac275856914590c161108119135e266c2a683049327079447ccb7310510c163888709060a1e4437387310cfa1a4431b87a7149223e419d90ad21a2012c0108447132614ac4cc85eb19b6275a47cc7a5149e013c4da89bd11f1293e38887090f2218dc04390df02c605646938dd9149e111c22584d11bbe15442118d591bb21c6c38885931b9e15a46264a4f9a4e37646e585530f4a3812524c7110e120c143c887310cfa1a447144a3b81b607b24fcc03913d7154c66b81131383239c40dc951103526d654e87d51435264e3d387a50e361c443d48333067642b486490d1009a00742c9811f132627e454e8a631492294c4ed899f13820aec1d985dd132b0dd485349938e36013438885930f4a264c52c89cf0eaa26524c9c04b1326391c68a8e211da20a4422989909327012c4da8e411a163adc6a18e190aa60a444c949b58096) (ReplayFast.packedGroup 6 0x1b343ae8225202e40141b982670c7a45546e186588fb700f401f89b70e821f6a1f1ca7d13560f8a38ec7bf00ea0b3403b833d00d20064117803d007e0f443ea898d13ca272450c83bb044a40347c282d920090f8e0348077003208bc4f38041023201d403980270e3a0f8c3b089b487c701d41668077067a01a400c822f13c228844d28a9315360ea415b831d0c4e1b343ae822507c60c5433688850cb2227448d471d80d201dc00c822f13ce01d4166833d14fa010408c80270b4613c44f083d11442269454d83a9101913c63cd8761223215341cf83cf0c321c7450a898d13ca272450c8a050d860dd41338a250d9a1d7411284f08e3b265c1bb807500ee1cd43cd8073007a00ec03c871d121a21fa38ec9530e3a258c4ec89f7111e099c8aa487f8f361ed43618db08e3b25644a9894d12c621fc4478a25138a1d74112871c944b099c83f4a0d9f4a3d0c0d68fce93cf19f43b183d4936b44642a681c903f109de13b86c0935f266c10e82a1053126ae3ea8a10933719f44b8c6d50dd524362ec818e91f323e481d48c3926e230a47cc63d2065218601e803b031920963d0826707660d523ccc2ad0f312036112831d201920168af871c8b4700ec01f85a28fb70b041c082fc8f330e44146471d856e0c7418a471b8d6a1bba388c86711291c2685087048d7b1b343ae8225221e0a7235dc96310c11ac611d8e2a8c4b2bbc03345a384da0e14145454d8dae1f2a1f1c03f0082400c809863d201d0f5636a8666860b185c88c41198c5e1cfc343864a804f009c53e8119004e1f543d28a848233009c01d803f135e1af408c86e7050d088649b890c8233009c35886ef055a2842013c6b1060a1bbc15683050e121c444cd89af0d221ac437782210232153432b85a31ba6009c398863707aa06641f186250f2246242d381610e3a1c2435d82f904fa0bea35dc7a70f4a1e643d48bf317fe2fd45d78e0515fa2cfc3ab85410bba0eec1ba82b92149189633e86910f4a1ea43c58625010e05646ac83d11b8e1e943d490b71b6a0c4c5ba8ae907762d8a1f1c1990e121c4434886571ba619f43d287d50d760f8c6de878b0c4a021c0ac8d59216e36d41898b9c8d771c2438886910cae1e943d48c9e8c4b032c07580e5135632c467688c70116010c4a7880d01710f562d180270e121c444cd89af0d221ac418286ef044204642a686570f4a1ea431287d50d760f546e346bb8e121c4434886571ba619f43d287a907c636f43c58dd908fa1aec67680d30a4e231c4a7880d17a2010c1d283a301791aee3d387a50f52039404381591ab242dc6da83131b1a2acc5c9816916d51896384871113361ac437786570f4a45fc6e38bff0f522ebc1de8ac08b47009c11089af02320c142a686b10dde1cc434886271336168c3ed862507f6201435d81990f4e1e9438d80e5010e169c534861f1dcd1c6e687819d1b451aee1fd8ac1029e0fec34887a50d7620945ff46bb8cfa19b43d287990d761ac43d48d0f019e07ac41f894f101a010c38d80bc904b1ea407280870b4e29a45d78ee703a22bf41dd8ea4900b266c1108627135e046439883050d621bbc2a680270b461f6c312814f07f6166433e86910cda1e9c3d286bb01ba201407280870b4e29a45f98be517fe2fd45fc85410d92300c22684710a1e149c30f88cd033224d442281ea900b266c1108627135e046439883050d621bbc2a680270b461f6c31283fb0cfa19b43d287990d7620123edc5a3004e1c24388899b135e1a4435883050dde088408c854d0cfa18dc3d287a90f2223e43ed80cb01d6039441289ab118e23344a78935101a21144b88cd31a2a010c04580b9033206a41ea8eaa92e305440f648258d620c14377899b044218dc4d786910cfa04642a680270b461c4438487910fb6039407580cb0f4a1ea476f8ccf1a1e0544021808b13ce20fc4a7880d017206640d483d51d491f6e0438159027e437c47c876f136a3b7c6a38d7901f228340678d0f16863a940d281e7008a1ea441f8847129e240441289710252049c3ed85670ad20edc7738ecd0a162eaa506c1591af2011409f8b431d4a06940f5883f129e209409481270aba15a41898ecd219638724dac087027e03744d588cd126a21140f649ab8a4e149423e847108ee12d47688ebf0846111247cc3f507d21e943d488f901ca021c86f813f07a22dc47558e791d4a34f4023847d04fa037401a85271be6232c11d87fb928a1fec03348f98f4a1ea447c8087027e05641e88eab1a063a946b7847d01a6068c29388cf03ca226c42448f98f4a1ea403d89b511f2291475248f9935623e40ce8d9a936b01ec3d287a9148a340a4d5c0eb0196010c47c8eab198a11f4045852720f602e247cc07b0f4a1ea452248778a4e462c03346258cfa1a4433687a50f521e2c73280dd0c4a021c07580e5197a33ec021808b10ee0fa472d83d5033202e4406894f107e231c0f280630a4d21de3d287990d761ac4402c7a915fa1c6e5f28bff17f22ebc1dd88768c4b1e9c3d287990d761ac43d485a702c238143128afd17ca2ffc5348bf9175e0eec7398e5b10ee074430f46259a661e9c3d287990e3a1ea438487d507ea0fa46398c9317a2320472b85410eb6177413e90a505f637ac1698b5a8b470c1435884e9855a1bba272c067180a0832118c90b129a2562013c0270461)))) (q (q (ReplayFast.packedGroup 6 0x1140934115806a045205bc043016d02ee02180ba8173010c05c40bd808602f2114c047045108ae023822a844f011c113422d808e08b208bc035022d044e01a811288af012422b44598092116222ac04908a91176024845c88b7012422d46598c521962469c95711a524264ab8908913f258c44f442192c6108246dc96311b521ee4b1887a8fcb24d43f248a7926a229a42dc93510b5214649a8850901324d44044905926a248a437c93510dd204e49a8812919b24d446648b3926a22ca3f1c9450fc522c64a28920914b25144524859928a2162414c945105120764a2881c913b25144584885913a221243cc89d10f120f644e883c91c7241447148d9920a236245ec905117920ee482883a924f24dc497490b929a252a43ac94d10e923564a688d492072534485489b9136240a455c89b1155249644d892691df226c47748cf9136233a45bc89b116d2406480892490e32404438485d92022172429c90110a51f864a887e091472544451483392a220ca3efc94f0fbd23f64a788fc90ab253c42a470592861c12498c9410e0924b649f8704913f24e438246ad92661ab2400c9310d591ffe49686ac8843227c21040679002019a3fcc7ff00cd1fde3fc80668fd31fdc03340138fd2004a3f2c7e500251f9e3f380128fc71f8c00947e18fc2004a5b9c4350d8a1cdc262809d0516081c3214899913222744b687c291e717e41de816906ae1c0c3ce83590d561bec35287c312ca255c47985c686ab1e841aa435d8f420d721abc7a106ad0d6e3d0835a8f6b1e6c3da47c38f3a1f0a2e1c79f0b85171e3cf85c68b7f1e7c2df45c18f3e17022e2c79f0b89190631386408c87189c3214a0180a2280227dc05109f527de02589f69607013458140318f4a00c22a6c7a50a990f5631883d4922f14ac48b40278f46009a5b8c05122e92d0e3d4907c964f1e948964af58f4a4462577c7a52255197e128865e95d3093c8774ab38c5e44a254ec03d21e12a6e02890ec95271e9c88941758f4e05d2548c7a921c529be12a90dc8467013c1194237809e08da233c05108cd11ae028846a88cb0144232446380a2118a234c05108d11f363d287cc8f971e943e547cf8f4a1f3a3e4c7a50f911f463d287d0846b013c11a45d38f4e174a2e8c7a70ba10db63d4836c8baf1e9c2eb45cf8f4e173a2eac7a70ba9081631a8204885b18cc21640c580960312064c04b019119ae318866a826f013409b4139809a04e209ec04d027904ee026813a818f012c06340c180960302061c04b0185047e01e811e826b013409a464d8c5e1932334c6310cd1199e31886668ccb18c4332421b807e086a222c0410889110e02084428893010422444478082111a225c04108950d963d4836486cf1ea41b343698f520da21b5c7a906d5193e317864e8ca318bc32847bd8f461ef23ddc7a30f751ee63d187b88f6f1e8c3db4a05809628124f5c79b13d527163cd89c4921b00fc4864a698f4e453a533c04f224d29660209070949f05a485a906e8fbf1f7c00940998182025c04c86c08857119c319842b0e492926392810b1431291635c827304e21c94510c5450a8e00ba50cc6b9143127e60a689f894331adc04d9114941328247fb83f91fe928261fd83fd204923163ce86cf09ea1f0c83588c4940b039c27f89f689f713ec500c42908c927f638587130f1927de04c80c293d71e7c3d08bc693cf1cfc317864d0f1e09644c649e58da2180405a90ab21ea0a7a4f0c73f0d0e1e324e4cc7f0bf22b724e2c79f0f3a32124dbc7650db218c433e9158936b1b343aa87c2935b0abc40649ab988617ec638464b8e7e423432549a58da21b245934797988617d463f47958f2a1c1c3cb499782b605643c8498d8f1a1e3c0b3833c922f1b642518514921b01bc00f821a91233d9c82884eb2095223e7a48fab035a3f5243fcfdb1f6206b47a648618db214ac377480d8db214bc37747db8db21a3c29686e88f3318a4366875d0f31168e33686ea8033168c00c4799844a196238ec2ad0519168e01d803f0f3113c638685770f210b8639886c30c4e1e6c483887312a6190c17085550f6908be31889e680d315fc2d540318ec2153200cca7d0f36010408c803d007e009c00c870b0c621c842d184f1006228544c689e514321f6c4d686c30e620bf417d89c906de0c6c1d982bb044a1d743da831518922562018c7130c6200c42a687d5101900c603b871300ea01cc03c83d1079e44640e481cf1b6201a403b91270c6200f4018803f008208bc4cb89d1044a29ba278c5a300321c4c3188a7d0082046401388610e3a203488c854d09e207241e748618e6a1c4c3cd8a15131a279436183750fb61ed44a98963111e28941cf83bb0a9a28823edc6b7007601042ec84df1402178450443e3893a41ca117c76f1a5638546f38db31aba364431e814307f603f44f58e2b1c0e1e2c70f401994fa010408c803d00d2006401f8077004e0f8c3ed87bf10c21f5450a898d13ca26b431386d104ce0eec11789c907a2279c3ac82bb1432089480b90050c7a1964489891712ae24dc448888121fe0c541b7831b05e9218643089ad070200f401f8741212921863ea87db94221f6c0348077003208bc4f38041023220343b091190a9a0f3c0e489b7072e2182406c06900ee0064117803f008227844d28a9315360f444fe83a90c4e) (ReplayFast.packedGroup 6 0x19428d9c8b7105d145e08682d90aa60bec5a645118a22145a8d8c6db0fa12dae1d183a916d546468c8884aa35f10dc455880aa35b02042d851ab892612440428083068a0cf43a0878ca353049c0068226a34f468c08951a5891211a28d1c8ab104546860b285b0a33f11d43fd519d8d7e0a128cdc7450f79133626686c0a333053407c85690255465e0709193812a03128c8c8550451463e3238446a31703e4089518783fe086a322c6450435460607d8112a2ef04cc01751758a02161c2314097812e03128b9c6f722df209c8afc81b022545662dc9126a2a3001c050514f90aa212a8a5c8531041450618681fb045544f62118c030cf6111a890c08b224144e6592880ea25b1f4c5fe512b8222428c094512980f614d205dc08b0175448605c9121101d449e07e8171025220a441a5121964a028288cc08d013e05c44188802a227025407080c2a21f12b430785d6a20f09b4717838505820b1c882c289051643f612b821aa1f70adc18e82dca1f303bc86e50f78346050c29280fd102220a409450f5808243ea879c647089543c662d85dd18f52e363a98751171943b63af90e585762892871c0fd024d149604880b88a43148402f8524a1bb058c0fc4e1f9d9e387c32a8ef2a19b154408950cb90a61fe233bc7f9120219da85fc1590689226e44d882e9807120c60150bb83f6083285bc0410076136a838c26d216e41c285cc26d06d142de387836aa16b113427b50b182ae04ea852c0e3018d428e40d8826a1430f14835c6d10f853d1e0d68f4687071d141c187b887570eac8355095856e3a2a75fc7331d7d423e1e4837d2115423629c8ebaa1170d9c1b487170d6a1f2a83fc6c51f6141f615c837106ad41e624d84c4a0d704943af906aa0eb1d8439e878ca0e30e1c3dc506b863a41a615b8316a0cb09b41b65051879e1f2a6dac5991b69412e1c987b8a0771b743b584610cc940ce15b893ca04b1aac1ae50178df61f0a809c375126d403e1bd8366a01b1d143dc50058cda1902801c761073e1f2a1bfc3c906fe38e43dc4ff78e7a1e427fac74f12790e3e3a2838f0f713f6e1dc8267127d3f5634e87b49f8b14ec2e04fb1886a190a7d5c21905f9378e1c08de29f0b0e1413690d50e420daa7a6c49d0da613e27a4c4ab0d811ab605a8499053e1fcc3564d278e8e349a522ca4506d53bde3b587249bb31b746ec4eed8d4e16fa773c66d0f313b8e3b087cc9dbf02540174ed9815e08641464ed58d923a2c4b390aa9da31d947584ecd889a13e2763c6cf21553b0e3b08eb09d7f1b1c3da4ebb824a15c62cd85709d6f1b1c68a4eb18e820ccc3c84eab82aa04d24dac169136a170435291209d4b08643264e9f8eba3a6e11287991d23457c18a4e8b8c521d7449e4e8584e60da273fc1251f890a6e05a86d3053539ce6bd8d9a9cdf45040f14e6585764532730c085010216ca72dc6290eba359272bc1252279393e3a0908e9c97127405a86d309e9391e0ad813a9c83099c4da487990f21c1271ec253046938e6383870f0f961ad41b24e3582c60d12717c385172538a60ab81349c43206c3fb4e1d8432194270cc07b0b65384e2538dc69c1f14e42ab4e05894e17942ea4df385821c926f5c0970191378e1368a909bbf084c1424dd988c2143a6e9c3791521373e21384429b971d9c36d87c89b8f02bc26e4dc38e7624f26dec89d119536e621a86c511ee088431f4db58cda1e326d6c37d2285369e21184629b0f10d42ab84bf1176235a341c7670d06361a6d1c7310d8623dc3f8822112ba19043da820706de0bd26c3cd870f19366e47189309b1b1cac2a0859b1979361e36d8767090e12543324d7f84aa43ba6bcc4371156019a6bac7430f6d1a2e04c85128c971a2c3254441888242426b7c965223a33926b5c36f0f6935963f88930997b10d465e4d6382b204d26afc1670b6535661c0836a9aab097419e4d478a82166c8398d438ade34f646f88f491330ef444c88f29a6719bc65cc6c5197132f62ed8cbd1241349e10c82f69a3f259468dd11d1241345687c87b49a1f1f844074d0b872a0e241e74d078ec21f22681c63f1a03155c67dc8d9121d178e2f187b699ef039c0634cd7893a335c8394cf38dbe2bba676c5e90f7533a62f487b699cb15042ef8cdb893616fa66bc8f7118613d2669c2490655333e39e878e999714ec662c49d0b7d32f62ab88d511e921c6015813485531fe443882a8997310d431f4cb18d861ed2653c26706b9327e3b08c858dbe1f22602c0e5018d144635985109807108c2334bc78fbe1fa2490c49b12411fbe36987ee92531e7c4944bb38f4e45ca5d5c7a122ed1fb61dd87ec97271ea48584a258f36429204cc04b013127963148c02936b0ed48b749638f4e41924abc699214525461df89e48c9718bc32546bd8c521af24a7c75b229525363d2913892971b4487b450980a214224a2c47d0a4d250e028907892831ea4834493f8f42422a49cc79d136913c638a84f0926f1e8451246f7808a1bda182c7a50609244612e8910926b013c83a493382b20cf2497c04d21e5248e1d990fc92431e7c88243598f420d6231fc6270c7d044601a8110841f00dc1074211806e0842106c037041910e601c8438886f00e421b443b807210ea04fc033013d028601980a0814700cc051412b808a04aa094c045025104b6022812c824f)) (q (ReplayFast.packedGroup 6 0x4cce0b3878b068541ee83d8526a663198c1195225a44a0792997c4d916d14cb624a85b2a657123c22353298912119a941d2830b2d4c9e0b3878b092a16ba93bd27703c5457e00e801709162ec22cfc59f22be239a992c4230906110a991c4d30a694c8624685aaa5b7036496d531f811a0282405c80b119e14a296ac7690c264b5298ec47108a94c6e0a1819b132604a298cc261010d4c5e28380c6a55b125424886f0a2df05048b792aca243033425c84ef22414c5604580cd01714c4e34386eaa623121c231530f81f2439a986c41d261715b422a53098202072c09b498984b643224c3c989130e021a983c6df0f9d4c1624885b0a33f01248cf53038e820b042bd5301802e007404342cb83fe0b2a97fc0150036021a97ec2f105c61c9297dc4bd01414be624880f10a694bde2128444a2a324ec489865a91971244280857908c5232646588c9103a2c948a88110a5eb1d943b18466a5e7012420e8d78a5e30b8c10d52ef84c21a4a976cc1d18f2177c64542f3823e0b9417987248ccf1b7433346e189a64ba4212827b0dc146060a49180a5d712440ad857d0b554ba63238444a5cf13bc0d580b8a31f123c8c752e589d602e2971c1ad052202da970c1ad0a494b7e20e865508ad4b7604592db8972028296cc03b01d2021a96bc8a3115d4b5636f87d0a5a70dc41d1893699e7184c6794e098732466a6a7c42708912da66a78e0916d1353e6a78b68a5a315a409452cf81f60b6408852ab847e4aaa966c14301fa066c4c98126938303ec0a685510b07044c4e0859c8213160c0848136a13b01fc84e52cb847607ec10852c984c2096432652c7828203e40d89172a58b137c29a50e783ca439c08952c38906142c6d350a981e642a2960c233004a031295fc48b257b134422152bb812202da6a0c70b073a1ee2695cd2b0caa350295cc5691b1124264848912a1ef033c87b52b58d724ad26f4cbaf076e0e9c5b74d31a52237a472a82db1a614ade0678d0ca56b0a2c87e8288a56734940a68dd6a56322b422b52af82824ab607c8126a5570c1c193528f82164452700d28b1d9211dc77446b1a51e1ac470052a985b642ea953c15102923522952c81f02254a8e07092a1812a030294fc03f00760a2a94ec0d52537023404f50fd8c5e18d487e529982c216ca94bc0df01a2343294ac08504354a4e16d8b4c965b0c345965291a52234dc16a8d28a5230b5c16c8deea51f091c1208de6a51b00e401b8df4a51711fc23d8eb889cb07ec272528981aa0374666528785de48f2942c047008633c2728d2851ca208f4715528584960904701524d890e4932941c167090e16ca940cd410ad2348a93dc0d5011a49ea93fc0fb13f10d1e0418085068d2d062dc8d8096772cf45a08435167549f606a808d033649ee04f927992de079293bc83f11d2049a93ac4b70a9e3042939c323165d49c6317863104c21a4c0418346a47b18bc31a923ca4df426c439526d9cc6397425c8cbaa4d7141423252698c7a3722933c143025149960b38346a4c701240228d7298a318bc3188c510cde313a930c7130e3e18c431985930b221404232525f8aaa2d3292ed25d0eea1ddc734525d9cea1de4779525b8d56171292cc62f0c6a096c10d4d038d8a10d468152579b92154c6eb52558a0e444a929c2af0ddd49463178633088d493e48087f8a49b18c4319857908cd20163ae83a90f320894402524b855609843755249861a355a923ce011aa20b6473a52459bd218f472e5243844a3842920c0ed0a6948fe34786e892571c4c3858493125548f612c821a974f1efc6708ba6a47736ec6d782d91a4948e691c8dbb07f236da91cc3fb07fa38b2777ced71dde15a46c2523784a208ca91ac261067948ce38587b686af23ec8b08356a4631d0c3de4ea58e8e3a9289dc48922751ff63fe859ca45f22cc475522d82b615fc09c522b82b615fc24385aea277095489d52298846111a453c8a711d5489e2c2858b0e494896420881b0221488e42181ea9aff094c1194a9d82aa2a72138c2c704e20d92328c66b1afe199221fc43f0ca1488607880f3082d487e07580f309b510f6298843d09b548762f29142a4371b94360521992aa09cc1b649558e462552139c6bf04e209cc4b151f7886a47da90bc4a30a56376290ac4a70b9d484e014821aa4231b5433e86e8a00b1bc41039004a41f204c41b4eb799ca177c75b520d8e7a1ee2905c2b70ebe227a904c159027525562eb84b312a9481e230876b0b192a3e3fd8a8ea40b129c54942a381ae0a8c04f8b2510d9480e25f851b0dd1480633c86d50dd147fe36b8aeea3fb1dd42ab51fb924e24b243cd0fb056e21e28fcc22111ed47de31f84bf23eb22f448751f3891e112a8f8c2b7113d19ee33d8792a3df2acc0fe90eea3db1c5c1b551eb84320a128f4c3330f29479e07881f8a3cb0a34144821304de00ba8f1c1610b5547862a18e04a3bf1e64112891b110a0c628eec69123b7006404351d9820e04243bfc7850efe1c928ebc2d9041947560ac87890f06474e09c91d18212041c39251cf88aa205e45b8816a39b06fc06051cb8d66136a8e4c2c704e20daa8e3c111064e223441051c588de107408991a3086d470e32a8228a38323a409391bf833203028dec03301b21fa28ddc16301c643d2370c6e10d8146e61fa81eca36f0bbc08f51b58e8e) (q (ReplayFast.packedGroup 6 0x153438387b8a2931d843e549af844a3a442dec66f0f3116b64d7822e883f12b42d642238f3a1b4413383bb124e225447b835d0e06171207fc26d2291024e4b48967124e312449e8093062a03fc2de841f04461f9441b81708d5b1b4c35647ef8f3a1fba8a8c62922a1477634791dc948b1ea45224929893624a29c0c47927011b8624886e088670524219530f82864c3a2cfc14d0b3d4bce23792f285e7057c17950e78292439a9e1c4850b55471e0a591c6a3ab18c48ea4d478ea2351a75dc75f1d753b563ce8ed48857014421547ed8da21fb221fc397087d4e9623e93a4a74712049d1443788e610da707c7331c1d4c0e3d49302a63703f498d535381a64d4a971c09125c5477e3ae91dea78317248a153bf891614d2846c75f211926d62fc89b4913317e444c4cbd8e6e32f2874c03521d145c636d9170a76711cc9d94bb1809a2ec2967c14b259d4d5e0699356a77b035c05052e581a64b92973c0d325cd4b7e23d92dea5a3051c96852dd81a64b72954c23b255149f60a1927ca583039496051bb84c246ea8e1c2412385475e12291d6a27b123c89e512d8fae44b2210c62b0841251606f8944a7771d9c9de53b182b64eea99bc25b266d4ea628393b0a74f12249d4538d84b64e9a281c4890a05466e1cd919a8c8b096c32244a982ca4c12054c4a901514bc612c92f0a6130554984533384c24cca974c48f25d14cc612a9330a17708ec85d443d894a10f28dbc15f236d45d62429174a0e30e1c83840bb819a02ea763c6011d8d1bde0a086f6860b1da418249238f42248a04bc0e5012d48a62419228a3df123492851b18ece46c270ec7471c39369e2418da689f7121427d4ae983fa2ba254dc483153545c63b38650a2b70b149c65021a2e20daa6bac5e91ae9392e8b88e2e888311045f58e4b20420e749df44cd899a2faa2c1c14d0b0540868108e4b22b631848858c5f0d8631642208beb23de1332810ce4b08822fac81093bf98be1b0c62c87d90faa317463091ef8ec2279e34389e6a04317a48108c10a2b711045f587d518be442e1ce87baa1b31d8457a443f8e8e086488f843f04de09ac01782c502360bf2810c6c5215e316276cc4a70bca174a725ce4b18be0e661cc900c9c9711045f586c318b23a9434384cc929f1f645f544cd8fb23172220c44118c21b5c2668bc104da0dec34cc3c9129913364a7889521b231648858c5f055a110463086d726263174375867918b61d3c39486c718221a6434b869d099a3b644968355073e4dfc5938c4d170a15048ad8c550c222b424a7d10b18be436462c82ad0882318436b86eb0cf2316c3638c1110c230c433686ef0a361a5c34a88c322ba253c626876923fe182418285ed18aa2b447258b128883442c62f82ad0d8e30444308b85088230c276cc2bb170913361b783751db22d2a220d1ef17820edc3ac84e32216317c15686c71822436462c84cd0d2a1a743e987af0f62317487f822f0d0e1cfc08c889522c2316c37884411536219c4b684d116261f0c112829f09e640828f7d10b18be0ab43638c1121b23164136837b05121f4c62e86870232134c378510ba1b2442c62c50d98d8a1b0c6088c5f217b0e4c676435ba2da0d6a266d3bf0d861b1c62c8c110c5e0ab48f78c610f4a1b5c37586ef04aa19e486c84cd217a0a1a8f7c6c318b24f0462e86870e7e47bc9d553c18fa64efe62f838f055a0e4c3dd90af18b20bfc362871d2726304426a86eea77b185c8d8517b84ba45ea9ddc58102714ee649d887d06294ede3268446a76b12142808468a66f123c99b522f8ac64ecc917859ca767158c2738454a763073467b53af848218f49d6c1fb041d4eae39f864ca753198c23250f3891e43ca9d3c6470435433607d814d21994e962778522a74709340a987fa886f158c2d04005807222943fd8005086d4e861fd81e2a73f32043e98c7ea73b106c560539b8a0e33da9ccc3fd03d94e5e0ce92baa72b0fec0f653938d6a0a12423c853108d4e460b280f121e94e3e3b28596a153134c992465d84be42a2281c65d0a0611929c6c2c3005d14864678520a71703cc29a52bf88464afa9c4c507270f039c29a53858db2128c3605383a4de0b7a5d8c1571761465615d8319232a0d529c0c8a7086d4dfe3b4854c9be71ea46f9519b8bd2466a9bec91726f7039404c4e0f8bc2383a9bcc499097d4dde38687150f2113c62c7876509e216329bac48508c930d6564861718694dce55a861917794dc62e985d50a86188a084c157021204dc2a585ce8213055c08485d4a6df150c30485ce815302a4137809aa6db1c54386878ca6d7114c33789e4a2df03e48b753698392174a985c477083a139c985518b8282462a9b3d13f26cb23ac2d04c4f8c7a313a9b1c081010a16aa9b0d24f0ce5199e231866708cd4d7e04580cd014109ee13d86c0a63b107498e535d89ce4c729adc03908ee44fa00bc01d002e05842488086a4f349e40505359890e021a9abc09125c94d563c1878902054d4e0d992e4a4ab073492a5351890a1414231534f8a16071c889534d916e019a9a5c48b09a6110a9a4c7750b414d1e15b8d9aa68b44fc9a1c84503c94cf6248933ca68305942d9533f892a4ce2219c08b00be2c9440d80a10866044a99ec16501e24c0299dd1b308b14ce60b292d8a66f191c34953358f164cb2453c8a70b39) (ReplayFast.packedGroup 6 0x18243e650678c1a32127abc5ed1b95178e30b87cc87e33d5c36b83f10fb21e942f185e514fa2a045e7906714d2433a7afc38124393d5e1f887d90bca42dc7ab910b15b93d5e7ab83f1216e17941a4876f0dae521c2d487d907b60e947af859b067e49cc1e7902e8bc7178c8cdc70d1c093d7e8858c709eaf0fc485b87a10ede1b5ca4385a90fb21cb48cd8add18e20e9429c859b0ea22e6c19182bb1a17049418b887d1276399c9048d7a907b3a3ca448f5e87e30fc43ec83db0ede20f46858f57067e49cca4591538ede16a45e78c7115ba2e6c2cd83cd205e0ea45904f57a33650a45e74d0b8fb20fc441e8d0b2916392e3d0876f0b520f6c3968c7f16b231c429d832506e2166c19f8b9b1cce0e848198893126e2c82685c7a10fb20fc441e872d233629f45408c7f18e214ec2cd875116420e8c5cd8323057610fc6458627135e24ec9dc8c91129208743b3877d0cda0f5241ec30529162b721f8c3f11a161f64a48883d29162eae29d879f0ede16a41ed872d16b231c4192859b0ea217cc19f8b9b1cce4d1c72b483d8fb220f21f8cd0b0fb21cb4a47853b07e2522c0b483a50f422d646388b2105720dc483e87510be6099c449942317550fc63ec948f02d2342c36b872d233631c42cd87510be62c8413383f10a561ba4336947d0bb23f1447a88fb121645843be83ef22a50fc61d283f09a1752349bf86d719e606643ec883d2926392c2f48d0b0f75392e939876f07b60cfc53e8a811eae0dbc05792b51c9643527abcc43164202d40cc8385226e30147ab5493a9162f3aa48cc7f225e2f1241ed19b1079523ea458c7ea91b4dfc1cf8cf30fb20fc4a45c5e922150fc663f8c43164214ec0b4826707e152266f590cea90f18245775485978a51045de54838d5224eaa07c0b51ead30d62f68c6707c630d2a05d0b70bca502c306940f122d3dbe05a85fd1edd42de3088ed880e701e4020803b00e64b1485b540b8a56502a40ec81d259d52065c5945516fd51b661a8ac90c262b4a61ac1990c3230d273fc59b1cfd50a6a368adca80f14ec21a942920f1501629584a309b520f69e68bce87e350142fb9481280e23ec1f8883d0375520624e8169074a17dc5d5547f84ce2c82a3ec52b0946371aa3dc48b089551e63638c1ca8ef05a49fa547597360dcc5b354678b36519aa39c42f1c3951c60b281f8a3e31d4c8f8542b891a112a4b0c7e1028225823ffc49b0bb614ec31386c5086a50ac3ff51b18c3246c2a37c57b0b51507e29d941ea8db0f346f1546b879a2d0a939c32524e532f629d8cbc9abf114c8a84347868e357aa34cbb70bb62f12a33c4530add50ae46a8556a36b18a4365849d124d3fd63148ff49f5708648da942b1f552a6e54d92290cf23a92510c0511442489c085546582b2451aa31d3252121306e2f085dd1835518688d945f8d6e1c92a23c2bb0e66511a88dc2c3223551768ad8724a8b71ccc3cd853928391aa6354870106a9511e29c9446a8b31f7c40154578aca24f2a2ac5ef07c5514e2ee8fc4a7cf17749f35279833649e26acc2c11ab1514623c9366a89f1d8c3325437886a50daa26c70f0e2e1e4aa25c499124d51263698926a88f1d7c5125445863a0b7a42dc85b108942ce84d88f106e617748595443809e014433542878d7e0a1a113c22710b620aa423c847042143963a990e4a8831774a0ac5f719952f5629d94148a472f54291543f817250f661b81e4a4f3023406a9278a44b03ec0a49224918f181447e88c6a87705a4a02541d8c525072a1cc85d0fcd33ee67d8642a86f156c83c810d286b02740c651f5a3ea41e2a19c55711b224c2a18c6290d96249a1acd16d06b150be2a18724a0f3176c83c4d27872e1d1c70e8ea504323eac69392c9091e0a3405590dea8371cb4a0d542d888e1382a15c42f021a156aa14c55b013a509e086819486b70d6c9fa542591261714a11c6a71279508621a9028a83f505c9fa541d8eb624f232cc29910ca1962a0dc6290e9e4f92102c2c3040950661318926a82f1e8447a88fb127a4584354835ca7eb176c9fa5415893a1712a04c7a102d2176c24d9408840b09ac10254138d7e0a2a6b2c2bb0ea63592a08c03f00760a32a07c0ad014e03022b8c7510ae1503670e8ea5091e110aa05c4a309b93eae3a38faaa7e3176c9f850338ea640ca327d3250c9d4fe631493f8a813440c9fa54078536501488e8862a80b14ec2fb849d0b8d500e2fb8920a80309cc4aa836aa7ff0db435a86bf0fa24ff638a85d6a7f718a43ae93f9844a4ee29f8c737086a4fc49fac53b27e94fde11088bb16e54fd624d85c4a7e7227c48353f1a3f2190a9f7c6b309b14fb612e8344884b109422153eb87ae0d9a9b0c47f26c14fa60b0811e8d171ad435c86bf0d1521c60418870a7cf14ec2e241db809a012c0ed50e1a1c22c0c2cb53e58f3e14ec49d53e38ebe18a4229915112620c4c4718572a7c3457432d53df84ce0aec1128881862a0a6443388809bbf09ac6ef4137820204da9eec2a10de14f6e36187310c81446e39182c52236175a9ecd3d90ba2174c2a584b3005d4f662a484b10b9d4f5e25393d5815e137a9e9c03f00ee00f403a90c505e94f46017805122e108161098204a79f0f449e6c2c11c5d4f2e25884b3005e046c0c853c9a33a1752049c2bb04ce2594049908106b94f1e1368284a78b))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc2d494bd17e51f361da82bb0f4214ec0b494bb0b8e1aac3538709127d196e16f8bfd0cb61f4c5ff465b85be4dfc5f9865b17ea4c1c16f865b17ea53045d7937f17e6166c29c8bfd16de1d4c39687cd11ba15bc75d8ac10a9a1d9c5fc8453298d1f362ee911d0fd641cc34d8d6b2115196e16f94c1175e4dfc5f9865b0bda1f3438b93fe8cb70b7c5088a1324322b0429c8b6f0cb63aea90cc6112431196e16f8b6f0ea623848ae916b17f22c9c3068be50d96114c32d94c9844a2bf2a60c2df26fe2fcca608bf529924c1e2f685ef260e2f92a64c2df29822fd45b782bb26fe2fcc29c876f0b522ff43cd872d1b362b042a6876717f23a2c47a9455298f2f94a62c6df298718643e754c185be4dfc5f9876f0b522ff43cd94bd297f17b459354bd85be2dbc2cd8d9b1582184482a83b315f9366e15d859b0a721d4c39683b51d763a9c6cd54bb876a0aec0b49416a9730ab443054b788c2163a9eec66d0a364f722acc72d0a72166c44f8558a96b17e468f90a0a96744bc5ed54b1a15e31e2735cbf5175e0e2473554af968e2b8c3ffc6c50936189c3ce872d0da2099c3ff87f50eea241c65c54ad872a1eeaa54c93d11ea16fa7d8c6c51f6232e4103866d27261baa31fc6c5086a189c15c874d0f3a1cb4496889f0c7e088446889371f620b6c2ad51fd886a47f465c54a18bce3822a11c1690f423f6ca0b88932846171a812c7a11d4e505c49e85c711264092a44c679191551fe33c86eaa8eb1b4c24c87f4a0df1e9c2f28eeb29123db24a5c1690bba41bc44b91610fe2257c4a55449893a5122a34c7cb0f9a1b7c30e541987224f9e156841692971ed434d93e68a3b099c56e8c9914fe29ec2a190851c0a310c9018c23016a0a6c24c894b118a08f428e851f05514f4631385431c0a42146118c430d8a12641a052c18d6a0a2290ac5e524294a7e25985d6a507099c5915273a506164286ac72d0a72166c3a88e8d127937562f293d69a8f114c6a34b3384a24b0244dc0e301850b7e599907105be226ca4986d7166609b416f872d070a4724717929f056a1c84164841f21aa12c425993eb27a22a044e9899914a229c4518879b0ea614e45c6c2250d9a357a599cb330fb22e345e74b338fb250645998b8da24a0b7a599cdd524e61dbc1ed833f0f4216a43968b5916662e3463885390b36399c49e889325a62c82a14c72d162e2c8429c87510bc22892a0cc2df113644961ce8d649bab0e649e69493224a51d4191875305be0f6c396876f28d216a4a1487a106e60e8415d8c710a72166c1fa83f30dae37543088dcb2832324436693de9bab2b74092831710fa24ec73394ad1ba951a644d82dea24b524c1cb872d0ede44942d494290f421f645cd8b8d18e20aec29c859b1d1a51faa10d1f30896122c376541995e60dcc59053eb8d7e12c4259929f005d1d0e3a1864c913740c4a4946039136180a9e2c4ad0c1e174a0bac60b02e9480e64c8add0c02310a8a9cb770bc22e6a173c2e70e49449616f90318c1247fa735c5e70f7a1c343878e6aa053150c30485d6a0034dbc35994868b2b0b046ac93eb0d7e1652735c5e706d61afc2ea4d658bce1eea09bc155026d0b7e3eb82de9757118463543f188c2194216fc2df07e241c4a4943f187e241c416f43f1a0021f646b282df06920fc41ed872d0ede2da42f58c7f16b21e7c29d8325067e2e6c735903311ea24842f691ff1756454a800d3cd05bd392e31486cd044a44926b2c2df07e235943ec8389184535961f88c190a761e7c61282df0e5a1f646118b0716ee1b5c85793c50ea60c8c1d487bb07061ee460e83cd0bb22d1c3838627158a0adc81987c927ca4ee44d788f50bda237410e8c1f199642343358c0b08c2305216fc7d705bd2dce45d82210c4e1b14a0c8b728ee319b433c8cb917910f7e21a8b5285bf0f7c16f8bd1073a320429d879f07e2309439690af191a10d436287b90e8a2d6c15c863f25a62c8a31fc627112a224c110893d0ee218fa16fc2df073a0f7a16fc3df07e21cb48578e4b0e0e0b7ca348bc5176e2f2443cc6c5086a126c36b8af50bda248447b82211176400465c42df8e8a1c1c939876f07b60cfc3d090af07e21cb436b8af50bda40c4901853b05be0dc45a38b53165e24843138d6485bf14ec939876f07b60cfc3968e5320520b7c490843511ea2e548198b5285bf49cc1f8872d168e2ddc60e82b723e21d4c43c8873128e18f4a5082dea40730645a88c7906e25082818d1f30896122c37450018cda480a725c7b907bf0f7ca4983f10e5a0e5c3ec8b9b184631fc5e78b330ea60e84a0f81691c960c1456e43dfa92652a41f885eb16d20f6c396876f0dae1f641ef83f507de2e6c6118c7f179e1d4c15d941f02d22b7418285a918e2166c8189001249638d2a56d0dd295703c492954a993d60fc42f58b690e5a3a4c3ec8b9b18fe2f3c3a9853b057651fe382916128fe4552a53c70f1c5d52962fa8ccaa947447477654838f424204a4154998da252621f8d48b07e1426684c8cc4a943154c3be43f187e2524aa4fc3af15e552769f28964a92f525ca4dd49b0c0217e461c549b990217dc62254998d9e2c32a4bcadf15aa17d456454958f2e3262a49c3db225a1f6464c5413840a07f4a0954918912163aa47c3a707462c8aa46c0af03254df69be8860a8531f645e753478ed2) (ReplayFast.packedGroup 6 0x44d49eb848b0e3a1ad413583d91536086410a91710d261baa020c04100765014039504995d652d4557503780da047a735c6291cd540be12e90de8d1701443455025855a44da7f3c331065e45e404385330ddd3bde3b58eba98ef1c1c33449a585920d9a091c7530fa62d6459089a519220c841e0822518ee1f0a07fc123212e03fa776c04d0096074a75dc6790daa194475d83d48cd319e43344ebb95d2193a756c5b30b2531de63b83149cb742147f34d9b8a863bda6b5c51b098d048e3b780ff18da048a6a3c5e7295931b61c78393186b0ab420b841302c60d0c58ec2592726492a4f6c2251126312418a4771855a3ec23a7c53b0a72319a37dc9670f8519a6a3186688ae30edc15d85f527fd12865b383c115e5127e2ff908c86232d9c15b83210ea61cb48f893b9120e08743b883d4860317640ba412382460c042508311093e2e6c5c78b2722d64dfc2f68b9717161d3c30c8b7f093a351a0f4c7e503d1127e091830107660ed415d831109421e843968b27093e45ac9bf85ed0a761bec4f68aa50c322c742b88b0c93df25644a9893d11e23bb24f6cad318da396c61a41e9908a079e0f3805b03d1128618884a1164e18443a7caaf07722baa250c31109421cb43d082bb076a2c9c8b585ed0c1a184456c8ad3159214e42b8c6cb27c50c46188851c894312845cd83b3164112869a384a106230edc187c3b316450c06091872d179e2d9c3cd87530e9e0c3c5e2853b0dae2c9c4f7937f0bda0c441808bc30ae2166c46e88db223a251ca2a89210efa2ef45db866d13cb14ac374430f8f364d1c5e1853916ce1d4c3968b2722d617b4306861117962ef455a86cb08a64f8c75d830f27c223823a7cd6b179d1486098932c8a3b12845cd42bf8ea608943cc877706290af684087eb1faa0d52091c2bd0ede048c5e782bf0b522f0c29c859b0fa62f4436b8b2722d617b43068bcb177a1b2c22989e5209219b49da86e8857f048c5e782bd268e35aa091c2bd01fe1dbc3d082bf0a421d3c5cd8c990ea6048c2d48c711d5a259c28e85ff13d914762cd8b9b0ea61e846cd87c320aa2b74367860f1885048e3a78b9b0ea6148464c80ff05be50640ef81f1210a2b749018c431d8e2c844b4896b016a219c41d81bd0246147273fc4930a691d3e290874f09421dbc2d480ff283207c485887d318e639fc56f474f8a421d3c07f87d3150a2a2481286d507220ab4a0c84130dd607d40fb924b0cfe021a812c0ff0fa6324c1c882ad2832104c0f881f7210a2b7c0638c451c7a2c8c11280b51ea93ff624692988e9f1284290c2bf0f4214843b793470b5203fc36b8b270bda18441c882ad283213a420994110dd607d40fb84932496021c5288d9b12fd14869a3916b0a421cb45cb8b8b0e9e14e42cd893b11ba2c9c2f6860d0ade114c5bf4ead8e5a3ab27f3c7a1188a2c8c753c26728e939ae11286ac857f0aec5cd82bf268e12863e98b9c857f03fc15d82b9165e0e343b785a91cd50af615e89eb057e12845e78bc513de35ae3e98bd093df14ec5e7872d22d62f2ca0d8ff511ba23d429d937f164e2f0c2f68ebb28aa4dca250c2bf0ea60af44f580ff0e5a128463f86fb1932422c4f6c55915b91bee29d916b1922506c46e916b19221d4c3b7937f164e31c42d485ed0b36366c2b78add08a6186462144a18ea603fc39687d3094232045428a890a761774512836f06ea2d6c1569419082607c40fa81f7065e2b7c04387cd293614b436c86ee8943127c29d872d0ea61774512837506de45ac07f937f164e17b43e6852109422aa42acc1f1283114863b785a90c523a9c2cd8c6c89432c9c2f6854d0e2e1c1c3b7937f0b52177429d80ff05be1cb449887f107c6514ca36859b0ab2414c08690e90bd60be47fe81f108222184564449fa2d61d4c396876f18f64dfc59386290b52319c2f685390b36366c4988ad511c618642b7845318710afe15e89eb0e5a1dbc5cd8b8f16ce14ec3e98b9d22d64dfc2a68b27172e16a45c5874b0bda3fd42cd88f5204a52040b48619155d0af66b5876f1fce0afc15d82bd179e27b44f785dd0fa62f448b5937f164e2f2c2d48bc30bda166c82985eb096a1bec46e911d28aa41cc5de84a1093e14ac009852120991bee2cd85ed05761bec3818ebb0ade114c9b94fe7856a03fc3b78b9b16ce0ae4597838d0fa62e742a68b270f4a4dfc383871328de39ae5c5859b206e0d3c7f3435da4b60d726b5cbc505762e3a32dc5b5069239aa07fcd6b0cb60e2407f4d6b85be35ac90c4ead8a72166c753893c9ad70b7c6b58bff1d5a17c45f985f517ca17b432d8baf0a762dbc15d87a10ea61cb48178bf9242e40ec5ed866d0cf22fdc31393f3197140be1db902f07322cfa817c7a1057618a43a9832129924ee2756c65b05be2ebc6b5930716de2ffc1db82bb0ea61cb43b78ead0b522fcc2cd8399167e0cfc190902e9d5b14ec3d093ff17ca185475693e5127a259447a87c312421b245ed921717f14ffe29d86cf0f86259488e9483294a0dbc2ec87ba9a671cb4699530785be2b043968b6f0ea62ebc6b58bff211648665fa91250cb5422e2fc87cc9ad70b7c5d794bf1ad52196432829e9ad70b7c6b5908b05be2dbc15d853b22d62fe4a0d88dd164e0b7c5b787530c2e18645f9946717c9422e16f8b6f0ea61cb456087cd1ad72fd49a387a105be)) (q (ReplayFast.packedGroup 6 0x351c3dc87bb2962297c52d8c1919020e3c383870d0bb20f6458c86270d8a2d440cc81f10da20c8431f8093135e1d3c3e18c7b055a17b436a86eb08361a04939813106850856058839519da2edc10a8bc50f3e14ec8578bc90c4e03fc1cf872d0f720e3c3838b37062247c45e589071a6508566a380b18ea603fc1cf872d042a16d43cf853b04320aec05883cb0f9a177487287ff06ba0dbc1ba85eb12fe2b1455486d7055a13a484486eb09262b5c3448b711c3a26b487a81f5023a06423e6c2bb0a761e7c3a9872d16422b747ed87cd112617b47fa8dcb19211ffe07f83cb0a761d4c1cf872d0bba43941ba835d12fa25fc55486bd8dae3f9a1aec2bb0f3e05a4a5d942506b902c615d853b0f3e16d43a980ff073e0b7c3968f5701622da42f586bd14fe29ec64c8c232116507c56e816b02da07c459087ff191607a449e93e511ea21f448994a5057e310c64882ad1de107a6315862d03d2376a35ec2bb0a761e7c3a980ff073e1cb43e990e5184a0dbc1ba941f16b605a41568adf211207c4646819108360b9469340b19eae0aec3a980ff073e1cb43b788db1932422c56e8b210da21af405885a918e2166c2f88e67293a1f0a35ecc990a761e7c2da80ff073e1cb4a4a87c312ce0e441569135127a3fd435a8627192251fc64540b18db2128c29588610c2a1ba415089171bb219b405886bd1921236e29d80ff073e1cb42ee87d321ca2a141b7837516b620f6156913506071ad47f342198ea603fc5e787d317a20f2c5798ab506062edc10c8bc30b3617cc6728d3d1cad0c0e07f83cb156a2bcc36b85dd0a7616d43a9839f0e5a08645e1859b0be6395c47088dd11b6219c88e8947290a16fc29588610d561a8c35386e905424f94336829906061df210cc6d719e62bbc5de85ed0da602d466b851b09d108563a980ff0e5a1dbc41e87a1057608541e58a5d043231fc5908add206216a463885390b3604947ad8c43016a17f484688dd127634444978d7a9ccf189c7338c8a843303fc1e582bb0f421d4c1cf872d0ede08645308ad516322da42f58c190dae099c363905506de0dd415684e916a21bac2498b7119e616a43a78c672112166c0928c791f96349c083813c96e30ab429a924103ee1c740cb82ef083508668188f5b04312a6e156908884331b5c07f83cb05761e843a9872d0432099c54d8b71158a2b4c5648ad70d8e14e43698499055a47eca3f862915b12dc654d86d7055a1bac178c0ff07961b5c2748cf7055a0e443b785a9092614d4920807d00f607dc38e841b21e60d0c70e82f105de0b8c6358c3d0d26431c0cb859b0b923dba54dc6d70f4a1dbc31b8391055a13a437584930a6a490403e807b03ee0a2438e869308361ae41358767068619445b892fc84331e8407f839f0e5a2c1c58b94290a720e4415684e906ea4224375849315c62c6c92082190e39297607f8215079620f415d87a10ea61cb43b78a5d18fe2b7425385e526de16a463885390b3604947028ed90a9617b409e8e732119297607f8215079620f415d839f15362b5458c86d704ce297444a889322ba312446f82bf18f61d9c6e585ed211a414c6338cf3187129765308a5d20263f9c5a85053816a1b4c44a889310ce230c8ae8c4905360a7c15f82a1043a31ec377866b0a3642d254dc2150ede03fc1e586d700e70e4415680731535396e1c882ad1fce2a6e54d86ea842b20f415d87a10ea603fc1cf872d0ede3d5c9cf821520a607c472d8c991642308c13386d121aa16a463885390b3644dc6458e67127a1c144968967110a45743e182bf055a26ac6488ef18db251fa733c62919221b54a3f8679080a3bc43bb8e66a26f189c21a86c5126247ec46c84990aae310c2ec93c4a1ab2a4c84286bf0d660e441569097851213a437584932481396e07f82bb0f421d4c1cf872d0fa62c8c61282670bc21b1c82a836f06ea2d6c72d82ad18e6106c29c832f0662422464691eb1d4a387410c86b521ea1c7407684e8a113189c9f98fb09cb730940cc8a93210a125c2588c451cb650346465055a0aa0d5272dcb230da61b1c2f0826705761e8431384351cb6249c8fd88b9112a14fc9bc84c51246147c88c5055a2ae1ed210acf5705761e843a980ff073e1cb425385e520a64da40ba8e051db24f1429b87150bda085464c8c712932166c3e1896711be507449e856f1922189c22686d52912199210aced90bda381429b876f0b52179425380410fa64a0c6228c7316461b4c2cd9055191a42241b78214a1131e8407f839f0e5a0d5444990d5283a1004649906f8daa51fa82ad36b19261b545d9505387b203fa7abca890fa62a0241ec0ff073e1dbc5e28bcf0fa62f4436b83cb290e2bcc55a85a91786166c092883d176e3d5c5e482ad0dd651fc3368bcb23be27c415a82b7166e0ab46934f5b8c1a12b49fe90669eaf166c21a8e0f11ae234411088db1a6642347ab8bca907b1f4c5e883cb156a2bcc36b87a728162ef405a906f0f6620f420083ff071a1bbc59b8cf706423d6a826d0af0f721eec38385d915ea17b43e68ad710f22b127f3c2ad0dd613a42498391015e14cc7f3871d2112106a24fcadd093e31c254dc2ad0bca02bc89a93d70e3a09ac9c64213a822150c3058a93210a4a7c35f84b1233a0a24109919703aa01348bb42158bca5232039c5e5055a129ca3e8dc7015e) (q (ReplayFast.packedGroup 6 0x10520bbc627086a50ca07fc155027101ce02082df16de0e4416f804116de03fc396807302ee2e3c8578b950c4e33b45bb85db0d8a08645ce837f07962d9c5758aaf04ce50243668b970ece21e210cc04100e633b45bb90af172a05dc5c7853b0f3e0b7c5b780ff0e5a1d341c78b2f04322d9c15c8a9a84330f1c824417780e60b7c0208d4716dd01ce16f804116de03fc1cf872d173605dc1e483cb15d62d9c557826700e62e3c2ee816912960dd4597821916ee1b1c24d93f511ee1b5c15684e9044222ec28d8fb1097e51cc5ca421993a6274435e4073808203fc16f8b6f02ee0f245b38aeb04ce2e6c1cf872d00e62ddc8a986c704322cbc1ba82b920a908660208b770dae521c5c5859b0a720b7c5b780ff07962abc57589d30e5a0ab4375866d1a062e541788d270e2e419a039c04102ee03fc16f8b6f0ede1b5c1e583c900e505de28e8041843205dc1c4804084cb02d47a6404180820b7c07f821904ca0f345608177215e2fdc15f8bf507062f9467983f087070b7c02082bf17ea05dc8578bf701fe086413283cd15821cb42fb838317b632f4a0187751b710fc65f9859b0be632f4a594383843244bc0bb426582ee08641c4804105be05dc10c8bff07062cfc15f8bf50a761e7439690af0f762fdc2ec862723e2241c468826529650afe02082df02ee196c10c417784320e140bb4269864241a20bbc2df00822ff410c80ff073e0afc5ff83cd15822bf41348bdb07e22fd424f8bf302ee17cc68d88dc87e3010416f82bf17fe2ff41348bdb0bc2010416f86d7290e2fcc29c821901fe2bf41e68ac1142628447ad940117ca17b436980b50932423447088dd0442230c469826509f213d45fb84530a3648045fc426980820b7c10c80ff057e2ffc57e83cd15822ff41cf83f117ea127c5f9817711ba4474a208be504da09a224fc6d719e62bbc3b48be50bda510436980b511ee335c43388c322ba146c7a686ef0dd21134150866d053a1e6410e866b17f10fc602082df0432284c508921c857f0104896421984320e7415f421980820b7c15f90af17ee189c10c8baf05761e843a9872d19da2f6c1f88bf50a7624f444f88f5120e248469985ed1b962fe21f8cd65057f0fc416f804117fa08645d787a1142628443a980ff073e1cb457e82670a7a2fd429d85dd21ca0dd459f82bf17ee10fc7528bdb0d8e126c36b8679093e2fe215fc2df00822ff429d8baf043203fc57e826705761e843a9839f0e5a189c361870527ca24b4442891328920afc5f28bf90c321d9c642453d975e0aec3d090310c222fcc6e58f5b0a722fe45c68be487e301041e780fe843301041e880fe8247099c82a40b18c62366a020c04120e202c2020c0b106fa03fc1e383c90ea60e7c39680410b6a1e7c29d8f57043232642ee91c9204a17ac61286c70936048c646862f07e21b54a3f8ebb21d631da1f8d1c916462a143d48c93046e08941f886d9093e098c1b586c1059212aa24fc6cd044a18a472591fb0542168c37e43f1a92e18848114123984a2c8c56f85b5086a0fc4649812318e617cc6c643f18b7a242469941238daa1dac0918651292e1884992905c86231b649be42738daa51fc33c876b21d60f52134c7a906d61c849c242658e5a47f210cc0ff016201041e387530fa62c8456e94b5204a308a0bbc7530b3617cc72b41238ed60fc2020c0b106fa03fc1e383c90ea60e7c396876f1eae4e7c02091c902462a1464c8c2515be2c8c6d6879b0d8e0864646827316b60c8415b81770b5231cc29c859b1a1505de1e48b23078e2b7c6128a87150647241a4839f210a311405a8ef7192608dc31482250d5a4ee4131826904ca14fc29e87e3055a0a2441a919702ee3cb2139c62f184a2a143d4839f058235643a382630d6a09cc2e4872506221db4a3f90eb0cd10c46842876b188a39ac6494219993230943cd8b230ea603fc1cf872d0ede189c31b8435279a2d6c3a48321056e26bc649821918e614e42cd91f111a2383a10cc6d50c622a143d48d9b06c625542e586c0824702c41be80ff07924e7c8e480411eae0f1c3a9872d0ede1e743e98a7d164236b410c8c8b279a2d6415b81230b52127c63888dd0a72166c733893a82471f4c5ac82b7210a480c77b8122843329f43d4875301fe0e7c10c8d5906d62d6415a872112aa0c844d785cb19221b5436042198da22b7453e879d0ea6098c13985ed2142259c4b288df27a2127a020c37d078e0f2425385e500824dc4204886080831ea425385e5008225049b88193228614ac056868a842b007481b40b18ea603fc39680b1072a33b410a821906220f2c82643118432085415d87a101620e5467690af0ea603fc1cf872d0ede1ee43dd838f0e0e1c342ec83d903e20c446468c1d16a62c6c53585710642099c3688c3d0db20ab44d684e90dd6106c28d84930cda098499992ef21be063404e863f0d2e24a42f685f1240e31aa31fc53b0ea61cb49f293b9129208743be866b0b362eaa188c53b05761e843a980ff073e1cb43b7862727ca227c43e8965120e23441888321062e04848fe8c25160e1b4415687c3083617b42f8927318290c46a578b5a8433085415d80b10ea608643d0839519da1cb46a394b118322c6431386c504ce0ab48448fb10e9e241c67994751871086610a82bb0f4202c41ca8ced0ea603fc1cf872d0ede) (ReplayFast.packedGroup 6 0x1d1e057834b91f619a47b786c30e821c9c62e8bfb1842178421a8b09055a0d2c11887b50cda256c11088bb135e081c38e9393013a35ac376434b96123dbc3a08c5d184217845398a770f3619a43a28727069631f42f5849b0e8e2b6c2fc89211bb623dc3528b728e8f1d1c3a088fb17f60ab43348f6f0f36317461085e116121dc462086d92842126c21a86c30c4e0b34393870f033225f40f88bcd163e3ffc111868921d2235c81b477189361b3ca528b7311ed0d2e5848f6f0e82317461085e111f62fec3b8879b0cd2189c393870f0e1a38bc5e68ab715b6443c1098c4118de1b3c24c87570a720e0c5b9834b12592ade3a0870f1c5e2f3447d8bfb184231743b886691ede1e6c3938627156e241c5cc87591d8e0aec620889f0a7230a68428c6e96131d0447d838d17f52ade156838b1f612a9e156900520451dc63a08c5d12ca1fac3348f6f0d861c9c38687710f6a42242f08aa718f91dc63a088fb17f60e3453a8a790cd23dbc36187450e4e1ecc3b8883d18fa31744b388d512d222ec2f5940718411dc63a088fb17f60e3462e8969044219a4393919b0ee2308247dc5210e821d145b8452191f6148484586d70cd23dbc361879b0c4e1d04393870d290e31745cc8c6f163e0aec3af85390da6099c8fd8499154f381461048fb91f61d0463e452191f61d043868c7d0a42310247dd08b11f62c243a08f6f211219a4361879b0c4e1c9c1b987b512b62dec58f48fb8e821c1c47d8e3917f523ee3a08c5d17f62c2424e87411ede19a4361879b0c4e1c1c2a6904915ea17b483988f711f62adc5bd8aa691f7127483988fb22c239ca5bdc26728912c26584874115b62dec3838ef696f71d046204b0996121d046798c4096133d24845853b0e8241fc0cc8f6f211216d433486c30e4e1c1c0b485c111ee1fc4110915d12ba1ed41b7837315ea18745fd86690e0e2bd436b87410e4e13a4a5c82ad0a021bac6ef8fb10cda19445bd8b090f3230a2845c741279a2f32844c5dd18b941fe2f98c6ea0d30f8c2ee8d14a0a7505c2e3504da2da50ea824c3c90a9913d6289937b10c10a6e36286d10f3a189c05a849928ea18044008341120e459c431894909ea4f7414d50378a7610d42ed855aa0474e4c37748f991f2402280bc79d0d9e1264493889512d2405c1aa4ddb8936176c29d86c5086a1e743138dd9124232f447b88f5044222ec49388d51292131425f86c90ab6091c23f80d9029a376a806c43523ea26ba384c79d05761c2487f4e7387922f3458f8e731731390636f8c850f962c7c2f683c9179a39045cc4ff5a0ce31f27f3c5e50c393dbe3a2874119293d263a08c5c9e5b17cc67242318bc2252411887b49def18646424ef18a7650da334c7410e8e19a46444e7382d2248a290c60d0a4119a6039874718b113de8b384f68a4312b42eb4461a07619a42908460918723dc4618f4c9cd70a848864e39879615321bcc3c906f238e2733c57d0b51386639f8e189caf0ab4710c6870de1386636b87611a79376e92786749bb324848fc89ae9b7317948434d9b890e119a6c6c391055a44d26bdc2ad0511359619183169a7b1a1c98989e10c961ba48b2878e9a6707d40fb840723ba1e3a693c4932631347e30890d899d31cf46744d1b8c32327a688c3cb0061342e39e904a99af0adc39d893a99730f2c96a4c7b82ca021c24384910a2131de30b8aee98db094410090ee89cb08ec2724829905221648d44bf1811602da5d5c0e526f61b640634b8d827604d43b291d096e3524c64a87d5192d2d1639e87b6963b057c176833c822b053407d8114961f252421a91f49537128c29584d8950711cc9174a7f8a8217bc66246258c4a4a7253dc49b124d297e1ba8373168929761558b1c8b3708ec2cd4a5b8f4e433a4f7c0d3274927b6048935293cb034497143838eae0e0a4e8c5e51c2526be39b907e92fb0f1c80749498e6e32e24a3c04b237507fe0ff92f08a2f0c6c28b432f865e0bd2020c0410a7e31824a0c2bb13da2092497c26722022092494c3cb0c222c9a22fc6790ed61b5481d86eb0dd21994159845f0a69242624885348d2f14ec2ee89ef0f6a1a5c34d893d11ea41ca470c53b0bba0d72469c2ad11a52376295850e85eb096c17a48db8dae13a2469d1350d6a396a41ec38d107908661c681f50431084e1c681f1055a084a432c07f1c3116f611288650b7921a68b3886890f30f2c9dd45e38ed20f2c2f1435d876a0d72412c2bb104920d607c912a8fff099c1aa44618ed611823e6c5e702e91eee1b882dc8edb108c222474d8db2144a3a4c6d91e911cb6363944a8e0b189c36286888dfb0ab4837468b8d66137a344c7a10da2099c49346698c2a481a32dc52d0d02021a29fc7d30a7e010462f45719a3e1f0a198c3f10bea426210cc331043114fe3eb853f0ae240342b890af0ea61dbc676804118222d2c62c83210e5e1eec6a386270bb23154636849b148228f422083b70f7e0aec3d0834907b22c4c0cc86d104ce088c2ddc09323f616ec3e1463f905a04a208ace21022915c62b880410b471f4c62f459b83f646441084571872a1f5c29fc04117d514f6a41896488c311842cb451d8bf62fc224fc6d913c90fc636785f50f850e0e36785fb0f850bc636882f086ff1acc375427584ea1b02178c6cf161d0b7e875841a857f0ab420d421987b2)))) (q (q (ReplayFast.packedGroup 6 0x29d453c843f19121cc418a8bcd17f60dcc34c84c493a30c0c1cb87b9192a29d453c843f19121cc418a8bcd0772099c41e8bfb06e6252c62e483d94f229d441e469994ea29e421f8e09192a422463e8dd513a2122c22384271c09131653a8a79087e32243618315179a130e3da895321362c7c4128b9882130e5c62e87331106236425a86c70bc21ed47498953107240f4992903f0212027426286991882421c63e853b09851a6618a8bcd098f376c58f44c58212027439985e11106236463785390987509c2ad41098bc21b1c399888311b222f483c84c518fa125c24c8c41210e31bc29c8e0f0ab6158c2b4810d20863f0430781090321130644188bd062a2f3404e85d9031613042178435191238745ab873b09860dd434c44c3862a2f3444188bd013a1764260842f1c3a2d5c15c818b0d32176444188bd062a2f3436384c30e061aac82a44c1898e1a6c26049318c6218bc34947278cca31f439a8315179a0dd415c8a7914ea0e444698c210d8e1c9c49890548e4f0e4453a8a790cca31f446987268ccb2e6458f82ad0e6a0c545e68375202622548b0915d12be25b43328ea70f6a177c6104641862a2f341ba8735202622548ae9161173219944af87b504420e4415686d709d21bac249866d0f32323c3b3906f19121904103871d015e308492085df1fe919963638c21055a363435a86650dd63b9c6474ea78eb20fc44308c408e4f1c9c6104e9b94f229d42178e1d191210d461080af09be504c88b4839885e10d470e8c8886030c545e6837317f60dbc15f42e385c60e6464a42e3992e0b14161831514f21f545fd838b055a4fac1ec8413082e0b8c9b881810e39084e180860b0f5629e453a8ed91842317454986c70e661adc3da895321363a6c5ab8303223620e43b48b7104262fea74dc315179a1c0c735d013163d199636186649cb71ccc62e48839cb632544418bfb112e0c545e6839916ae4b4c58f4e5b91062fec18a8bcd112e0dcc72d91551731396e18a8bcd1263099c58f49238bbe1ed248ccc890c5241bc64748839232225c18a8bcd0f4229e453a8b1f04ce2e6449182ad1106325c36b86eb0cda1e64647876720de38e46448adb02d231f47fa8c411cb61b4c4008c2091070c545e68b1f17320ecc44b82bb104a0dbc4b586d10eb21f0c2f6888318fa1e9c7358c6f070617fc6208adb0db212b4a5c910f0e2a1c7c49886c10c4e18a41358c891d76323a735c2ad210a150c2eb86bf0d6639aa441c6d112d60c545e68b9907661d643e185ed112e0aec156882506de099c4418a7914ea24fc1f885f115b6310463781f10db226b420d84e90dd60c6c925852d0cda0c5c0438e9b0242059ca5b8c8e98532b6c30085ff18523102735c4a7212d24c618a8bcd0f421c3429b904b1262395662e87331929200631386c50932200255bc39f29892a9e18a8bcd07422e62388c3b3104a0894388829893ef09841a149358a72317234cd0af1929193e3659108870f2c7c1df8b9886970d2c5cc431593ee322418a8c95070e42ba290c6d70d310c569e68b5717320adc5538adb0e6a27dc644826d14f229d41c285210c9e325c1e18759163e2adc64782251caa31f490e8e2f1b5a500461089350bb2172c2f686c710d6428436c896712ca0ab46208c490fd60a2405a83150f6a061c95182d71e2139569e68b57056e2a9c56d87350bf23b5429d8c5c956f14844fb86658dfa3222327d08f0a430e145cc87ab13ee32249e68b5704da2fec19f8377063a2adc36b85210ece19e41ea866515d2447c3274521963e2e6464782250a42402a553c7ab28d62d0c1e38ab693ef0e144fb8aa717f641c45b84aa7a13e2b6c72a8c7d173227dc64b87591cd6308436293cd16ae1ce431b826d14f229d48e4836b12aa1c8458f85ed214225a411082ad083e2a9c9e38289252a490272acb9913ee325c3ac8e6b18422c7ca5a8c5c93ef423c4fb9071192927de58f826d17322feca358adb279a2d5c18e833f0c6e1ea453c8a7506ee395436b86c123920dac88382c9015612ac4fb940f188139ce2f691ff20fd39ae31b80af220d2ade5b88bfa91bb17647e28c5c90731e9ca174745877a18043e147278bc23172381cb1f07662e62334c303007e00f417d45bd89462372290d0d70469139602384e486831e8441c4303860601cc1a043798dae1ba21a0c341156e1d121a0c3410cd21d14361879b06f2148418186270e4e1c1c71c854d15ea0e7c2f68b850ea62f045688b1305761c0ca118c310a8233cc62643419cd631546188b130a421b5c1bc8bc10cd21d14361879b0606189c386870704ce1b4c3ec8beb1c72153456887c9073e2e1405a85ed0b7a316c7028c1109321ab41a0821d11823b343354e6b8a421c1c8338c54907317dc381c169093a2dec44a88f70e063f6a3a2c74518bd1c0e38185c6837705a424e81bb1072447484085c70e06329a1bcc74518be0c0c1bc894e956f2adc5f5437986f21482328c6d50ca1230e05a94150bee230a6edc7a11d4d35ae26c818b09b52d8e374938b0dd514862908303161301cc6304ab78fb20c0a4bec3bb07822d8a47dc21d1cd51dc65e0853f17091d0636c850e8a430c0c039874518be1f4c18144618c2a1182181c5210e820c0c64b47478bee41a21a5c3c1163d0c0e3a0834b11f62fec1c582ad14ea29e43a383030511) (q (ReplayFast.packedGroup 6 0x31742ec809315b60e1c18a8bcd04323104171831706ea0c045ab43178d8e1ccc18a8bcd0f6a07a4263895286031b1c44188bd062a2f341b98bfb10724de428d88da85c7310424c85390d8e1ccc0848c7d062a2f343d0888311b2325c1c186cf12d225943f587b506de0dd45ab82e316e63eac64442198192317429c85d901262b6c1c38315179a0c0464b821916ae0ae44ca42198db20d3c5fd8c9704263174399809315b60c545e68a7914ea2e6410c82bb1daa323c15684e9135a196c375430182123d6c63e4213821231f40498adb0426325c1808c6f0bfa3d6c62043018bda084c8ff8c968427042463e8093185106f63aa87c28193024c56d8387021231f4441883b062a2f3453c8a750602129c2568c211882084c5ab8b1f096212cc8ad83970d8e12b43d08267016a032418b86ad043a08149ec93cb005e17b42e681df0236042c09081bc862f345c3d98cfc8427042463e83010d66024c56d83870426521c637838f17f62e6418a8bcd05720e1c092875f063a0c5c43e90811cd50e3e1098641163d0c060498adb070e042463e888311c629e453a85d30baa17b429b854b0a8631bc5cc813d024a1d7c2b9830116ae084c7ad8c4108a6323c36d8bb28603042463e8c5d0a92152c2628397281a308474d8d4f0bc23f22109cc97069e1c9c5fd40938126395426180928163179c3db4093821231f41098b570126528464a409388c2325c0848c7d0162182c63787570c1e31043678199062a2f343d08a7714e60d3c5fd8b1f03e20eec1c18b9912ca0aec84087ff06021ec418d82ad0126189c48c40b1963e2e642308c97062a2f341db810918fa3b646108a7514f2084c5ab911b06061e9c133838f191e02c463784c1188212641c1896912ca1c148408c8921fe0dbc8578c95069e1bf45fd44c188c2325c3ac8315179a0edc15d821316ae042463e8a7914ea4f1488786dd0bb2179c29b854b0a92317464a8a25069e0dbc5fd82ad09d2479428d84c0871f325c3688759062a2f341db82bb021231f476c8c210f42089429e8c6f071e31049e2910f0bb2179c29b8c95144a4fe41a7831b17f607c4180453d844a0c545e682670eb20edc0848c7d0f9a2a4c8428c95092e310436387ee88c3042463e8315179a18447ad8dcb1732310458f8c8f05761b4c3ae8225071e10568188c6e871f0c545e687a108a624d48a84213821231f418a8bcd04262fec1b8838f192e18443818dcb17322c7c647831d07271d744a0438f821231f43df834f0533449464a421398ba042463e8d47192a084c1c882988427042463e8315179a0dd41098c6f0bb21c0ca238b988533042463e8d47192a0c545e68375042631bc29c81f105720b349e2819118820a642a5811f02be10541cf83cb192e1d5c29e83828533042463e8315179a0dd41098c6f057238142e88c210e0618442f090a7192d042644188d9117a042464a829918ba0e3c5ab873b07262b6c2308395217a07c48578c2119121b1477844618532042464a85d929590e4e14c8109192a317444187f1062a2f34a3b85c4869714ec6e1429998ba042464a839d0b760d2c64b85f5188217e456d839318de042464a8299191e118438687b885332c7c1a58c970d9218a418a8bcd17f619945cc82bb0a760e9c3d08267044a1a6449d93f90e12218c1f582988d33042464a8737215e3222332c34b192e1d645cc45bb98ba042464a88830fe22484a458c2087270d2c64b8109192a220c3f885f1073a31744908ced18410d2e0848c950b760c545e687a111061fc41cc8b5705720e4c353849d18820d2c62e8b1f17f614ec9698893127a1d2c77b8c8515b617b40b488dd22150e4e44187f1062a2f341c98c410d3231bc18286648d33042464a88830fe229fc2e3c5d922150e4e18a8bcd021232541cc8b57057216ec3d08cf318de15041a58bfb154e0e4c56d86191dee2e646e5874b063a323c9fc8b1e872731bc2a088830fe20c545e6816920fe171a1a5ccf318de15040848c9507320e4c82594ad06961c1c2ec8e4115b5199656d943b18b9171685e8c208b77042464a84c387322d5c39d8c5c86a3029c26f4109a1120d4456d810917f60d3c18a8bcd06e61c0c1828c6f1732511c62e4351862a2f340848bfb02d20d3c44187f11ce6514c62e434f8f562dc2084c315179a04245ab834f15b62c7c1dc86650c82325a1a7c10916ae0e440f8834b192e19941cf941886970f2c61a42238dfe171a0f4c6ff0de61be43808a2482130f6c3d585b5062a2f3453b8a7302121a64610849b0d8e177c2618c970f5a0d2c111816b02d205b41a8834f15b62e640f88301163e0c6c2dd85eb03d116ee368875902d21e842dd422391061fc418a8bcd0b8a1bfc1118b1e821316d441e810918411a6618a8bcd06e60dd45fd883d16ad130e18a8bcd09860dcc4e88bfa8987177c24d88830fe20c545e684c315b605a434c44c38bbe1b1c18a8bcd1cb61ed42618953156e31bc65c8879163e310464786291bb52ade2a08ab689871b1c18a8bcd17f60dcc2ef84c2956f220c3f88315179a29fc6208ab721da2e62084c4b50f5617ac08449d193a22b6c2ef88830fe2383c6208a7f0bc631ba707c3cb2989274644187f1062a2f34a3b8c5c8d333cb42e18c6f0bda17dc3b48c851881131641e84c518fa274458f44c58bca0c0c1cb87b9192a) (ReplayFast.packedGroup 6 0x3bc11f86af0d6e01e42498489092a3ae475a8ebd1e92331c43b80d31a0a025406080c5038e143a43bc0470ff24d9c43b885d18dd3d2602391bd200a21549b3887718df114c115432b84be03bc385832b1261222e12f80ef0e261c2c23689310f221b9c0b28eb908e23ad4028832b98de4772194c0ef047e0c6c023803f04fa095c13f90fd1ede39f466382cd02ba00cc194888b1ffe0fbc7a49005065611b404382ad1395401606c80cd1d723414025865c9e9300cc11f831b008e1c4c3858ec90f1e19547a48eb5010e11b4242913f01b23ae27ffc0ef06361c4c318870b07de3ffc3c78679055a286a7ffc63117493fd62388eb49fb73bc41964fb1819e03546828cc70396025406580c09f5711b465c84751ee3238c75a4f6f8e421c2c13e82f921f93bc6778876f15b612543bc8ebc9e9318c4038805113b62b6c75a8f2d8caa3b22788c17f1cf93bc63bb8ec89dcf2b6c1538e3a9d9b05240884eab8c6218d411b4e5588563ad2720c7d115cf1f0417143ad875a2b9a6e9c6310c6a0a5411b8e149abb033c06d8cf492831abc4a088390dd5322664487d717ed308612a870895e319bc0494ab99d56066c0ce8ce2931b35840808d2c85c72ae41568c2105c62ae45ce898d1aba18c431a82371d9a496435c8af09abb395455c4af7876a0efc57b4af187220a1255ccab9173a30841cf86b90e423572171cb9d18420e7c35c872105c62bc46aec3b307520db45da4af185c62ae6610839f15e10b8e3188635046e1ae4610839f1ba62e747208307061235741568b231c062e74610839f131a0ecc1df829315720b8c6784e418d7230841cf8dd30c6218d411b898d173a381c7208b229d9b39d41838e2a9d971c4c385878f0f22058433c4ebb8d5e1bbc07891dc984330845ce4e659cca36ea755cd57035a33aa753c67911093a6e06780b71ce7301c41f81e2984330845914e6b9aba362432a8d729ccb49246d94c218c6218d411b8e651cd60f447088225184139ae3908e2e9ccb39941be8a749ccb2f4472a82bb0c6239941b787ff112a45743cc8c929ccb26341a482ad0836104c72dc1f107b13956357866d1c3939061d98bcb044a2bda5ccc75d0d9a0ecc9ef498d973226343578e1d855a1baa6e1c083010a0d126bfc083010a0cf2695cd2b1aa1343e390870b0736343c7044d179a2e3b2a676cced1b99345e77486551c35343e0be82fc99db36cc32a8de4997311ec2408ebc992f18c431a8d7e992b119475a4c8f9d6a18f46fb4c8594d22da25e6ccc719a2154c654498d97321abc375825d131a0e646478bcd1909323e5cc87130e161e343934c8597321abc37587130dd246ac079917b00321c9a4c6c7130e16263419f4c7da4ae3492637c7b903061eda62ec8831bc931061f983f51b6d08c639b8230907b20f47224c359a5a49fc6c94c2982b24c046b14bfb838a43725e6ca23137a2a8a5ccc6310c6a09841198b99179a1c843188c9316462e741128e110766403c5e84bcd973218c431a826104662fea5bacbb507662dd2578c6b90e422bc458283a106da2bda5ccc66d179a2e6435c8333080a0ffc92c8284984318c46494bcd87a21ae43188d5917992fee5ff8c9316462e741d49242979b2ffc5ad8c93164620145ce4b998c6218bc13087090d26020c1a28b738d5e13a25b8c49515b52d5e35786eb0dde48e458fc2610e112b6e12f8930956f1abc3744aa79bf232cc25c8df494ef331c25d8eb884631b0c1184a758e421ae41b54a739aa6339c0d18d8a93ff0c9493649d1892a24c24cac25114cd26260ab87ee928318c431a82b1046524e66f88e5905b234ea49ac6af0ddd246e389870b0f210e2e1c5841a9233381c32a8e5e888b134c2224913807e095c8c448e38c6218cc2bf846691bb379c31e8e14910b1abc3754883a4d236ba43cc037048a2a3a1a8c6b706a10b7615c837505b9218e15c889e907b34b42a98e3a90771c2c0bf81810f7920e612a8a668fe71c4c38f87210e321c2c0e08a488fdf07040fc47eb9bfa18f476046259b92331c6ce80d5029218923e6c4e3018d1eb638587930ed3497404947439612024a393cb7117fd1c4689680928e13124c49847038d6a1baa380c0d50dfb05240f145a380e6168a36ec07317d51ab6248917c8d4b01cc04946998faa317a33cc68f0d22021a332d0611ee213ac82f465b8ed2150c2a5434f895a0d3a327c6d900a2012c25191448c831b6c3b394428bfb1b6427e86e88b8b19f4a2745bb807e2622231c487245a15fc01584628ae7094c877454b809a01442cb453d8e2e4382263cd0f017113163ec80928987022ca1f44c1861a08aa230c1011d55117e028935888331b4c15d83a10ebe089410c8913123642043f98885104a4444886429d93fe086214bc29d0d4a0a5a20ac2b70e760c749dc438f8d9a1c421c3c3b51cc90d3e36f8518862f19e43a14315890a119a180c2b90e6a4152171c1bf08310a6e3ab85ff0f850a66092919484331d6c327421386061e9c35b84b328b904263d3945f0bad032618187a70a8618243b494612051024e0848c7d0532042463e821918de421410c8c6f0426042463e80c918ba17940498adb18820b8c64b834f17f630843638b1f0d9e308424c8387062a2f343d082670536322422f8c8f0c5241dc49c42e3821231f420a8219821231f406485e51842))) (q (ReplayFast.packedGroup 6 0x37240a48d9d006a036c3fd8811086e34149cb82910c4b325c70a4437806a37240a480db1b3a00ec03f810d0e3e1c8431a863300960254017810b24aa3b140d083fd1cdd02ee271852680ff24d403f8d050176331c0458011109a325c70a80b3164a027a05dc28104fe37d464b8e150022213405d43e781f63b3203fc011109a325c70a80b31036012c21b8df507ce37240a4807f0076025488a80f7050239f4228c2db022101fe01a8c971c2a004442680b3086e37d411d807f008e0f9c312443780222c9413f8cc7253636721f3c011109a325c70a8df5054a02ec6638011109a325c70a80b3164a060c6ce8ec114ee4c7a152c17f01774aa473e40b39d72037c06c80dd1c76331c6e4817f04fe39f49548df480ff11b41524011992e209c08680351c2a011c05d8d71028210dc1b287f700223ae406c8451198d00460088e15017635c40a08437006a011c41383650fee032c07c807f07ce331c06b80d5019a38ec6e48d0504ba058c208804b27da35048ed407f8196209c4578491090a124c75e8eb51d924b442b48655033202cc22d87cd1a09004670a80bb1ae2050421b8035008e209c1b287f70196043403f8cc708a2004475c44518e42037c06e8e3b1b92097413f817f02c61044862401180fe331c41380bb06ca35c470a8857115e0f9c248848509263af475a8ec90ad2470c32a801108b10f9e01d8e15017635c40a08437006a011c41383650fee03e408687130e3e1c8438c86310e160f9c75e926108563ad48cc92d106263a745788e3b01a234140258095251d0f9e70a80bb1ae2050421b8035008e209c1b287f7123e1c4c39087190c621c2c0b382a71d920f9c2ae842b1d6a19542d8876f0ce90f9e0b380f902821bdc095819906263a7457883e71c750d966b886310c6611b4152822d054e3b2423a8eb508ca119c28085050aba3b1468281b90ded0a9e130878b0e1108b623687130e421c64318870b054e3af203fce15017635c40a08437008e00d438987210e3218c4385807f045a020c0b381631d7a372406a87f7054a0a9e23992611ca901fe407807f01961fdc15280e701e234146e481a317e10a96317863106ca3ae2116ce15017635c40a0843701f2011c4138035045a38ec15382a51d390a9e1538d0501ae1fdc23688270e261c8438c86310e163d24094855d174210ac7628eb503a211c4228844f1d72141c56542a781ae203c5f881b71e923a72116c0bb1ae2203c1168d05019a2fc40db8af11d3908b605d8d7101f2050441382a71d3a2bc4116812903a22e8476242a79c2a02ec6b88827054b0c4c95781af1b3908b612e8405067a4f341e740bb901e05641168e9d054e0a9471d80bb10da331c43b8d0503960304011813490db203c1168e9d054e0a9471d886d08da01e405d825d02b2101419e93ed009a38540238857006a09fc6fa81fb047608a433c8ec90caa3ad424384851d7a3ae40a68fff0fed21de407822d1d3a0a9c1528e3b10da11b40ac840527da38540238035019a2fc40cc813b0b4a3af40a6902890db02ec12e8159009a30a404381990382072c01d8dc91a0a331c7d88bf0817718c4319807f01ca03cc0758d051d72331c05d84e309d632521f3c0db18de3722152c22d1d3a0a9406580d701b603446638dc91a0a02540e080c0854b385411e82a710da0a92153c22d1d3a056470a8047006a18bc31882a71c7608f41488d05039604d401180c100fe032c07180e71b923ae40a487f706cb11f47008ebd0f164bba153c22d1d3a09742028933059a0a9c80287130d5e1f22153c3d7033221dc6e48d9d1f624892116c1591c2a1ae4390839f045a374c1478d051c760a9c1f382e307820f141dd903108160d943e08aad039a3b12818c25d073e0cf46f1897c87cf1c4c35787ca854f0e7c1ed83a9075e4fb40188b9c845b3854436822d1c7608f48188eb901be0f9c15350319c2a08b471d823d0d5e0e7c43687130f960f9c17187c11d8a4ea468280d1054d402e0df81f8845b0e7c38986af045a1f2c171422d873e385442b88410d721c8431886330f823b1480284110816372473e8365029210dc80586e722ea08b4764500b9d7203748dc500584ba056470a8047123e00d419e8345200a3ae47ff900b1d7a053423e9029886e1fda805c76f249a1e2c75a8ec91c0219541208674a00b056412e83450e261b9c8d580f313fa4c042be8138845b3ad432a822d076e2f2a7ffc7210e16037406c8dc9198e09fc8614ff581ba079221bc05d047608f41208df51c763b2413e84369e9306646378dc91de3066c6ce4c6f880e07e25d0c55d0c6218cc2b3856d1d7a366c75a4af1833210145788d0501ca36740cd90dd1b912bc60cc81a321f23722445c04704821fda21bc10d04ba239c4208e7d0e4246e46e48163082203bc19e90c527a64fb42dd888b0ede1e2c75a8ebd086e3b142d0855d0ad235c44ebc1c30275222e12c86af11163b2437392531d7216ec7fa488b99724a2c23a80f308be3ad2194c0ef06520c341838d711d3a1fbe0ab87ee86533bc41944877838206fc74e8dd31a090ca618d87130e160ca43c788768fdf10243f748779d9218bc3188ba50caf2bc45d0432984be1c4c3858329010601d4036865712610ca635786b706520cac373804b00a23ae4682851313ae3ad2194c31b11160ca46fa81fb251a) (q (ReplayFast.packedGroup 6 0x8cc9194509a1e2324204dc09b002234fc0b087b68137004469f809b026e35c41198a690a111ede0088d3f013604dc6b8823314d2004469f809b026e35c41198ec10d6e1c2c2d5849109b21edc5b44509802234fc04d81371ae208cc76086b70e1614246e4882182f205ec43b4509802234fc04d81371ae208cc75e8ec1050618c47788ad115aa2b4c2ed8569158a142475a4233802208cc69f432d802234fc534823382fa36746e48ef110d9026e14180111a7e00f435b871f0d721c2c119804d0202073488a809b014e061c0c28ec10baa21ba119c0111a7e18c431a86331ae2367419680830102057c0b084671cba3af475a82330ad238541868b8a865b20840088d3f0d6e1c2c196817d02f205ec760887789be21be3de8b68865b20840cc8283002234fc35b86b90e421c2c6e4886d1d8221bc0c28e7d06d61ef443b832d265d1f360258ede865b4b340a18283002234fc31893b51d6a079498d88430ad2222475e87cd0ede08b472e9287192e1e2c94686b1233e3b22116c1430c620c341f6822d1c2a0cb486082d51be921de0088d3f007a18c406e80db019e3ae471d8d05276a012c0e885071d6a197474e8b331d920d3470a8655179521be6e4927d198d21b60a180fd002234fc0c481871cfa331c04680d5253a201c4018b25109e20c4420816f03c60dc41f68eab1cba385494390bb1be920860cc80111a7e16d46ce8a6901fa05f40c38dc9198e035488c481389224a623e6c16126090d9608091148507350435b828306ca137c760871f0b9e2da21b2cec505063b046ce85b90d6e1c7c2e780111a7e1c2c0c28e7d0f7a1ecc63f432982860792141cec5002234fc1418ebd02fa061c6ce8dc9198e06840a8927a862b18c4319831485070ca476280111a7e1c4c38f849102c216ac2a58283002234fc0c38cc702c212442d5855d1b3a16cc01e81a101aa4c6c6b88101153a286435683351cba053c93d43299d8a3ae41948dc901ba36741b28d7117424c6a1b2c7210e161c4c38f8109002234fc01e86b7009a040488a8365012a136c3c9cd410bd50d960088d3f020200f4026818714310ca6008817d1a7d0a0e0be8dc881772c9494d40b38b3a01cc2d040118166004472e810d0492091471d8f6f1be902ce1948eb9002239740a580bb1ae203e43c98cc70506044440f836510a202ca141c0111cba0b6416b8df5050639f23c9c0bb1ae203e402283291d72004472e814b021a00d406c836502220b3416c8df51ede496471d8e0107f20aa21b2c0f9008a3ae40088e5d029600d431886331032207c474913f08da38042388eb508ce1574095830d1072385205dc3291d721e4c05d881f06ca004472e814b006a18bc4098e3b0f9a37d46ce80fb02220b3416b82ff24b239f470a8ec90506222c6638b25086d1f3605d881f00221f3472e4813802239740868f6f1bea1f369678d9c8f27032c06980d901ba34146638dc90ceb02548e640bb86523ae442880bb0167037c0598e3b132a385205dc3291d720d940088e5d029600d4389870b227e012475a80bb090e122475e8ec90f2618963bd8092817700d41948eb906ca004472e814b227e012475a88cd0c6218cc05d846486cb11b423e84711ee23af2194c0111cba052c08680350e4218c4385822d1b3a03ec19482cd05f604447b78819103e208471d8c0710de22341b28d050086034489f846d07f20cb43b790c11c2a27941488d711dce3eac764436580220434390870b06520bec7b78e3b1cba0fe40738d9d01f6004472e814b06520b340888821111a0434390870b05f60be41168631238e430470a92ab061a3a746b883651b92100c4c443659b3a03ec0088e5d06520b3408687210e160bec0a58111103621047b78a3b1c750ca66ce80fb002239740a583650222206c42083291b92189471d83f701b6078c0d0819b033a3b146b893a91a0918961948dc9002239741fd80111b3a03ec72e814b06ca0444410888d045a3f6a194c0111cba052c31886350c4a0ca491b8e148c4b367407d80111cba052c1b28111103e202471d8625086e331a312c6250d7205fc14246259b3a03ec0088e5d02960d940888821111a207c404822d021a3dbc92c8e3b1d9210dc66382831cfa0fac3bb832c86cb36740088e5d045a052c08680350e261c7c39087190c5e18c431a86330e160b6416b8df51cfa00fc7b7821b24b2243417f82831c7602147648e15198e035c023929b100e1fec8cf8fab1d6a49ac524422d849a09241b2400d9082213440d814b048a0b64088800d041901fe06d9398802308b40088b251b3a01fc66380fb10361894088422d80222c946ce807f198e10dc1168e3a8c4b016c94d443781ae4a6a116c22d1b920b3491e8df505b639f420682a582c63552116cd9d00fe331c0088b25253901fe6ce80fb0c4a01fc008881b054a37240a48111059a48f46fa822d086e090c12383659c761b9c764422d80fe18c4319846d00be08b41538ec91f5611d46b883651d6a20ac232881309c614149708d04845b03b401d8ebd197208b42398ec902b23ad413090c88c4b011c31242a5854a3c4407d80111036044416682db247a37d2152c16300fe03b401d8011109a05340a08ebd1ae212448688bb11c2a09641528df4886f367407d8011103637240a48111059a48f46fa82db1cfa10dc1408e3a886f) (ReplayFast.packedGroup 6 0x213445192cb08760b342a98a9d19bd2ac627180cf1a12004430186e71a4218f4389871f0c5e338c55884911a26164c2b48c6a9563033c67180110c061b9c690863d0c5e18c45588d1324c215a463a8655132a33c2558c0cf19c6004431e860300ba032c3178631132a33c496f8655116a2a3442e917b228233e20f3c05b00be079a471c0110c061b9c06780171a4209fc677863d0196014418a8485041a140455880cb019e180c00b80110dce348413f8cef0c7a0c54242820d0a022b9c4718d1300222bb42a9818719bd2bb63178c5895cf347402880110c5e34648438ab111c6339c68985b90a9e315a558cd1d0076077c389871f0c5e338c2c881a722f633e44ca8cf1061a07545584acf8a0a083222ac2db106908ce008842f191e195446e4017812a032c00b80c4841b18c43199374802f005c025803b012a445407b86030dce09fc06587130d5e138c2838505041a08cc6c487930fa22b9c75942338c0609fc04a801709c6141c28280cb0466265400887130d5e1ae439086311b22363c6a98d9f25be07ec3c98655116a1f441b68d991796217417183bb238508ce301827f0dce0254025803b222a03dc00b84e30a0e141410687210e161c4c38f8109132a032c22a82330f27072c060445580221c7c390862f0c62042c6ad8e6b030e18f45a08c828467180c13f86e7012a012c01d911501ee005c27185070a0a0834390870b0e261c7c08486af0d721f441b682e304661f047504233809600ec04a911501ee180c4ca827f00a608cc3e08e108467004420e86310caa4b7c5e588af046637c41dd83b715d908ce00880390c5e18c40fd863d0fc205b4641420d8e421c2c389871f0212180c4ca80530196004401c86b90c5e18c47138dff1b56361476b8efb03f646fc20e863d0caa4b7c5708c83115e072c3f0836d02da2f4a00bc0170332066c0d391130a0e36aa00bc603012a012c01d91150e3e1c84090810b030a09fc07b81870466265402d805f0196004406284e30a0e141400b8e271c2e10742b681e78f2604a200bc71f0e42048408580f70c06016c06581e724ce049c116830d002e0974738856d1cbd079e301805f00ba20b4413882b11d2214c41988b3107e2b3c22a8ed71bee3a0c2dc81fb03ce05cc1b8820c88ab004420e845525be15b43738efa959f00446d5930d1b3d263620e845490630f740f34233819636a40cd82330189089e11381268467048402d805f0022138c283850504663b4c094841d0f2720ac45984548c07036c06e871f0e4235746ce8e430096025401d91150f2604843018e49030e042a301c0db1aba367406e8e430f2620c4025803b012a445407b805b1b26263427185070a0a393471f85b90ada180c094498d9b3a35740659192906306640d391130a0e39323c9c04b0076025488a87130e3e1c84385898d1ac249546c981091c9a06843c991811032206c418884103ce310472485b9159e05cc0e58b83074238da620c1df0316310471947939ac21c8438587130e3e4954084804b0076025488a898d0022155472484d50f2530a6389870b18513856684924d1a39382607d819d21cd0fb673183ed1d111ac6728827f0d61380641f81e492df325c6b940a392de028a6fac26121e90d9602683649ba706749ab4dc987ee2a3a6cec0db01aa32da6bec151028635f26b9c049008e385a437c86f1da535c60a78e689a7f037495b4d0598b619bc62c4cc780e62d2a65cc6af0d6e465c06081d10a1d325677992b91db531be13090de98531e3c3bb8092974f1c4c38f804b22f207e40e381bf0b2d00460089251091618cc317932b156d2e8638986af08121f2a151c23d05220a8a599c3b705c52bc60a08834959734c44dc4aad861a471a53bc4e3292d28ee2718ba693cb33242798cd892e707243e5488d8382358a444c85d102921de2dc856d224d1fbe07881b3035a330c3f78caa90df3bac2b48d8090db1ecc6e044458ef2024a196c6af15b61bba141c62f0c66122c22242339dea3b4c2b68d80845b3bbc11685630ace35ca116cecf0ada35f204dd139013d00460088d3f0506026c2ae822d1d7a08cc2c38eb508e60cb40be81871b3a37246638151253a201c31fcc3b01650cb60088d3f046604040aa809b045a09047608a6910ed08ce04d822d0e261adc38f870b1ae2164c119832d1d8218fc3de8b6909b2418c930463f84663b040088d3f01360cb44108dc90aba061431f8d9c84831c4c38f804d00a2164a116c09b0aba0a0c318924d0afa3ad49318d71045a012c0278d051c2a21b46e481431de2033c4378ec908ea195412089730fd223a46ce80fd025121be116804f1c2a01bc038809b050615f46b8862f0c621a4c3c58e5d061a274a436c09b050615f46b882331d82004469f86b70e3e1ede2ea88208c7f331c06a931a845b026c141857d1ae20cb41198ec1002234fc0b0855d10ee03dc4108dc91de208b40a1863e845b004469f809b050615f46b882331d820cb44108dc902c221dc08d886d249a3ad435b8631111a1edc2848b6910de136426f8e5d092206142d98e7d0ede08b23dbc09b050615f43db8d7090431adc385882090ef00f488a811f06a238245b4486d81360a0c2be8d71065a08cc76086b70e1621b43de93d516d121be64b93331e5a3852436c0111a7e05ec0c28dc91b3a331c06a92cc8f6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114418a851708d51146008842f00a633240f38cd9249a2f3465484511955145e2858ccd01a63292228c55d01f2016c8c5881911d204a465680cb035a329428580c683cf32a40298cc91956005c657805b00be032c00887130e3e1c842f681e70aba16440b2848703f211442aa85b319aa060c72792b488a332a407c918b103223a409481b11959079e65480f9002210bc38987210e3218c4319870b265210ac66e8487179a33442b3851680a732ac389871f089a014c65480f908a217b42cb81e70ada32b40d88ad283cf15b42f68011083a113400b8caf0e261abc38f87210e1606640f389e5194a07143e8810914760b8a228c0531956005c6578cd908a232940e3852d199a037c65b8995196a167c6548cab002210bc390870b02c605947b78cbb179a32cc17d82d91659167e65480f9002e32bc02e80cb03f20f6c208840f1ede32ec6988aac8a5b336400b8caf08a232940e380cb262d145e628859e88a3014c6548011083a32ac02f80d301a2333465b86e719ba114428b8cd50a5a18f4659827d032914b60088555087622ac411918a8a2f005c65780d3199a034465b8ca900b6060c6568cc10fde20d416682db21fa32ca228c0d3199a005c657855d0ad233440f0c16507b9014e6558017195e0574029855d0ada15a466c8cd103c232940698ccd07bb12442d541e18aba005c657815d01961adc38f83dd038e33340be81f901be175465b8ba10c3d014e008841d195610bc35b805309b6333465680fd03c2336427381b103cd07860698ca501be32dc4ca8cb5002e32bc0ae8cab019600440e3817d19aa12dc0fc841119760c345bb4053802e32bc01e8011083a32ac02d805f00a632940688cb70dce337465680fd0fde04a4415882f116623bc22c8655196a013c1288a19267a02cc6684053802e32bc008841d089a32ac06587130e3e1c843858cad01fa014c0f384e303c233642cb810902fa004421786b709be335497c85b919a2153c62541e1802210bc38986b70e3e071c0be92c514d212442c9861c80a732b40cc81b1262e336200bc05f002203540678603002e4a2465286e7132a337465a8acf1992107432a8053195632b407e819b03c20f7422c91b324cd0f765678cc90aba15a466883658922478a0f0c01701aa014c655805f2512033c6528603132a32d43738cdd159e332432a8cad03360784008841d0096032c39086310e1632a4193856919a212448bd8f6f19760bec65982d9061a2cc2193d33b0ded0786008862f0c6200fc1938a8a80a7005c06a8603019e32944ca8cb525121b9c66e8acf1992195402580110e261c7c35c87210c5e18c46568053007a05540f08cc106d62f2c1a68cc303964c249d4858d19b21ab40d0825715c20c9e31e8cb283c3005c06a8603019e32944ca8cb525121b9c66e8acf19921954008862f0c6209f4659863d064e072c2008ae103c23002193ccad0e261abc35c87210c5e18c4193405381aa005c6568603019e32944ca8cb525121b9c66e8acf1992195406580110e261abc35c87210c5e18c4093827d196618f40298793064f330c1b6819f17962b840e687d116662e7a029c01701aa180c0678ca5132a32d465981fb00224a243738cdd0c7a32a407d8acf1992195420e805300be00e43178631004602241938cc3033e004c3f28ae1116e20dc0e692df08b205c42f78cd8864f00443738cdd196618f465487210c5e1c2c0e593a91ac6336465d82fb03420b64555412783be063200bc60301ba032c01d827f002e34fc1408df9012a3a246d0812706ca1e4c6a28ea305b60f740cf90e8824f037400b8d770c06004413f8df9064e18f47748d3f009600ec04a911505023a24065871f0e423684085819b024e23a441f83ed10623a8a1f6c25f012a00ec389871f0c6218cc0608cb903a24ca486481610b21049e06e80170022180c13f8df9064e18f47748d3f009600ec04a911501ee265470d805b019618c43198129024e1574189932919723a8a193c0dd0c0609fc00b8df91a7e265470d804b0076025488a80f705023a2402d83271d460fb44258851103e145c6bb836508a2351228bc05b01960c4c8e043ed83f6017410743278c060c9c12e80dd04fe005c6fc8d3f132a386c0fd804b0076025488a80f700b60174065871f0e421e4c0608cb91aee042c0cc81d121be083c772848710963b74474856702510c9e00b80dd0c06265470d82811d1218bc13f8df900b6017439086310e16398c1f682f705aa2d74965884d110e0c9c1128ae4802f18d43018631246e033c00b85171a26238c68480110c061b9c690862f04fe33bc31e87130c621c2c67886550a5a1e3464d452d8dce1dd46904517819e005c4718d090022180c3738d210c5e09fc677863d0076032c31884910a2e338c4ca8cf10caa2a348bd8cf9061a2e7a28bc4910a2e0044067801711c6342420e86030dce3484317827f19de18f401d805f01961c4c318804d02b645ec0438cf904a233c432a8c4706424bac57a88b51a3a0b8c2fd8458864307ec02f805d10ba214c480822b25960c843394517819e005c471860304fe33bc01d86af0d6e146455892eb0076005c301862f04fe033c67788e3156201342718d0900221b9c690863d00be032c390870b1a2614b45738cf104a2325c0438cf902aa145c66f4ae78022107431e92df115e) (ReplayFast.packedGroup 6 0x14042ae91591bc1014e317827f002210bc0bc86e718ba1c8435c818506d6370438581870f7a18c44ca81e7159e33b408d8bcb16ba0dd464e403d802a00ec00b8179030a36dc0688ceb03ce046c01e928724b236ec6148de4807b1ae4142403b807a005400b805b002210bc38f87210216079c0298d2519d6362c07c80d301a22ae46e88db7092209fc37389951b5e31746d9803b0316370416d811122964b2a01dc0cb002a00ec4ca80171a4a00443178ddd0aaa291c8b7917b1cc9014e38f8721021600f400a803b00b61adc3858165030205fc41d85d500a6034c0688451092216ac2ae840904fe1b9c4ca90c30856352c6d48e951bfa06b422a442b802210bc318850916d212d41a8911500a234ac028801101f215548e289b31d060b6c6fb44098022364c7248d2d01fa06b42aa917280a71c7c35b81810baa004441d816503ce016c66f8d1919ce03e42aa805304fe33d494b849116d216ac25a855d238a4b1c70a40538022079c0c08d190aaa05fc67f803b0e4218d4319870b2186145c677403d802a00ec008871f0e4218d4319870b007a09fc204810b085605fc86180531a26337c67f8cef0aa6145e16d89b3014a00ba029c721002a00f4204842b02fe0604385862f04fe430c41d801101a6114437380531de635246fd8e8f1dd618f416d925e88a31c7c35b85d5002210bc26c8b691dc1014e00a862f04fe004401f83150dce014c6a58d29250235442a78c4e80a70044217862f0aa6014c76d8e831bee323c949405381f2014a215c01700b600446eb8d2519d6362c2a980f901a62ae40898dd1103200fc18a88e925a23732204c0150e3e1c8408581e680a715a4029403d802a1c7c390810b03ce00f42158d130ad21022215c55d01a603447218e45062a15a471f440999ea342428b9296807b017c01e80d119be03e40298d1283cf00ec31a86330f99014e02f80110aa6160a01ec011085e3914696883d01f2160a00ac0170d72014c06b8015007a00fc18a84091c7e36dc6b08e450ad2079c0c1828883cf004421786b709be079c7244409807a005401f8315002e0044217862f0c621b9c20489950856355c6eb8de519da37342b48c75110609f4943818c888b23bc059442b8dce058c20889fd27d9102601e801506571c4c37387ac846710248b4403f8e261c7c2288592807b005402980d7019a036400b80cb1ba23434721803d1cc63b74389870b0f22111201ec9951c363b746bb87130d5e1c7c35c872102c610445fd81f91d46071c1898ee50b221f441b6856716da2d941d382e2802b014c06b80cd01b2005c0658721007a37446868e4302ca012c00a848704660974208917b21be00fc8628397067908ce389870b002a121c02980d9007a035c72180cd1a1a265470d804b002e37440b28d770c5e398c186832b1dd208cc3c787770cad005600a8053019a036401e8d0d0096005c6e8816501ae390c35786b70a1e071c8b4841108561254195442b80a6035c06c8e43132a345c1194015807a014c06c80d71c86033468689951c36005c6e881651aee032c38986af0e3e1c84318870b002a12542438d17046610445fd81f91d46071c08483131dca165c3e48ce1172108ce02980d901ae390c4ca8e1b1aee004421786b709b618bc3188e63061a2e7c5bc8435170d00564ca8e1b009605946bb80110c5e18c43198465002a45ec0438e6304ae097c1868df91dd2345c31e8b9e807b014c06b80cd019612442158165007a33d4025823326823a9c00ac015018908ce01e805301ae033467a8acf0856059424887130e3e141c2cb85aa807b10ac0b2849100a6033406580110c5e1b9c01e8051159e338c690823319f22654678830d0a5a117c12b8cef0c7a2e52296c0110c5e00fc2cf89d48467059406580110c5e09748bd803f19de18f46d8403d8b7200f44ca86e7092214b4119403d8b721b9c4ca8e6b007a180c119cd211a121954678403d932a1c84317803f007a19a42fd8233123226ec4ea9291063a103c50a45fb8e4219a401e803f1c56491c73a830d135116e637384910e4218bc31889950b7217ec301803f007a2a2c33489d9137e491c008842f0c7a2374922830d1ab5180e373816509221c4c385878f174e46822fdc0110c5e18c46718d2119e233e418689db173e276431e89f504ae33ba2dcc6e709220594318852d1a4229c4008862f0c6245ec4898a8b0b3f18f4677452d82ca104412e804b22f6244c71a833d1a1e0062215c49100a6035c066801701960044217862f0c6233ac6db804b159e1b9c4ca8db319da10ac8bd803f18ba2a2a215cde51aae1c4c318870b1b761e3c18687771749079e25e854f181d014e0298cc9002e32bc0f3842b249a071c65280d3199a145e18a8451890a4982215c1e70332014c66480511956005c65780110e261abc35b871f0c6218d4319842b0aba164422884871952119437b882d10a614b4652851501a232dc3738cdd0a2e1fcc91b803f196a4ebc659451799b21c4c35785168a5b336400b8caf0e261abc0e285179c82330a215ccd90e261abc35b87210e3218c4319870b062a11ac2158515010a121c0e28a6719a2330c65a856706262e2a228c017195e004421787130e3e1c84385810902fa208466a41e7802e32bc008842f0d6e1c7c0f3817d0f6e33520f3c053199218c431981e719b2)) (q (ReplayFast.packedGroup 6 0x171433e844d0f1a16642b741bd8d9206f2168c62705b60b449f9864287db0fb46a7942b0b190d661ac8bd4988319848604a7b8f3e29ea614c3c9006107d60fb81f50cf1309e34386e8981f096419e4a678702299a600c10327d10e0e1e0838297f71b7c1e694c297e3183464f4a7d852629f2418c159080e0704418401980323b2a356c0190d5919e600c86788193006406442138032084a22fc01908bd2f5e00c8e1897a7006469e4bcd803231ea3a4c0190e91234e00c88d28d7b006435e4bb980325002510c01914412ece00c8f5e976300645d84ba78032408221fc019087d2e9600c915a974300648bd4b9f803236b232ec0190cb9255600c8954972300649e04a4580322912524c0191491286600c8a1893eb00644fa4911803224425c6c01917652e1e00c9178970700648a144ab803212aa5bdc019222d2de600c911492c700644b14b6d803243425b2c01921a52d7600c90c8805f006401740878032021a5a0c01921592cce38b879094eb01b40fc4383844a0e0a533ca7514cd24563988cb08707086448a8382966308d471e82550f292cb63138739056e24ea587c0190922458a584c08509a6085c22546978f361a5a1a5c79f0695252e121894a80a703f402941238572048a194c0d506510c061ba83008a7b1c8c29e41bb877206ea272c03709c92bb60a793948e8f1ccc3a3477180e61dc2573c7531ac92b963cf8b7a95c31ccc83448e18e6623822a2d1ef0a890b7639a82dc94ef1efc53b4ab38fae2c22558c0e317f51d163678744955b1cdc81b4aab8d8a2c3a545c6c520190e4e1d98392950b1b149f8400b8282002a4d9c1631365030e07380c2931b11bc4c6479381ca1e4a53ec0cf272d0d3e306834e94f303345f84a67860637ca17bc30305ed0bf618182fc85f30c0c17c465b8c12196a322c3030c89291e156837b278d05de39b81768b2b0e042ca472d8f361cb251fc79f28911b86397903285070a0c3704a1180724bca3f6c7590fd9167e00c849504be27d2088d2e7186e212a005c0f90221001625c8005100e0284001800b0b3d0db635c836c8dbb1f5c36e44558096014422a85111422187c256874c94773fb47b681ad1f951ef639e87bc942b06747934a11942211548438a8914c2289c36c8a1514e21d544bf8999296a290a50ac76b28852846327845493cb1cf40368051009a01c4383870d1d59276e383870d0b2525f61d7897c937f0144026854313b1115622a8a31137e290a4ecc7650b2526fe3528e13004201c45138443168a2a042f089bf086a275608c8a6a937f014402590591ed613ac82b466580a201342a1938e88ab188454484550cca1f543eb8a81168a29e2332ca1314c228c433289bf295a2a024dfc5dd14851996028804b0cc9245e49091f91291143e24f88610a56128c36c86330c620044994842f0a26501490f92a0869b006424f886104be14ac36c84a3122e143c9be80e509124324385871f0e2624c42d389970b2107ee0fd834c85f70c0c17d49bb8afa391a4d9c41122d126a65eb80b28b13056409a813b0b1247424b8c011198612e4751467f8b8a08bc31880271336484433f8c6d21b6486a340c68112e125ee00c8d2692974ef4004820e8ccf1234915922908464bd42bf8a590d1a2acc3334919833604a2471c0cf1c1123760a5800d0209221e20e846f0875220e01980d90ff121b612c82ef242646da425c1ab03c920f601980cd0fd1030e28280c28a8b058424685b30b561e243c1878b26aa0bcc8db8545276d1c9e0a793a08e231c44393483582b22e34181833c906324cc85f830317190b1618182c505f920860a381288fe70064043917b04be1e3a3f7c01901e619748bd878e8f9b1a1c9d542eb8032013417547bba09e3c0425c90448cff1b54298867f0dd1167e01c84b908ee35e2291c6b50515006600c859e82471cd4091438f8a72357a091c375024501d615c92d324de1eea00cc0190b3e48341cd80750b3d02c6133838e80eb0e2403a40798e7a02c203ac523072a01d403bc3cf006101d629187610e7a0e5403b8075067a1e4403c83050b55148e54285230f9a1f5c3e880928f9b1f34291c52314f91f363e68a108fa30e7490647cd872a48342cf45c58daa17123dbc3bb2025148e3d585230f5600623d6c2b70bf51db62ee87330d8e345449046698a760cc232bc7311d6d180e3b1867d0f1917ee3138c68836b06d40d68fb28b833d3c0d88f1a8b733f4c7a38fa886af0d5c2e0459f8d4a28fa2c1c08b019a026c5f8452d8e6e340a291c0930fa629f228bd0b31296254c7ea445588aa17e43008a2e88ab25dc2fa897a88a317e4530442ba6be13ac2914409a426047a1f6c4830ed90d368eb81e7a2964b3a08dc1b32575014e0cd814324ed00ee36291f6802b005c008871f0e4218bc38580150076355c0c0817902fe3604691810b1ad215540f38ce301a2014c6b08d8904fe356c861863d2525014e01d80d301a235dc3738d60807b1404106403b802a005c0658011085e1adc35c87210c5e1c2c01d8179030e06146c58ddd0f7a37041b5803d04fe014c6e884d901a612dc675886d1772309c1a68c5d07da3712029c017002a00ec0bc803d04fe362c0c28dc10e16061c3de8ddd002210bc3738c5d00a633ac55c809102361ecc31786310c6a327491b8cec8237005c02d8315041a) (q (ReplayFast.packedGroup 6 0x37963b285a70fdd37366b585ea9b93013409981cb14310b2e09982ca96eb11c419349ed88e227b2582c09300e630422e0cde916ea2c12287c09102210b9e20e846f08b10b2e17382ca8407080c65541b7915a11620dac1b50b82143c0d381b69b630e5c17f435782d20d5a6d6d0850bd51c064208700923303f448c484b819e212a002c0d90009044606e8110885711c421544c38292130a6c4c79f23692d7e2ed8b5e84cb17dc13240bd81a602f2628c15118a124660a18918907b010c41e4cdf847645020ddc5f703752ac666f8d888d1b08ec9d645bd8db216f21b6c72106d9196e2038ab08193196c06442178d1a085a510c02914411fbe24887ee822b00d408a442b81b210aa261c0d50985234e1c888d2974f1afc5d34aed90862bb26d0cadd15aa17745684d9f97fe2f942fa8bf49b3b1cfc346878e9b27290c54085dd14c107660e9857d03b11dc604987710e85364604986dd0e851f763ee8bfc9b1f35dc5894d898d6e1abc28a4d798c2a14420b8c09102e135de58c85dd164135a623f8672897712ec8308f090972417225dc4bb1e0a12dc78344bb897612f482d4d6582923e2210bc21727553586199841a99eb12542d54a0999ea28221abc53b06ad35460b385aa832f13440cb4a099aa228226afc49109c10ba6174825b230d35765688add0bc22b12006c00d03d91a5e399869695731c2c390871f149129ce55c8a729ab702bc0c74d53847e40526a8c3f507de3fca6a7c0eb0fe5349e038806d0b612b0e0a18d80957f2af4561876d157d2cd618182ed0f1d223e1248e6e8b73223c2dc819d03363c9250acb35142a06740cd8f1c942b3d040d68fa290ff03943f941219a4e048450a887e9a933fec7d681af1fad00260a280089a8b47bc26c4d438302472a26cc6b709b134fe35b84de961b09c44d28b0c9a3b1c8438f8d1c9a7b09ac4b14ba5974a0be207fc10101fd34b65ed8bfd0bc22faa695c07100da16aa004c30d001134a624684249a4f04847cf4d23810a46b2082c25f1991028e051810499bf493466f4d218d720a2a289c2790d8111a62438468895712ac28949f9829239ba189c3f710f10a060c7828103210c26184902d1f860c3480d430986123ef41838fb886130c24189901080a70c2402941b393f206ca673c09119cd34760858b789a2f0374022814326b64d0a2dccf3703463e6a0dbc1ab1e3106ce2dc81b31e5606dc7c84329834e0ca2684c04f04a2021a677cd0919dd345604592e69a1f11dc21d4cc980963322686c04f010d3426684819d03363c2a684cf75035a3c3a4fcc1b313f206a40d28f1890ef06c443b4d03809603840434d01896a4d7a67fc1f1080e51a267cc6df1a36414267ac3f3141133c620d816503ee021a677cf0d1ef6068c7b94ced89a64ba2675c0510906021a04dc09b2629160e149858299cf39cc05c4ce38b0e04f2670c15701c6402a582cde9160931a637b90a3231530fe25a932497d31adc26d498d89d64d5c40b898c97cf0c0c17487248c93192422542d785ae0b6c8034879829e21e25e9c56925a246cc22d4b0d9d0a00ba580c76b0b252bfe7a28fd1035a3e9a4fccf991fa6068c79a41b393f206cc0cf81af1e3527e62dc819d03363c8a004c291001106d62e081b50336068479445c193f206d42e049f99e563e440dc8fdc801f003c18e8b48801f30fc5de8b0d07262dfa003c9f90aa6001c0078c6895f743740fc81650f2125ce4b987c8800b11dc0024af98a82350c53f435d8ebe15042ef835c8d471cfc5e9458d8ec6163234dc16301e225ea34ac5f90bba1ccc670869b11ee1fc4433895d12d61ed40de869d0d2a2fe43d587bf0e2216b457e469b8bf2338429d85dd0fa61ccc66585bf0d561a6c35187b512b6254c433906d037a0a6c57d8be917ce16b457c4afb8f562fcc5fc87bf136e1c4257ccb0115f22bec4db8afe99c30f1457e42e786060b9a356c04b0d59337e35b86af0a2527b627589ed102e115a66ec051091231ba668c0ed09164c8a667c64703fe320c3924b7b81ce012c0b3897a8cbf07f432f804f091e191c13a8b7b25ed33360b285aa85872ba412a82c2836b06740da4b359e5e3f340d18f928243048443f819b03463cea595cb2b05762cd2660c2b919813326072808691331d5444c4a778f7e138c53b86211121330615b8b66990f013c12a808696bf1cdc84993f495ef1cdc39d8b5e89431d94a48878c87870f0c5ce8af715bd0f0e25083b707862ad2250cb67077a2aba187c4a117a20c3c5ce44a189420eec1db8aea8e0b3384643450f9f42068c79e434d89361c12188c34d0a1e0c4265cd009204e0b647c54cb784923722109c4b1042532c603d833c995743bc12982550f1d329621a8d01135d32761d9812299370e3472745fb857217ea647c5f118fd320e2478427088d31ee12e825905190b0e17b82c321dd31d601980d7227d27ce0a385a113e62082635c36b23921c8416487488d3f1a8c34f94a898d34b6c25c91ae82e303f40d6817098bb18bc39f87249053245c6da8cbc844f00d40a480db0fd1002611e8829102202dc0038009044d315e0b09320826f15f40e18136846707241194c5181fa159c48c40bd89de02f2627c7d70125312e066943d14f1311e1dd906a97ab121428293868b1b1cf433e899b2422510c667878d0922059c3f7456f8ec6) (ReplayFast.packedGroup 6 0x289c6b5852b14622b840ed8a60815b02b403c82af14d20dbc1c8829f070a05da14fca690b4a1d942d39251053e2da4008870b0afa15e41ab8ed310fe37946a78d191dc2335425c842a82ef1d9457a841502ed02b603c82af14d2169492886af0b4e1d942ae8c77053e0e445b48da905620db4056857d039200546c0931b1bb90ac6158857905950abe03c86af0d6e1c7c39087190e16169c3b285a50312062c1578a931be6076c842857d14924e2420781050ddd0a7e35b870b053e487c3f9429f8d5e1bac14f86ee881f4e2460286ec86bf21fc35686ee815b1c2c2d387650b4a02b443f87f31a9e03bc1af40ad8d5e169c2d286eb0dde1a4475d880d015a4904356835f9b9207521abc5ed0d5e1bac377878b1d7602b49c4923916d234642cb8d81034637720bbc07905c605dc25242b1833201e4008870b0b4e1d942d2855d056221fc6f287ff1a323b846d4898d1da50b2e3b280790e3e152c0cc80110e16169c2d282af056221fc6f28d4f0ffe34647708cd522423bd2158c07905c61abc2d386eb0f163aec91c82ca855f169403c92510d5e1adc38585a70bd637342998de50d2d07a6373878e83b71794534407983b601e40ed82b10c1243620edc1db071207a42d385a5055e290c11842af83b60df43b284f9009e2a045308a13045e1e6c29d8a710c5226f42a690d9073e4c0c4e9899906be26e20edc1e906de076c157840f0f46342c39e8b450bb20d5c3b2854d1a160f3a1abc7650aea1c9415a85ed082a2a244f8897f14c2284c1d383571485103e15781e90eca103c2a68401079d103e15781db0af217140f4836f055a103c62a8c6118be1f5455d440f83b60abc31085ed06de13e45408a610c9e1db451342af881e076c30b82ae881f076c30b82b183d213e45408a890faa0ab450941db873a07a42d385a503b60ac46fb84f9009a012c43442b391e62fd2158c40f05662e1c15892ff01820134434c1b512fd1a6602580510a21076e2d285a703d2076c34c47ff8b4e16946c982308d331d9457a84f915021a1e54485178faa284a27cc1e9082b169c2d2823083b7103c20081db170d0d7e3ae822508290abe0f48b450306169c3b285a50e7a21fc68583d103b108c615582af010d07a63b281e90f4a08c436b854d21b20d7c2ba877f0dd508c60f48305072208c21d8ca1507f20ff4506429f8a664772118c765079e15320f4c51700f207a41c884a518c107a628b8079070a145c3438ca90d32150c3d3823106de07a434a83b10faa1d946118bcf18862c8424c86010d9e099c05a829f192218a40de901712ca1b148408c8b11321ffa14fc22f0b8a0874226829f10d213e20f4c5170d0e32a434c823106de326456f8c45184a2f443998cad0d8e0e940f487b512a6376c5914899856a317234cc51704620e441b78bff17fa2b0439986871a5a2f6c65486c717ca1ed44a9906d1d8e2dba343d1e10a2d15c635986ee8a2f08c41c88517113215c41c484a48ae3145c1c483910462145c44c8699072208c428b889906de1a1c34a85f90762230c3ea8c43136e21846488c230d921d542b848c386de0e4411885a50b4e145c44c86870d2a0ec42fc849d0faa2a0446185d916d202b44cd86f11922146c3aa88c5016a35da461c3b10faa14ec198875519221714590844d11852266630836f071232042cc853b19322b7c39985dd113231144308db091331774399853b0bee331457088f50d8623546468557085e046228bc23106de145c4b5899b17823154568889918b52aee55e8bad11322fb24b5c51704620e441ce817691e72b045d78bf911331b2444c417782ee1a6663f87d517e905de3ce85a70b4a0dbc2cc86870d3238245b481768d331a543ea8bcf209a23ca34ac7d515b91a1e5fe86951581165e55f8aba8a2f31841ce823107220dbc5ff8c9917a22b7c64087330bba0e9428b44a58d322faa143c735169508c61c2839d0b2e08c434c8c6084630a1c4e285970b4e16942cc8231094a38245b4896b02ef1f540bb4353981610d461e417798462f3c5408c430db226dc64886290d921d540bb8c8b0d0e085c376852f010d05de29d8737086a1b145af81770aae0d4c53d88d69c1321843ea8c42901b203433c44a58462165c252896b8faa31fa252c36f0bea25ac2ee8bcf1c1225948408d77104a2e6a056c6870cf214cc05684a492d717d4a5287f112d638263ea899b179e32441d381bc996b0e8c3ff42318b4e169465a8c4510c20dbc36c880d0dd608c45518678996b169c3b285a506de166464c8bd119021ccc2ee853b196a36c661286c70f6a256446a8557085e10d408c8c8c996b2a244cd8c930c5236c43788533010e2c8c6fd8c8d0e7e32d26fdc9150d862b944ad4db18d0e323448a86c312b6250e5728b22866b0cd404346978cf21baa2cbc39d1bf60e4414382cb8d2e2faa143c7650b4a1e9c2a1860b240a05d42eb818b1a5204641438db1045e250c2cb82cb0efe0dfa34bcbf5072e14ec5fe85dd0e662ebc1b78b3f0572266c5fc87550d2e1f045124dfb87222ffa1acc16906b136768418c4699770ae43aa83bb188e420c3ff4cb5a5923672118c6870d2219b433c9185046228a2659c7b7160d32b62f08c24995336b484344dd997632b46548cb303f632d2252c4a509b921fe025887e9bef05948b444a5894a50b26f9c5430bad)))) (q (q (ReplayFast.packedGroup 6 0x34b438f8721021600546e4876f002200e438986af0c6a187430d81990f9643bc0e88d7d14324d146ce8dd687d31c4c385878d04c224ac00886af0e3e1c8438c862f03b217ac084938915720fa46f287cb0c220f3a69bc007002218bc07684d503b234dc4958b409a6f062c38587b9000e1354317801103b21dbc0c58d370d721c841b580ed094a24ac19a4007800e29a4008842f09b21dbc51e8db3a4662da2003c6af0d721c8449a8007081610141b58db1a2920c3c6de49338b0e04ea1f4c3811265001e49a876f0d721c84003836b241a34dc25282fd04fe0632003c011085e1adc38f87210c5e062c6b580070cee0fa46de839d1c5e37346f283cf0c22175a696cd2d002136be6d7823b1b6513966f784e51c19365e35780eb0ddd36166eb8d2524fe362a69bc0111d1e34dc93f8d969afb00446c28c35986a39126abcd7d1aad35c66d88d711bad001e6f3876f0022375c6e880071a4937a61cb92589bcf004423b84791db937966f282e29a2706746894de587a20eb46de4dc9a54e4aca003c007195d31f6008842f18f936f63b780111d5234ec93f8d989b3b00445218d9d14a136c60a981511b75355e6eb81471aad36ae70d823b1bf136762a992809b0b090c11e8de69a0b024c0398d049aef0ab41e845b1a55a16c26b2c09300e62eb41918b848cdf024c535866f14e1354e3578d530dd5357e038806f1261354e58f86ee995b129c6564d4f8dc61b0211bc201046d1d2636c86c109fa1bba159c2b30e923d0c0d68fa48e9306740cd8f1e804b11c422b8dbd0a4d006e012801b004609bc3a44d49890a34ba4a7c093129e317a180c6c7060134f67cb81a31e6534be26a92409a5b11bc23c8ece99cf12b42d1440fa80a128c601840e8b23117c2c84a418ef216822c7c58f00a229025aecae5112913c62788b5d0f2908de11b90ee998f3d5c0494cb1a40a2a4c8428cad8ae239fc1bf468189e6149211bc681046d32a61268d52948347b45204a45948a053c6b24a459ff2052c7c04a418b221c343918a448e1b1c1c3868590947b00446a58da924fe3baa3fec09300e628f452087fc85af169c2d2808685ab0b5c7c182d51f0d314e0ff836a875b314c1d64ca7998e024a3fec47d0ff931ee23e85a098d70f340184c6580fa32c25f1c15723a5157e2af945693c30adc18e82188b1b1b542c6433989d63e3a0f9c3c704da0dec63282ad13c235ec20981f3255a0ce496c4be1892a1c5253dcb87082517d60258051055d147628e85f50be22f8228ec51d17c51bee31486cd14f50c6611283c10d9218a415b87570df624ec8a8887d0ada0c6237dc6d107820adc74586fa98cb0dec9f34c5d844a4062393c83f0e4d25f618183350f210eb64be83ad1bd1314e1d38de8986f0a547a64c3385421baa5f6ca7f044a0a7259ec7330e6a2cf22fdc5390bf52fa63138dfa975b1a945f545bda80a300c2de4b8987962c9a10cc75f044a0ea4748821896d712748818a7e93c30f1c6f18a47055a0dec807841708261c5c0f98a5d03fe27841a14b5f8faa31c2558c96712ca528c1a540b187260fe4058473f85762cba143c733050d19ee3b1873f0cf517062e08ab0969b0c7415b83a927f52c563af82bb127917062e0948f293d24de1dd8d9d126d09ae623908304d50e8e1d18122801303440044abf8d661ba255ec30305f22aee38b878e8e2b1c3438a878e95632c8c5b58bfe8bfb17f43a64a7594620e0c4cc4a15a55a46822b9cdab03363612029c3e100a50b7e2b982de8547022c1514a0d802210bc5f4499d80d629d20d2c1a51a9126362458dce884b122c212496b9a5e10da3c3d2c12626086a261c48f190d06ae0d584c28f031e1c3c08724834b06940cf819b1f8506967f281a51f3914660ce851891e706740cd8f2082e305c490792e0918b1e9c2568d3d095d026e045809a918709b46bd489987b24f9a434cc370a4920363ca87910e7e47ca3ffc6c328f114fe29f8b8e8fe7086c20d42b181261a9415841e38286078a051c0d5014509ae1dd8ca684370ab438e828918f609ac10d47a38e661cc439a8b4c8edb30cc58a8c5317120e0c63246ed8f2a1a5e373841a8d2b0d5c5b4467797ee2fac21a8bda8bf71e842fd46518d2a2b7a19bc7d301250cd619b83348c2f19e43c645a3810644a22cbc24b0ced15e6135802e8a33033c67344f98f5231aa252c4a508562ebc27ac375167d12965e78b5906e22ff2215c37306ee2cda20ac0e71211103e36c852b09e901065b78041175d03d629980f487a72f440208b9c86db1dac328435f8d5e0cb43744357802210bc0578d3e85971b5c37742b39f2a3cc40d18fce8563168c63042af8db2146214fc4912711076e2468d5e82ef004423d846f1db502b63528c5e80f302b403c923300f218bc0088177015a17a40ecca4314d610d4513417780f202b40bb85e714d105de0568079246602b41c48d0b00f21abc38f87210e3218c438585a70eca16941b78189030617a40c5817703b20b8c15981db10fe37945248ab10afa0f4ca4b830f1d5d076e35786eb0f1648e20ecc5a70eca169467990d916c615f4348835f149105de0c58183031201e4357870b0b4e1d942d2817710fe26741af41778e3e1c8438c870b03b2372452440ad8b4a01e492880110d6e1c7c317876506de02b45408a430a9629ac2f686c3086a) (q (ReplayFast.packedGroup 6 0x12c02680710c5e05e45348ccd1b26157474a8da91b0234646a581ad15e20b3416d890d1bf9029e0ec8079002a01c46668006801b001c0be8721001a060405382f92569029e35c800d0e42001c1b580a703b200540be806d009a01bc03887130d5e1c7c1538885082226cc0cc897305c633342ae854b04660cf41d682cd1a762bc46b641d9802a07641ab831483b31c4c385878d000e1ae40c18181014e1b9c14440a7800e060400880150c5e28340ec401d9cda388c6fe8d4b03f636a200ac007002a1c4c385801d02ca1fbc17b8007014e00740b287130e161ee475d878e85ef001c00a80f10d5e058c4bd82f70922244437542f7800e058c00a80f112f627f200ac015000e24d42cf8ab683d33a5473683eb1c91029e003801d02ca01e41ee80a680331c4c38c8018814f2adc00e8079000e1254666401d93fa001c00a87130e161a6c3c840158e261c2c00a87908033071c0e18ab8802b24d4003870b01de1c4c0b18616801b060c003c1e9002a003438987210e161e3c3738019000e0bdc13f8a0d0629001e00c8007003a4fa400a90fd03d200640068aca80330054389870b03d21e3c0038495001a006439082f905ee05844894019802a1c4c38581e90f1e1b9c00687b9000e004421786b706a2487c26d801923ba056c0538d1c86a3005487e81e9001a001c1a881611a6206921a8c0150e261c2c0f4878f000e1254118431580220bb631781d883d307a4006870b000e1ee400a825d02ce1c4c176849101e61fbc3568d5105d60854539833312fe284c540830513790abe6d6890883d3003400a8721055e0bf413f81e8855f0abc1ab80150e16001c0b380110e2618bc17681d90fdd0abe00682af05da13540c642af802a003487e8d21002a001c075800d0e161ee41768491121236b46a84015802a0d5c00686b9002a24d426a828883d300340c641a5802218bc5a583df168d005635786eb000e18bc006878b2472106c33b8010801b00442178015001a07a40d2800d000e058400a86310c6601e46cd836f0e261adc317870b168a0d4424880f30a6a1fbc43f82af0bda29a418a4351802a2d1400681850e260d9459a8c85153a0d446ee4365800e01e4006816119e90d465618532801b069400a800700f21c4c385800d1a8a1b9c3c784911aa100360d2800700f21c4c357870b1a5600343c781671aa21fbc91f400d802a001c5a281a504fa1e2c5348b691bba00341fd8e6c83d3061469f41a5834a001c03c8365126906960038015126a124403c8d2b0b56056c0d28011085e0d4468e41a5802a2d1464280151c92001c03c8ddd0d5e069437580110c6218cc6cd8ed308de012400b876f00721e2c736814f19a6092473788390332388c723830d1b0106966ee83fd1c9100366ee8e6d1a9637f45228017001900560c487130e16195c00a81e9000e005403c84910e261abc0d28d070f96062c358829f0a0e07447f341a58cae48e4389870b0f1e001c00a80791bd21374685818b0922004421786b70e3e16ac358815b034a175c2f594050e0a100226ec6572472004431784dd0bd219da26ec7130e16195c3c78007002a01e46f4923903160b8c2488011085e1adc38f85ab0d62056c0d285d70bd6501428e84019bfe37847388d4d19b215cc46e41a5853e141c2f2861a802b195c389870b0f1e195c00a86af1ede1bba00acd41031624d400380790cae125426e837d080200c4008842f0e261adc38f87210e1616ac6e6813f02b6042400a87bd0332069431184e3002211dc18785271a7625c4661893911911ef600a830f1b8a34ec49c92251b3113760c5800700f2125435784dd1a0e004421786b7213a3734358860d0c22031a26ec18b000e01e449a8657092a16ac695815b1a3a265400a808905c60e1426e809f075a35dc4038d3b1be2366440e8e588d631c4c38c85ab1a56056c55c4657800e0bb424880791aa10fa639c8eb6862b29445408a6b14c2195c51342ed800e1e2c55b4007800e246a116c9951ae5045611f823d1c5900fe6eb8d251b1631f44d88114800f0fa43588193000e0bb411683e9000e2a7401f83151a5a355c00a8215002210bc35b86b109be29a40af87130e161e345a2897b16d2039c7758ddd024221bc4d446b187d2001c0c287bd045a03b4534815f0e261c2c3c6892b04c225ec66e82eb048229446c9886e87d3001c0c383e88a134a1c690422d800e004421786b7045a136c2848a6903260bb454e8d571b6614ce0088ddd1dc236a466a8d81097249e2284c22d07d3001c9438d210312001a116c011085e08b46eb8dd107d2136493a8ddc87d3061c003422d802e379c0039287002200e421787130e161e346cb8cdd12de061c26c8a69168a2da40c28eeb1bfa3a540a883f5151e08ec64b8e22841b005c6db80d7195d04ce30e83cd0c35001e0038dc90ede08b41068a3d031e48cc0768a69002e004401c842f0c622da42848d9306a234745bc8159192e25ec35883e9062a2b3c2ae8133250a51446d08d131b490fa6008803912de34b470f854f231908363578d37031a08341be83ff1b61083611680070ede0044389862f0e1608342f486770f1a1b9c1fe8c35002108b63b78d850021083669b818d000e1c4c357871f0e161e3449586e704c237a41f48e050a662184175820d007e25bc50c8d07045a0b8c5af8bf29433) (ReplayFast.packedGroup 6 0x19e2137c26f0af1144e36c8514895f0e84257401188a60042284c39111310be6230920905f1139652f8bb506ee2ce226ecd6f0379136e1c892c084d31d4c13444d98d564fda257c373288d1286381836a87170ab41c5401b84da0bea002c005003512260028d4e881f00142074431800a1d22217c00517c5109600288c4883f00143c0441d800a2f9a205c0050a25100600284ae84ef001413b427b800a09ea1fec0050cbd0fe60028cce87d7001441843df800a30021d6c00510690d96002858884eb001413a435f800a2eaa1abc00514410d46002937a865b001452d432b800a107a18ac00525f90bce00282f285f7001490d42f7800a489a176c00523a10b8e00291d885a300143bf4099800a0262081c00502050aa6002857a854f0014360429f800a1c9213ec76512f9090620e8458846f2ac4855422d918e149a0fdc6b50dd107a6482936483b3291c156837b04da314c20d41b7a06a13bc7ae41a58e1e2cca0c5c5fd0a2105de63682368137033404d400d8b4a003208ac37b118504262648424814f342c699403f8e720b4201ec151135100763b08cf880331a8434f401588e62f4a008c5ef15f1003638684a0800f1cdc6524005800e0014038806d0b660034002c005246600440028a690d2900460088005007e00540b280070e261abc91986e90dd612445c3871112e6479a008c015000a0044217801909b234fc0bc801d021100660028a69000e18bc3188019000a3bac00a8011014e05ec0bc8da919aa023408a803d1dc1045600280070dce2c7c3848e4903d208e406b896a807b11e401e40a7800a3bac6a5814d022a33540038011000a3bac23c80a71609045608a801d800a001c58f87091842096c00e4115800a352c775814d0022154c00a8da901f6044c41188ef02fe20ec23c80070e261abc37780b3056207644a7855d19fd04260028eeb0022352c2a98ef9085e34fc00386af0c5e1bac13f87750fd6318a053c4b91dc21b9c58f870918423924736823901ae0fe4053403d8972036440592da802f06dc3f44015800a0d5c00a80070c5e18c46824015807a005400280070b522194730801702123ba448490871b6504260038011096e2c12053c0051c46011c724801100720aa201ec005002a001c31786311cc2005c00ccd051df1005e00389d0802b001c318862f1a0a00540028ef914d2350434a4015800a001c008842f0c6218cc00a84b509b214c454d86e7163e30842328d71014e024c0398c5b1862006420e8a1108a6005c9c08dd680333b3c3bc8e5e802b00140038015163e48cc0498c85000a3bac3bc8e6c802b001400a8d41190900560038005160a379c318862f0c6637747758ee1002e05446a080152652122489d855d15b64bbc71181150ff900560028011000e024c0398ddd1dd6054476984b919aa005c00a859d11ca22b460389a91b524c746e9819909c6444c68c4015800e024c039800518be00443178c590862377477581511da62a0c00b872b0c62316c229852714d2233c62a884923723ada002c005000e01b403885b3000a00360038d5f00a201343178631048229443378c94800b1c2c00681890f7200340c48187002a001c00288130dce001c2848768800b00340c387210e161c7c00287130031003600a800d0306076400389110822370a00cca0d021217aa00ac0150d72006414440158306003600a8d41000a001c38986af055a003200cc0050316001c38986af0e161f243dc82b0802b001438986af0f9224d400a86eb0e161ee40038b1f0d2e1c4200ac391000a001c3178b570d5e1c4c3e482e300221c4464485e90dba2fbc21a8bdc801b1f243884005801a0064006803d002a003400286e7000e05dc409876882ef005400681d9002a001400680070e261c7c39087190e16062c0bb85e906560a7c0fd4177800e1c4c357822d0e4238bc0c583cf0e261c7c39087190e1607440e78a48802b003400a803d800a1abc3738e1c802b069400a9287030e348200ac1a5031a0034002820d1b920694373803d02ee135400a41a5872e0692116c7cb0e210696003833e800b0034002801982fa060c0c0801913660762002c70b000a1ee45b981a483b3001c3908f6f05f234c465341a5800e1a944a74005801a001c008842f0d6e062c6b58005072a0e6c0ec9147000e0044217862f0126069458289ff0ced0016006822d031209f40c58ab7000e2dc43528005129d08b6006840b072e001c35792710dd108360798491174107ee7338a48814f045470182491c0d003600680a70d72061c14440a78312003201fc007007d00364428007001a00fe24a8e611261003635786eb001a001c35787210dde354c38482f904b634c40038ca6801b1abc37586af0dde00f40c58183041a001c5ab8dc90d5e1bbc384825b047230846a98d2d1ae6029c01f400587b637246f3800700220cb42448941045a00346e88caf18fa36bc002400d802210bc00b800d154e21e4936403f8e420bec91d803e83db154c47140a7802200e400b8a8e802b1c84317863504fe0bf400380110c62029468e94651a622cec053923700290766003808306bd029e1f783f51b7500566e0801709c900360068daf03da211446685291b550036008803900ce2a3c46785291ba1001e35b8015002210bc006800709be0bb2003c1d9000e029c0068b45002a))) (q (ReplayFast.packedGroup 6 0x16241c7462f84ca088c1c2897f07262f5c56b90d90bda1b5c3b08829158a2e9c7c2422385f20e4c1c2897f022a2d0c71782ad01561c3c38b80a703b2088c31743118bda0c44a4b46599a160e4a32bc64719061072179c10102724ec4179464d8392267231ac6e504ed18ce36c92408c632afc3a04525a39e1492317ca09273917f68d989188bef059c6bf85aa8bc70c340a190e28b9f023443b45c782a212049a245c380f23332179c57705e516de0678869109516762498c868a1f0524287458d8a02369a2b9c0a5220d15661c291c9204a15622b0c2c91c5d1566057838504da44146ba8ba710d638bc38b86d713ce1c422a5c5e11d7d14c636385218f461ed228dca29149a299448b8a948a2b285c5078a0b122e280a266c4cd146d13de371840a899b281c4e68a2f13d228ac51685dd095d06ee5318a351306267c0dd8bca889b295c4d18aa3146e2a641c189de8883010c06a803326890f560d483e505263a6a17ac495010e098417a439d873a36821e5c6cd044a19621e4c6d315910ed635985cb1a0d0e969bb85d4874317ac5b4812085db0bb4581401d8d4a00721cec5d920010e4e049807304c90dee7f88f5103463ed21aed4ab15f50d0608191b70c9906ae27781aa864b0e7485742b184ca01cc2fe429784ca0e74039920d01250a1e0398389012509961438075803a2f0413681f318c201d41bd852080eb07cc63080750062253a03ac1f318c201d415086d70dd600745e081f318c20f245f58b13279a2d2c5c2866d100a316c33e894e80eb00745e08075279a2d2a03acc5f03e6318400e8bc107922fac19282b1170a09b42208a4306ee01d4439895321f61ed410385d9070a447c5c18b6880eb07cc63090d9003a2f041e68ad1170a0f245f5839f16261aec43d88bf075631343048cf318aa30c405a8265052e11341128074856307cc630801d17820f244a741f384d22b443df801d1782290c1438c5f05621f540f98bea84d309a40cc87bf003a2f0417cc3d7168509a61348287803a41c45e0426998be00745e0837d14861f4c0498b431c5e0454156870f0e2e029c05581d90836088e3258b4080eb171462d401d80ea09a45f58373050e088c63086d708820d74568801d19e6521c6188c5502d236541a08b12803b2e14626826917d60d7456883a500ea0dcc143801d16960d2409282f9079e3efa1aec07504d22fac1b9822318c21104521859d170a133462a8bd71a3631646188b130c4e1274369857a84d301d41118c61064a1e845c282bb04d20f2c2f18b89125238e430c916b189a31543a58c3118b615042298b13044a1b348a84269844631845c282bb00ea0c9436b844115a20ed41348cf315de521c5898c310bda31541a08169093a1bfc37c905284d3088c6308b8515a20ed415d828700ea0c9436b801d16961e845218c4d024a09a41568ddf0dde1af462d851b18221d9c6e5906f06ba17b462c8c55162645c48338267089a30c405a86d309ee2002143c01d16960e34143807506de133433e8c5b170a2fac0588b12864b290c394873101262f5c62c428780ea1eac143894f003a0e345a542878446318436b87a5003a2d2c18187610f1a1e3c03c83331aa246ac9568abf04ed088e03a8d83044600745a58a4306660e341568d6103ee07d428a879526c6152a111c7bf00ea1eac158407598be00741cc8b4a803b0d2400e8075044601d43d582b1162601d46308b85076e1d641ba82cd050e00743d084410da2099c0919013126e176444a88930bda0c5c62d8629212a249c29b85b7092e173c62a43178daa19f470e422398be342c3b84075803a110436b822318b618a418b85e319e6521c5898ad100ea30c218bcb85189a0c9456883b5062d0c9600e83cb0ab10c5e1118c5b003a2e1415c812504d32e1436b8e1d0cda477c5894223803a2e1436b876722d638e41cf8b1315a2088c62a9487189a09a443e90812026351c62f4223803a1d9c58982671c722b448b5839f1b9617b45c282b9088205a449f88951126225c62487f104d231346798c3115ca12741114269824a0e1c134821d045e024a10cc75b0a6101d61a08c54803b007403a8572803b317c5f587d518c2290c4a78bd718b2189c01890d90692110410c8895162600741e782671862184451f8c5484332fac1b882b9196a2c4a03acbeb00ea1f440498ad1074a0864618912518aa17dc0b4849d20fa225c3f885c70b85086639783a506e20ae46798c4d0ea22e141d5887d290615048928c5480eb2fac1b882b90f42110403a87611dee33a45898c31182232d41338499112a50c42c68c5a80eb2fac1b88093064a2e1403a8c310c32372c589839318b501d636b8b85074231dc6268751064a1cbc1b882b90f422c4c65a86d3043201d444a889318b6081c4338c4912161d9c1ea831715ce19b462c877d0ac21eb22cec6110b3a17f686c80928b3b18443ec8b8917d508de17c8fc08033006411b4589856a0a7c3d48cc10e7e2cda2bdc7a1125d15e62a18213152515ce1ce920d1b210e261c4920c85f304f408382f88a974ab4678453383260644951846102410f5636a83d511f61baa298c4530c521e842a0849d127645448fd88c1186e255a14cc2670eb6089414c45298b4a01e42d38a7a8a4f0ccc1c5451d911229e2233d1b125aa119a28ac3030eca0ccc758878f0b4e) (q (ReplayFast.packedGroup 6 0x7e05a80ad050a16d42f584cb0f4a135418486d7054e098c86c85ed00620e7c08c86410bb2007c30e8323064a30a4156871d0dd6081c322890d0cda3b0c2938333055227c40ef817d056a06ec540833d12f225dc4c08da307c50cf6527893f0f6222541108d8927b628ca192c0ad016a16d42f584cb0f4a1b5c153826d00ed0c8e86c82630bda00c41cf836f06c20c8c4c28a4b146e0d644fd432393e2293c19743098b6a193c2f540ad816a01b4035807119d21cf429a87b919e60e6c69580ac850b01440258285069e2982142c0b500d601c429a85e514c102b668580ad246a41d205ac0b5050a0c241928323164e0cf41b68619065e274c1df899886db27344c883b313d10cf62a6871720c90c8e5a189f106f60c8c1dd83a7131e1a544ba432586120a1405a86b1067a0c94518864f144d0cf6028804b069e28c2192ca6100624dfc320849b06da0c943948a9713422774112833c86db1b1c32086d70dde0a843cd80510096098c35f874d146a27347258990864b00c49bf833d064a266219ec051009e01347db90191a4e389480e43258d8e2c9c2f6937f0dae19041928eb719ca0dbc47b894d0d42099c1b986fb09d2286a192c9cf044a294a191c6af0096014451c874d095a193c34c85ed031619b436c8c270a350c2614280b500a2012c184832307520c9451b8a1f08a6062c36c874d0cda1bbc35f83cb134627ec40283851522270a192c05100960ef41928a3103161a6436c864f0e9a19b42f684ad0fa20e5428d43238cb219ac51b4309861219644ef43098096013454083bd0d0a27749068b450306074c0d9832e850b02d4142838b06da0c8c18483f513450c261c58a8100da013c026806f06110c8e1c583c100da013c026806f089a0894229830987320ef41dc8685067a287418483230cbd114e0288a990c82171432a444d87162a041fac3bd0d0a27741dcc3bd00da01ac028804b009a01bc038920d168a179c0c181d3036629dc4c3436d816a0a141c5865913be19644d183c100a2007c1dc822506da2a621e0c051009e012c33743b98cb20ee4271844d0daa13a21dcc9a300a2013c320937f1532295c4ef845318b90e2e1d486591346277c1df83b307150ea61fa83bd07520ee44c783c113950ee61d483af0fae0ee41c489a08753269c51183a913c50fd64d18a1f0752277a1dec0310a290ee64c789a7074e262a142c0b50b121a1c3d58cc70b120a121bdc3bd0772269a05ac4550d6202d416582ad0d25088e3138629151902d635890d90c82115426e806d009e012c026806f11b619345388a1313321adc4f883cd0446274c05a82251e7e0fec1fa837b1ea60e0419e46b786e602c44e946b58c4e15ea358c4550d622a243ea8a13050b13a435a82848d631154357c7ab198d1a1655986dd1445195654f8a1f0fae2a8a28ac3250d5d115628a8392871727ec3418984850b395c15683911af60a144868333071607c40c084548a2b1f4454043cb85421d744d182670dd219b41e544dd89ba28c2288c43500a2013c2ee891720ae195480f44dd8a22145402580510e9a12b43e886b10c9e17141cf86851af229c45448a611502289c26e8a508d63012c028874d095a062c336864f0d32184c02885c514e229845408a2714a2339447b915d13321e644e945158a2201440258a310316193c3a6866d095a145435883250d5e146a358c66b15021a4e04987d9142519ae36c84e88a2b012c028874d095a193c36c818b0f7e331c1cac66d00a2013c0378071064a1a4c33587070f720e5462785148d5f01bc03886410d260de2288c051009617b42888a308d432f2c4e3822513151a7e2f082648d2b07c477646858bd61152341c04b009a07c41e381d28cdf3d5480c84eb2035197e028804b205613ac7ac4651839e0d92317c41f13ed02b63b08ff6803b0a5c5fd861921b2383c00e86df0f9e0e7c04980ad0fb22ebc5fc8afd1aca0e3e15d8b99071e3a7a191c323012516f630c8dcb09461b7c3d2886119e6102c2de401d8c32436436f87cf079a00745b345ad8e6614ec51244258dae0cb214dc6d1053500163d38005084913962728bd906e230222c0c4e516c1086613382188a5714ec24d8d868793036c65b40198e7614ec3ac82b700310bb617685811c8d0e3e3368c32865f0a5c111838f065e0e7603b8392865f14ac1e48ad9071e2a941c98add04462ad44bf832f15520e743618bd715ad0cbe1c782ad07261d844bf8303071a3b0c1998d610f1e1254678832f04b605e4146458980620e4a1cec26515ba0ae4809812311260e74a2d8ad28a570e4c1c7839f00610f261c783930db6400c5528add04462ad41e48ac51aba1b1c091858915510f261c98223156a2a941338add0b122aa4809889510ce16b4908852b079116261c78393044625fc317838d0b1118be36d876120a1162618186830ec20ccc76182ad0f1e1a14678438f84462ad45528add04ca0e4c56f83bb071e2aa41ba87b7112645844af896d0a962b142c48ad90f6e225443383bb0da2099c2d6458984462ad415c8add04ca1ccc3d086290eaa06f449e834b0bda14dc90a8ad4871f0e4c111865115820e3419983d9050f0ab4209422392fe09941c98223050e1d8456e83850f361ccc86c8aaf154a4724a538cab0c5e08bc56a8ad90c123d6c5c8875d044a1b345698ac914ce) (ReplayFast.packedGroup 6 0x1ed44ac834b0e96023c24b849d08023032047c297185e1b0c3da895311e225641c2853b0c6e189c3cf85b50b7e17b42af8c1707da17ac81e406f80762d6c39c85b5017618ec0378953011e304c14b8c2f18360dd43da408f80de254c46888b9007602ec31e8b5b041618ec01b82b90e7218dc24d830b18c214ec2ed9079155a12ac2ab84bf01b20b6c240816b0fee2c9494d809f011e0d6a0b5c297154101be6308b5b007602ec612849b11e218f4104863b006e0ae439c86370c4e1e7c29d85db12424fd444f816b02da0a5c0b7856b0aca1084037855711ae235445d895920f20c2c06c929b154251620b7c29716b600ec05d8c2511e24fd40b6816b05721ce4313879f0a76227c49085db093618f4104863b006e18dc0b7806f0aae11fc46b88d51176256483c830b01b24a6c5508807113a1f8c21084e70ca6116a0b7cb5b00760ae405d863b0c7a309447889210e72189c3cf853b113e0a5ca3b85db093618dc3b9816f097e22ec4ad822c82df00ec2408b5b0176082c01b87390c6e05bc25588d512b208b61858c9882df168447288fd0c0a147c0b740bb845a099c58582dd045a1aac34e8b5b057200ec39c80bb18c10d563f292a48177189c3cf853b086a176c54289af1516376444f8451121e15943b988bd11b212fc25580d9017631ea116c22d0a760992116cb5b05721ce4313879f05ba08b444f42dd96b6241c16e89af18c10c2e2ef83750a610b7660982dd05c30a5c61742dd85720dd4170422d96b60ae439c85b5213608b46098297185e0dd43618c1b06aa1ed45be8959061621d416e422d91e200ec313879f09361b143fa8c61086a176c4d78a8b1bb251dc003890f0902159445e84bf01b213b4116416f950e4d9a087c385278d00ee6308c250a762d6c39c86270f3e126c2ed8aab122e2524296803b120e243c23e88f111b24fd455684ab011a043c25688eb106e02cc2f9856510c605ba256c0d91012027a255c53b0bb610d4556814d0aad075e0ee81d701c6031222ac5f9065d114e1d480830731114639b8cfb0aad11368c381ff04b64d8ca2641038206063205dc0bb11cd111e2d191e6887f387424984e8882709b41bd43f58702013a10dc2ad0826105c0c0821a87c71c6c1d3870287971b5c7c2412d8286264c09643c182b60d6200cc3f7111d001600c800485eb006417a43bd80321562053c019014d0eee00c857887730064294426f803209ba106c019041909f600c827c875300644be43a780321a6a1d2c01909550b5e00c82d68737006481743998032185a19ac019066908c600c8230872b00645d2438b80322c321c4c0190d4507d600c81f486f7006427c436d803237d21acc019161d0d3e00c9338867b00642cf4331803225ea192c01918dd0c8e00c867884270064109430980322f5a15ac01917990aa600c88d284d300645dc422380322eca10ac019272107ce00c843e83a700645d041bb80324cfa0d9c019173d02d600c865c810f00644aa407580322e42038c01921e901b600c89f480d70064488405180322e32027c0191705013600c89628097006486f402f803200ba010c019010d007e5a0801980420e4c11180190376007c3df804f009a29445388a610be2274c02589f10d060cbc30f81251f7608944cc404b93a60064528801f004229842f88393044629c40dd8d0b15020edc15d81bd12ce516c0f94021816a00840358071095a129c29a4021803e00645288021065e17fc1c9822314e206ec6858a8104ca34ac29c87330096274c76a82b7056a26e41998c9b02fa0e92025c021065e012c02681b3073e274c05a8393044629c4132801914a206ec6858a81003e008419785ff037a259ca2d89650a7234ac31487570f3a0aec66b89f113720df419986ec80430e4c1118a71003229440dd801f009601340f881d513a6183c53a401980da006400f87bf0f5600843328cc68043006400f87ab00ea29846c9853b00420cbc228805112ca44748398cc5092e17d45184051803e1efc3d58cc7044629c436490ab13a5008602680190376012c0f881d4803300642cc81bb00a208540f8801f0f7e331c1978269061217b401080710c4229843278a27088632f44ea40198376014410a81f10bda007c3df8cc7065e1d9475889bf14c2364c13489b90032274a036c215150101460e981bb003e1efc0368051009a01c42d989db2096331a0e9c30903a60aa41974309816a01ac038860723c214d2154c01f0376342c025804d0f7e0e84327862083a7012c02681d3073e185410a860b003e364c4e9875914c228c400f8285866214ec0f942158376279482541bb842a0d2400f81bb0f7e1f443b84215842a27c2111c0510b89085600f8a13189e1f541c48a808377007c28b8a80831f0dcc05840ad86ea289200fc01f072501be362852a803f02d40358051009601c400f80ad00de14d45a28a89069e327c2f68a81168a046402885c514e229845138a6b0a2201d2037c0ad003e2a2405790d9006206ec3268223031e1d84037821506061e4458e8192844701b403885ab00f2064a0ddc4df0d7e3632056c0b5004201c4223810915121e9436b87cd04ea4c4a00fc0b5004201c495e8a890bb202d43d28641015a0a142da879f0bd6132c18486d700620464153822304c6007c1828d11079a13345408a710d96294453586c316d5))))) (q (q (q (ReplayFast.packedGroup 6 0x49e04a8cfd008603fc69a803501ca36fc74380711d1a11f406e80251ca6015409e81991a72015465193a30ff63a64122823f1bda0ff47054095829e32fc07f8d3501ca36fc74380711d1a11f406e80251ca602543c98e7702a204e409e8083024e3a042118da708ce0e2c187415187c200d401490eb1b2a382c0cf8047047e27e20a7c0ff01ca50d20a6c62d0c5604e409d80f70332052e3ef8e0080e303946df80251ca63a1c651815b091a052c74c825f020a01c467e80eb197e053409c82e30b5d0536315855d0afa15fc74b8e811a2a205c9ae414b82b6037402a862d0c56093423f814b1bda095c0108cc901d633f465f8043006646f404580bb0fbe03dc09c414b849a00dc05d80ff1b2a34d408bc1e7028503960128e530c52189c0728e8d091a0cf403681171d3232a412b8e0b1bda044472380ff038206fc69a8e7719fa0b6414a859a822300dc314862700c202ec19088b481cb03bc0ab80251ca63a1c02a847d01ca34240108e0b0472097c12b80471d3237b40a08037124a2404033888301a632fc33a8cfc81cb11f40ab862b0c52123c2418e991d02050448e88ad08b24ecc2ae89d71d2d00967438ca30c5618a40ac825d01ca0db41758ceb1d32123474080251b7e10441f583451b2a39dc1d689ed037e33f2012c25d05d611b4316862b0c52189c0128d3501fe157454e8459059a0bbc4578ded109a091c10840259d0e037412e82eb08da18ac3148111197e052c67e84eb0049052e95181279d1a3a1c06e8199039a3a5c2b1803c8223043404e812681cb3a1c02a862d0c56032c07780e501d636fc67e8cbf0086022c01981111d1a11f40a587e90fbe03dc22081991ac50446045815900aa328c315862902223a5c4dd857d039e365409c8e7713da00ac7408d9b23aa48aa0a5c06501d632fc0728cfd011603bc6df80cb04ba0564743814b1c16053469a81ab1d2e053c6aa84051cee43bc71e916b04e20c3a0a7cca3059a0c0c1b28199244a36520a6cca30c5618a423080ff0332157454e830305ca0bdc7408459102e4b920a5c23b1bda052c69a8101236d052e0758cbf01ca33f40778dbf02b2015465181ab1d2e052c73b8651080a0c0c6aa414b83520a546254149891603cc1754147909a2c9431390a9264a32fc25a894a828b11e409f41438c5a189c16c8210828318a4313877b049a1204339413f8c56189c2a9843a826f394c9938e98822f094403640bb8afe3a04024805500c211d49a6409f81ba036c7438e3104a20d62031c8ab104646046ca40618c5618a42ae857f1d0211d422c405b82b618ac313843b1a1e221c236847b1d0e3a0474c80f10afe0c8c8d0405580aa36fc0a18d67029234d40a78e5302a23a3409f8ca305e5015602d80630c56365402a8e5302a6052c0a28e8d1a6a359c09b846101fe3a5c0cc81bf0aba15fc67e8e8100af13cc29240559b2a027c69a81411ace053474680fb00ae01540318061027e328c316862b0c52189c05d82cd06060bb40df81ef19fa0bd40488e990fc21f7c48f88190ce601cc08b40bb9b2a027c69a81411ace053474680fb00ae0154316862b028e32fc07482cf123a1f7c0488cfd037e02ea167d3331d32018c03082a38c52189c33841479b2a027c69a814d1d1a4ccc74c80fb00ae015403180610c5a18ac3148627011a1f8448f8670813f016c02b8055027e328c316862b02fa05e47498cbf011a027c1518d67028e03f474687df10064bec2a28e7a854705e465f8461020222340cc81bf03e239dc67e8d550b0638c204fc179197e023402d806102de213c403809e82df18b431382cd05de05ba116c08d041705e465f4209812236520b7c2111bd905ae07e8d94817703040118b02811f1d94181833307721e42037d0cb042100fe2a8918a807700ec1de803b007e52e401d8c61011e05ac5ad8c9917a22ffc36183a3164500fe01d816b00763184047803f00de18dc57b8c990d861ed41b783bd015e02ec0f8816d855a1fca037cc9916b6189c361806f077a2efc3618b81193a2c42037c95b077a250c5e8403f98c2023c01d803f00de2b340b483bd177d01be0b68c61011e16d4a4b803b19961fc44ae806f0e860ef46c682ad0a1207d4381416d807605ae2f48b450e85023e2ec85dd0e862d1464c406f80de0ef405d403f8b6a1884a4b8c61007618dc7f785e9077a00fc04780bb89ca1602047c5b5292e3f143f8895d00df245464c403f87b602bc77f8d8d07220ab438e8deb1fc20bfc79e82a31fbd00ee630874300de00fc5ad853b0bb638bc38b870f0e7210d401d808f1b6a155a047c38504da176c24d93f711ad01be0378bd0807f01bc01d8b5b1776023c01f863d0c72023c29d87390c4e1e7c14b8c2f017623d43f8895d0f6a0ddc5ef8b7d056e1b847458c2d062e30aa05dc297185e023c39c80bb17be0ddc3da895910ea43ec5be40bb811e09b43d4866d213e2b1ca0a8c0d055a0dfc200408f8bba0b8201fc06f177614ec01d866d16b61ce4313879f007e235c46888d5044223c44ac808f0c860a5c61787b506ee0b3c5ef80bb113d023e3619071185d00fe29d866d0e72189c3cf855b052e30bc361808f0c86241c48188f112b21ed41bb803f17be02ee84f8b7d158e482c3ae9415182e30ac81d8c0c811f0a5c61786c30a761ce42ad855704da1ea431382db05a6) (ReplayFast.packedGroup 6 0x151c20f862f058a0c543b5933680d323ac0018061216215742308d35006a009471880011d0e037c02a824b01763a343ba8c7a80c3009471880551b7e0184422807e80c3000c0008e870c5622cc0308e47137615742bf8e9726ba3a02030c8b30006118469a8dbf006a000474380251c62015431586291d1a11f40308e81026a1164729855d241101860008e871d1a11f4466800308c2009471880610aba369c271894480c33a3469a8d9513823a4c99284d70319000e0cc80251c62000474380df00aa36540018e97038607340e78dbf19fa39dc1f28e7314f9000e0008e8700063a3423e8199004a38c406f8061038206fc73b8cfd052613bc83d80bc80c336540308e8100023a1c0018e8d08fa06640128e3101be01546df8069039633f428784ef012234d405c80ff1022157431f40698846120c743847d033238c406f80551cee0e2c1f281eb108630ec059855d1b4e119c187406180023a1c0018e8d08fa015431593b30ac622b447280b28007009471880011d0e037c651815b00c236fc6ca80031a6a040407f8a9d245a4ec42bb82f3083a3a047298ded009211c41894003806a01846df848d02b606640128e3100023a1c06f805500d2000c048808d19fa32fc0e58d031cee08e41f28e6f08e2199c740406981f601846df8035091a056c0cc80011d0e0154316862b00d233f47fa883f0fbe01240238e811c16118c33380bf1a1901a60008e87004a38c402a850f07aa3a5c0e78e7680c306640008e87004a38c4316862b0c5207040e181bf1b2a39dc74b8cfd13da0a4c02180911d0202f4916880f01ee04043f080351a6900060128e310916000474680691b7e2ec411c8d9500fa06640e081bf1cee33f414980d1012202dc408889d109e21640408e0b04a6093c12a8e531bda3a640a1806101fe34d203ec48b16061184015934b088613440ca406980023a340ef806916061184015934b031901a60cc80251c62036c0008e8d02b60154651862d0c4e01a469a810101fe4ec42bb82f3153a394c166841d049207944238dec80d306640348e810092009471880db00023a340ad8055006a079441f88ad10aa4bac74b807d027205340158d952696023465f407d82b618ac314855d00c2116422e8e9900ca13cc0408cfd1c160954356406980023a340ad848b00d1000624580251c6201540888dbf00fa049c000812f02b2394c098813521523a0209ac0db009211cc65b4131997e122c088807d024e00042309434802f18ac3148473002d04be230802101da0632093c035006634d465f8155022f03b4010400180023a6424080251c62092c0cc807d022236fc06d848b025e3a042118117026200840738cfd0086171a08bc05526a233f40219344800304446df80251c62328c08b80011c1603047408127025e09241218e531bda07f43228c4107f1049e6518629006a00dc53681271a6a37b4330802d0cae4e32097c0490332036c02a862b0c5244fc3f48845115a11642ae856301fe3a5c69a81cf1cee0f9437e4127806e00cc6f68ced197d030621185030181000611e8000822f06640128e31022236fc06d8055194601942398e810846140c0608e0b0102215470040c1a662198c10084fb054d02063168629024d01f60128e31022236fc06d80550c5a18a403e8081047203040cc81171d3209842ce8e531c160fdc0f5883f10aa049e114828f052239dc0e58cfc822f066411c80db00aa12040008e0b04a6394c1fb81411162488a000c19901b601543168629000233f40e58e77051e0f94114885b03d50006023862d0c520a44114885510b21fa44088001016d030611c808100fa04446df848b004a38c4316862b026a04ec2308d95004603dc0838d35022e00d4729836d16da3a647058481008e03041138cfd023702443ef41118916009471880550c5a18ac0ab8bb101e208e46ca8111216238a4230802301ee041c69a8035022e394c1b68b6d1d32382c2408047018233f40688091178d045e69a8023047218a431381171d32096c2ce8ded1c160b642cd8291018233f208bcd35004615746ca848b194618ac31484810282247448f88ad1036213422c90cd02863a047498ded06ae134432441119b2a08e40ab80251c6218b431481c1037e39dc67e80d10526046c4088859116208a470582530986394c0a08e98804b18b43148025091603cc0978e53022e36fc0ab8bb1016a342411c82571d32382c6f681111d1a050448e891f10aa21341158143060e34d473b81c108c104460888ccc822f00940978e53024e03fc69a813d1d1a0f0411c82571b2a045c6f6413d804a04bc2cc8e530dce3a643ca8624824f00940978e53091604440938e8c822303cc0ad83c1016a342411c82571d32382c0888dec825f09740a44127804a122c04a855d024e052c2408e99016a04c4097813c82970154059413d9a6a009402a8ca300ca11cc7408ce30846140c74b813d1bda050c426884110960d4467e413d8846140c97484c904e9049e01288ed12020504072c6e71d3102562ae80f300aa05541cd80b5004234247298e990472095c7058ded02223a34038c77b090207a40a04025804a394c0728071012a15746df8e871d1a11f406e8e8d1b7e01540598c3b15d902560728dbf1d0e037402a862d0c5603fc69a8035012a33f4021812701ee3654048819d0295)) (q (ReplayFast.packedGroup 6 0x189c315800300ae3a6423d843902f232fc25e802880af058401c849500ae020474380b51c620254729809f1b7e03c402d409f8002359c0228055079102560408e870f16204a040c6270c56000c02b806f087101fe743806f897212dc65f81871d25016e19185b280af0584316862700ca017c23b846f1d0e3a040048dbf009203c442b85bb004721341078dec801300046b38061092a002467e8b7b01ce394c02e88550e4d00260b080b51c6212540008d6700460c946438e530012382a011c62d0c5203b465f80231c160a4428e8228804714bc0374003807200046b388a91142228c455885d180e210441180031b7e008c236806500be11e423b847b08de3a347438e991d02015c718805b1a6a017407380ed19fa32fc0d18a79262a0a442718e0b00df4e9c016933080b723a40008d67008a18b431580f900b61f7c0cc81a30112030c67e405d8002359c316862902c20c946438e530982382a02dc0011ace4abc00586fd059a0c749998e5280af008c23d8e9908ee1b9c7434023800636fc45088e90002359c0118e8d00c6017469a816100ae036c06e809f1c623a1c7058d95041a178c729405780ba34d401c88ab000636fc03180231d1a228c42080011ace011402a80670472015c71882490496090c7298e991bda1e2c177926507b6078a02bc0011ace011402a88ab0072019c11c80231d1a017469a816111460d64743805719fa332424a8e991116091c7058ae91bd9015e0118e8d00ba34d40b088a5100e2284456803900de3a0402b80eb00b501be315862900fd017601c88ab000636fc0118e8d1146210445088e900ba01ba03fc4eb08ad01760018dbf1152214c02e80db01aa03747188cbf1d0e0834729814300fb09fc6f6406f8002359c03186f70aba4abc411804500aa019c6ca83e70dfa0b3418f83db0bee394a034c249049604da031c0011ace01860cd8d94808f15a41734023807222840018dbf1b2a23a40008d67008a18b4315891901fa31442b487df1d2e3a040448091011a33f465f850b01c20312001c8a10072008c0018e8d0aa6004c69a4003914a201c0238e870006038c0748cfd00b74b7465f4003808e3a1c0b288a910ba012445088ad007200046b3862b0c52015c740930b08ae3a5c27184eb0006429467e4057915622a40008d67008a01543148627090e117c11c806701a6037c67e8e31020a34240e982571d32382c72983211bd9011e0b288a910ba012445088ad120200046b386290c4e03c424880210b66333411c876f0aba19cc1738e991d020e9c6438046809300046b3862908f211dc23d846f1d1a3a1c74c8e8102ca03c42ce83a7008f16ec021ce0b1ca6337c6f640239156208c0008d670046462c69a4023914200e4009c0011ace0114316862b02f232fc6ca808d01fa1f7a001c0011ace0114316862b038e365467e80fd0235000602a862b0c4e000473d80131a6a040407f855d00463a049168e8d08f2000c453843a8007004c69a810100463a049168e8d0006000473d854f005305f474940238006004c69a8461037e33f407f855d0332008c74b8d95000239ec315846f00ae03341054013800636540ab80011cf600e4316862b01f600a40cc81bf19fa010c04887df0fc2228440781451d1a004c66683dd090e3a1c9ab8e808027000473d862b0072000c6ca80fb005206fc67e80430c5a02443ef88a1028a3a3400988b70c5215742bf82e71d0100a60018d9501f6000473d80550c5242c42ae8029115e0b9c740857f1d1a154c8d381448053000c6ca80fb000239ec01c862d0c56228c0a28e8d0afe016c740855500923a4c3f08025811a060465f40238006055c0008e7b0c52070c4998461216226ec7408d350aba3a34239824125ae04fa001cd95000239ec0118e8d08f236fc0018d350aa604fc8d191808007000473d80231d1a11e400180550c5203fc2ae802919fa072c73b802501fe36fc02380db01ba38c474384850129011e07f85850b16000c0cc8dbf00aa328c3168627153a0b34181841d05ee37b41728e5307c2091442381ea805303fc2ae80291d2e000473d80231d1a11e400181991b7e00e402a8ca30c5a18ac3138043019e2a74166830300ae3a042c5858505ee10741728ded1ca609140374029800239ec0118e8d08f2000c6df80550c52073467e81ed1a6a03fc2ae8587004b02cc74088e5115a0902011c0031b7e000473d803900aa056c0118d95004a3a5c0e68cfd0086033c048814c804b056c0118d951b7e04e4014802b000606640008e7b007201540128e8108c6121c27185b719fa072c9a880bf1cee26942338e870042170423b80dd04724d1402382df1c15009602a862b0c5211bc1ee8e871fea139c958883e8047000c0cc8dbf000239ec31586290c4e15742be857f1d2e3a042378241115e2274451881111fe10e425a8d95004633f40e58e77004a1f0430240259d02138c27384151d0d008e0678680800736fc0018e8d1376365474b81a1065d000e2308d35000239ec23c855300c604fa000c00308c2000474380251c6218a4313806102ae42c4714810700d2241442880231d32092c23f86708047008c014802b1a6a328c03e8e53072a09240a1938d1bd901a600180611c52041c0118029005642c40ab8d9508c234d4651881f00d23a6403e8e53072a4e349678dec80fb) (q (ReplayFast.packedGroup 6 0x46b385670ad23a5c2c68e808067000c73d8019006a34d401b8ded006632fc0128e8d01da134c3148a6d091600046b390a91612263422590f31d02012c5808e990ad2394c33d877b14a90096076848b02c22c240104019800639ec0008d6700aa328c31486271d0e0064746848d007236fc06e8025006a00dc02c8a6d1a6a37b40b08d950336012498d8ff50aba210c2d788b10ede35a474c87850cae0f7a024c7630ed616ba023c55d18ad009601c8dbf0002359c6ca8e8701ba006474680031cf601240468cbf008e206c41980250bb24c6c2ae8c570321009601c8dbf0002359c0cd8e8701ba000c73d80191d1a123435386f30dfe3a4c26b8187264a34d47409181004a155c033856d11a223c484d85bf1aa205cc72980530d5101260008d6701fa0114316862b0fc2011e42080391b7e00046b3819b1d0e01547fa4039800639ec00c8e8d091a3a1c0008d67008a0154316862b02ca365407e8039197e00cc06c808d0fc21f7c401804719fa038c01082390fee11c498f8c3f1d01011e0008d6701fa06b4024403d8002359c02280550c5a03f401a862b06aa024467e8113103222b4044862918d24b1c0cc8e9711364d3c271845d1d0100e60018e7b00323a340c08e93091a00e4694942b1b9e48c42ea8b688073000c73d8181099e371a012c62b0c522dd200cc0011ace05ac00c8dbf007a3a1c01c8d95008e34d4030847d0002359c0d781ad1cee33f401289c11d25009623e80011ace011402a862d0c56196c7298a4111ca00943ef404780c211f40018e7b0002359c02a8d95035a33f400988e518f629040234061806a00cc1058d34807300f40008d67007233f40d68d94807b00046b3816b1d0e00646df803d1a6a01bc67e803900c208b46ca40398002359c2b380391d2d01860008d67008a18b43158821104e01843f0406f9d0e00646df803d1a6a082402480618066082a024c0d3000639ec0008d67008a0154316862b0fc2015c41384e309d604a4740855d1b4d00f60018e7b0002359c022803501f2012474b803d0aba15a401c8e8119fa369c06984e30412015e316862b098d00f60008d6708fa00f2024c0011ace03e423e80031cf618ac31485670dee27cc193882b1d024c9446684b513de33f43bc80478eea394c4a38e9880333a1c23e80011ace037400c8d35008e3a5c2b381a70091011e0018e7b0002359c0238cbf00c601242b48e8100ae154499284d71d25015e000930f1acd01260008d67007b1bdc01e882e808f00046b380470092068c67e8039007901260008d6701f200d402280550c5a18ac0f2883f11d21f7c37b808b007233f2023c0551092018c0f2403d80aa111200cc0011ace018400c4039800639ec0008d670aba15a49618e808033006474340298c5618a42b484588033037423e826500e6024c01e8599000639ec0008d67194615742b48e810906108c601922914b244f497a83410cf5000e3158627000600647468479028a10e469a807f00323a34313862b000611e421d854f1d26051469a80011ace18a46ca80fd02fa36fc031803900523a0201cd2d12366011a014c02900060064746862b0c4e11e421c84b50876153c74980011ace365407e8039008a18b45ea84851a9233f429a8cbf012203cc3ef8e31100610da014c00300323a340a28d350c56189c23c8439096a10ec2a78e9302fa36fc03180011ace365407e862909c600547408bd50a0233f474b856721ed0066001862b0c4e00a469a80571d0e124400c8dbf02ca03c40248439087612d42aa85b30b563a4c90682ae8093015c7438491003236fc0b280f1004208e40148d3508f611bc0248e991d02215c1d385bb109a394c0a18dec8033018c02b8e87092200e40008d67008a015431380191ca6059c10685b31c621dbc3c580db1d3211ec2cb4019805234d400180011ace18ac31380191d26155421d888722de31a423d8e81061a157474c8a6f1c15006602b8e87000618ac313806f197e006425a843908f63a6403e83f70dce38c203ec06f197e006425a80550145006606a80571d0e00046b380291a6a03e401c801908f611bc74c8e810dce2f547188cfd07ee10cc380406f863600a469a80571d0e077c248803900aa13546978d9509c601f400c847b08de3a647408bd50dce33f45048518803300046b3804500aa00640378e31049a039203ec6d91946036c0678e3119fa13fc205406f8002359c02283fb13f1015e0148d35000618ac31384771a1e10e42aa84b91d2632fc02b8e53030236fc03180dd0002359c6ca9225259a0c7c68b40678002359c06e855d2635015e3158627000611dc21c84b9197e00a469a8d0f0aaa3a4c02b81811b7d015e0b38057266a3a6202bc0dd0c56189c0018477087212e465f80291a6a00e40008d67008a015431480570ede4d84125824700fa38c202bc0dd02ce00046b3804500aa36540cd805710360f9c166806710861fec11c834280cf1bf41ed834680af066c02288410fee1bf411c83db068900a600180390c56189c02b8e9908f610e40148dbf00de394c03f80011ace011402a86290c4e0834718824b01b6019c492867080df00a46df862b0c4e000c02b8e9908f610e40b080390002359c314824d013e38c40378e87092203cc1ac8d0904ae382c6f6877719be19cc492885e80b716ac3b285b28053) (ReplayFast.packedGroup 6 0x4e16a8cb880171c8c38b85910a79002603c8ed08007095c0364001801234d40058e8d006a004c0318dbf00023a4c2a88003197e00f46ca4003801600dc74640018032000c73d848b0026018c6df84d101e214d4271800b1d1a00d40008d67001234d407c8033008a18b43158629030232fc00a80231d01005600c8501002e3a5a009c62b0c5a00046b380091a6a03e4019804500163a3401a8821104e1f8400c86290026138c00a8e810a0a082467e40138c5618b40008d67001234d407c8033008a1f8440d800b1d1a000c73d80190916334465f803f01163a4c67e84d1270d002e0048019004a00a40098cfd0016000c73d819708290096014801319fa0094740800b197e000c73d80190002359c02a92f919ee13446ca81c71d26173c74b40298032004c67e80251d02002c65f80011ace002469a80f900660114316862b0c52138c2838e970ada008e22e88af00461f82009c0251d02002c65f80011ace002469a80f9006600640018e7b008a18b43158629019a022c3f387e110ba22bc01484e300ae1174009845700c6049474c80651b7e08ac0b280f10986382a014c62b0c5a00046b380091a6a03e40198045001632fc04587e1104e203c3ef80251d02006402a8029005a1bdc9578a790aba113c41e821f1c162ba46f68069048a38c41068e52805b00640008d670066002469a80f9001632fc022862b0c5a022c3f1880700c636fc68092f8805318ac31680011ace002469a80f9006601140058cbf01161f8445780cd004a3a0400c80031cf618a402b845d0026018c2ae8e991b7e085434884a8804b002c65f80011ace002469a80f9006600640018e7b008a18b4315842311963a5c00b93110aba009467e808b03722582012c029000639ec211800b197e00644658e97002e4c442ae80011ace039c9df84b5004a06c46ca4029801632fc00c80031cf6108c4658e97002e328c06580d7019a4efc7188cfd0992025c17d4025801234d40008d670dee209c5928042802f00046b380091a6a03e40198019008a138c2828cfd019a022c0dc8056802718ac314847508ad002e0018e7b0032134c0048d35091600046b3844b002622dc417800b0dee018c6df8165069e085c2d9400b8032000c73d800b09a6122c22581091946157431985a904f64eaa009c0031cf600648548e8100163a6423a862b0c52115c2718cd0801700640018e7b01da002469a80011ace328c1418ded0026214440f800b05b2394c0b383308027002469a862d0c4e1a348eb8e0b16ca394a004c0031cf60064245862d0c4e005c0148009197e134c07680252696112c6f6802b27d23a94107914f00b900260018e7b002e058400c848b0002359c02a8627005a0024718820d01e602d41ac8d0904ae00e47298e991c1637b442b885d08ea0c34426882d1d024b2c9e182cd0aba047c07b812a801300b402f80031cf6005c01980190002359c0048e9908ea3a042119325119612d474b804310062c940098841065236fa021c0a1004702346ca40098052005c0b080031cf60064245862d0c4e010c40a80090042017412d802310ad010e016805f0052000c73d80170066006424580011ace0114316862b10ba214c02e80f101ce36fc67e80630116010c41f800910221f8c07b93e902de394c1fb81e28013005c016805f005200640788dbf00123a0403180e719fa000c73d81610916328c98a8a7909e60a4474b8e0b18ae3ff402d857505a21e1410140438032000c73d848b0052005c42e805d01ce33f404580f11b7e018c42980330002359c022862d0c56301c3ef8a7901ee0a449f48e0b02de0b0a016c029002e00cc0018e7b0032122c0008d67008a01543158629005a22b442a80391c62035c3fc890100863a6402e80f11b7e0024740804708b1010e01482a28073005c0b080031cf6006424580011ace18a410680f306b2342412b8042805b00a400b8033000639ec0008d67008a01543148627123a1fa406a80d71b7e38c419e8ffd1d321dbc3394029800639ec00b8161003208e41ac8e310492092c1218e531d3237b4323886c802f00640018e7b0002359c7468035005a32fc00b8e93257e3a04239802902fa22dc6df882f12323652016c0350032000c73d80011ace42a40bc8e811b7e365423985fd0051005e2ec8019000639ec04e80171bda00b412c8038805b176404e80171bda01240018e7b0002359c651862d0c52394c0258e99231e191c016842708460ba43228e81053e11cc0148c41116a382c42e84c0809700d402a8070809300640018e7b194608e401c8e53049a092411f8e991c62382c8c7802b07f900e60af91b722be064a00bc0031cf600642458017048609147188e5301e60e6a00bc03500aa005c74c848100e2394c01c88eb269100e601980031cf6006424580011ace011402a913f18ea032c1cd8e30802f00cc00c80031cf600046b380450c5a18ac31480391ca6005c6df80f102ba130c6ca8e0b01fa0234a1c8cde802f00d40198019000639ec0008d67008a0154651806301aa005c0968e81061a03047054039806a00cc0018e7b0032122c0008d67008a01540af83a7064a02d46df80cb1c62018c00b81e51d02051c42040379b2a00d401980190002359c022862d0c5603f404687e1104e20840cc81b1035a3a5c9cd8cfc806b157400c80031cf6)))) (q (q (ReplayFast.packedGroup 6 0x17042f088f9019d0166820903f1fc63f047b080d3022d000e382861b013a12ec0bf80a50006075a011c02b0de203bc0e9923f091a008a021c00d0062348c0f88e348057098407d878b264e00349bf81f71b2100360b2800d00564cb420393ed0de100ae203800d1b221b5c1d3820d0dd5003600680428047350c9f7400d82ca101c015802313120254006806b05ae0964080404383c2101c021878b0de205940fd805907a1010e2038023012a4362015c0230306101c0bf807902ca07e404a878b0f06196c2e18085092212340ed82b5157e2bd49b4812680471e2c07880ef0de1004e18180430f1e124419a40038382055c0f7832303f60da403181c30332338401180a70eca04b4670815706462afc28980631dc6355407c8a9d0b4a000c2e09039036e004c5a4402399c2055c1918abf0a26018c77180230eca1d8c3828139005611ac0738157027203fc162827f0b823c0c7b3805d0135008e0ab80630646047c011812d8606010c3c785a503a5008e6aa82ab0045047e013842f0606039a053cee306462afc28987050b8240e202dc38d06060ab49568d6102ca016c05340c98d1225a4623404f95fe23cc69e404d87ea0e040264011898a013c9e68010809f013c1bb806d8faa2d6a027c04f002203241b7806d077a0272064c01100620f34197811b0dae0dbc3d983db0a66529c1ae404f80220ddc3ea93cd06de013c13485cb16b62d0c3e38f8480231f54008837317a1004600883db073900463ec837300222edc1b78af3015e42dc2de86d7178a024c5de8761060a25cc33f8b6717862f2c0c982250bb204b2008c7d900220dcc5e28d1f01250046008837315e610ac2ef87d90606024c68d8603060a2d9c5de8bcb17da2f0a008c7d906e610ac06485df0b320c0c00e830501262ef45b38bc314fe15042f780110ebe23d45e588df0add03265e28d1f019216a200dc11b0f4a2bd400d811f0b96027208fc7a50036046c36b87cb15ea168c11993cd050215841de84fd0b46047a040c627010100e63138731007101ee041807b0b4e09f2097c9e1179500b60168a14825b0a7453f412b8d9a04a61ba87350572086208dc761072504261569312820f0adca22408ba13a022a030c6d700c1022e2d4808b006233340f0810728e2022c0848129023603fc0ee4129890e12540c5411b8236333424a81e102fa186c38a8abf0ba9042608d810702fa315c0bc9471038e3334243849503c2138408981090c621c1425d411b999a125462b817903c205ec08c886d0235049e38284bb0225046e0fd828a82272f6c61287d5016d041e083817b055a022c14392ad003d041e156815d0952041a088c01f050d022e0bd811102264f3c045411789d605c2045c1110116044c19e815d02f2315c11882ab022e0a2c6c881190811045e24881fa8227022c19e811128e2072436b90d909521ba2045c11128e207140e4808b26c60ad2045c15d02fa05e462b808b0d162424083408b82ba041c04584a882230ab420381130222011615681f5008a1282089ce5b055a057400b85b0822305742d841098ba216a45f08ccc820f018c2d8410586660a1a080d393051a408c52e86eb0926045a07ec16106b103ee24a8167004103e603183231aaa1e5207bc3051b2103ce2c983a50c3903b614b83a081d70a5c3ee40e9852e1db2073c2970949039614b8d8e81c70a5c64740e1852e0bc206fc29725d9037614b8b6881b70a5c4e440d9852e27aa06bc2970f2d035614b89c481a30a5c4d540cf852e322a066c29717f9032e14b8c7e818b0a5c5cd40c3852e2d62060c297192102fe14b8c98817b0a5c5d440bb852e2f3a05cc29718e102de14b8c22816b0a5c62140b3852e2c82051c2971651028614b8bd8813f0a5c650409d852e17aa04ccc651afe14d204bc2c9005d02560e490dc81230574014408d82fa1752045c3230dd502261b8831d27064552043cb5d1969020629c873700710176448805d1eca13cc823407f809e38bc2e5808680231d6c008407d8f361264891854a80e71d941dd40719c52358c20d406f995a175a036c2c117250136160913106061ea41b3836b239209a435f804d0f8a0a7a034c0e70095019e5b78bff15fa2fe45f2838317e5019630d81330061018e19186f08067122c019406184621bba02fd17f06bd017627784e71ec5002e02e826d001642e49e6836b00c60f340328297021e017c03080450e210196136836b0e1e1ee41368063217207042c790b900c60f34136836b0e2e4f340058711278e279c2264063821e0174074800b279a09b41b5805f03f205940d2839280bf058c607400b84da002c1c9836906d6101c0d2400b80ba017c0b280e904da158484f8b0306d6398400585a880c3096c0dd405f84da0dac387871704da029c1b4405d84da0a2202ccd591aa9015e11886ea803b3bdc3b3801c80ab121434786f0809b17240264053a3e651ec378404b818e1b6404c4017802e07d436b8e1c809315242164017855a012401883ff06761b5c15682cb0dd6005c076833080930e4420d404786fa0a1a022c70f1575010e1818452807f0e14209403d8e1e080a01cc7a1162900de1df8298802f0ccc00b40358a1a0d42019c4d30c6500b61568df680530ab48b44025a79a0ef2011c2d709e100663ce8318802f0ab43c34015834a1c3c38b833d0f1d) (q (ReplayFast.packedGroup 6 0xf2c136838517461ea402a801b247e0184a35804b065e046c387899701d9002e17c8e2f16864f341c98385007a0724005805f002900f617c803f1c5e1c5c1c993cd13ce441c8cb803d045e1c8c387802504da1ea402c81d500ca013c0d2878d13b235fc0ff8a010912043a02cc26d070a2e8c1c989970732013e04e83850ac24f349f48190809302dc02483db0226008c024801104ca037404e873318320e4c86c8309006217b43ff8c1d15c21ed43138c0b12b2254c00e8cf318920cbc0278c15075601640928237168d01661cf82650e66008c06e804900221e6ca23805d176e0e045a3404980b20124612405981462f6a00fc37d072609b47178ba30e2e0afc0ec864b003d006e27e801a80ab0b2c37584311cfd01263df811300b20cbc02487bf00ea0df4156839304da158408a8ba325460afc0538071003e1a3c956805526da276431181b480b3012484f805a80932edc3df80a5009202b405e8b4716ee044c60582ad07220c5c60f8059182a0e0c583405998161b3c1db8759016e1cd41ba80c700b20af429b896507e23b1c3e18c19065e17b4549806f0d7e2e8a063c0b7076e17640638965210232ca063c75907e23b1c60c8175065d02f619b80b6815b02dc3e980930f7e044c053c2ad0db21bbc4d6843f0722387400f81f50d2d029605b805b0f7e000c19b405b8f7e044a001c2ad071a3584021805b03ea000c8f44099872205b2044c7a70111024636b876112e501de29f8c8080a3129c02840758726011603a8403080e011203ac19906fa0da414382ad00ee105a023c37d008e0e7c9f34047873e011c1cf82ad081a0f8c1b4406981b602fa02fc2ad0549013e06284c506122e540278023065e031400886c316fe2e3c3a38264809f03141848b9521b2184c2f6804f004600443988b7717163adc5c7404fa1b2186430987a50cfe127c43084a309ee103a026c01109e901265db82b91655008e1c98023009a01d40d28e2e8047162405382b101460134308832f00ea1b5c3d287c507260c243c8880d0606039c1328023012201a402f8049056616e40278189030a19dc09083fb0a9e02647d74069865e1bbc03485b9076219da048c2b10c12029c011860d0726184436b846100921bbc2d1813a80931b5c3d2804905020ed413b40498f4a06440c683b50815008e051804d056201d41c987950d1e183430884470046055c030402381460ac4308860d088e18241c98309009a01d43ca87c504ca19f48d2880d014a1e94024832f0baa008c2b880910159012603a82b1009a1f141c9880d0c1a18243ca867d234a01240d280a50f4a0ed40be810b017a09bc24440bd81460ac4308860d088e0b2a052c04d00ea0292053c04d00ea3814052d3770725013602680a3802e0e4a04cc0990346028a04ccefd1e9649f479c404d814a013203bc9b307c5013615886090c224824306807500ee013419f809918ca03e486e815f018e029a03bc077072502b605680bd01a615447e48feb035a3daa069cfc71ed206b47f440bd9e263ddc0d68f7c815b0d4c05685550a9e3c5419c8f8c815b28ec2a98f791e2e06b47bf40a7814a0ac4308832f19de0e4c18482650dae01346bf844b0b72155409083b51f0902961c986d7094e3e1403b4089865a339c15340758dae1e94a4385a926c6427400b8d1f28e2022421284a700ea1bac1bc80fd0c6a09e40c640758112109436b94870b521d8401890d90f4a1e14052836106c601d414f40a58dae521c2d4801700ef347c03b40898dae521c2d48bf1213a242490886d7290e42742d48bf112120c24a15846900921b5ca4385a9002e347c01890d90f4a1ba41e78f850966173404482d0814706b47ec4023804628142b8408380fe0e14136837b0c3a38bc39191c91746158471481f928e2111c07980830852119404482730ae5012e3d4804a811f023c06140a1972e0c5c5b7408f80da2cfa02dc08f00b63b4204fc6c71245016615b8058812f1f545914089858e025a031c2b9011100260048062807b1c5c01e409b809a165203fc38500fd017e156805e812b0f1414d404989620122045c01700ed0216369821880f30e4410d406b87660e3a031c2ad1ac1017629c920a80b30edc0564043871a041201ac4a71b8e0e446ea848b24420442016c7570bf500a60148b30805703843e14029a6c608d2013c1f1078e4f9a011c035180900865cb8b8f018a2cbc5c58b7f15d604ac5b3400d817602fc1db80c4800300042bd40039cb607c40018403008a00b2003c00302ca100c17a8abc8007000c0f08007000601e424880f102ca008412c820d0201001e00680030922001c8d0400d800603c40b284910042096410691e7081a0402001c02b02ca000c01486f0800700ac001800d0b4a01ac378400d8006001e0f880f68007010c0018d910006468415692ac800707c401587890de203bc0e9848d2122059412e845f0b8a0a8401380230f06010c006831b0b3248fc3ed8b430226000c02c85d903060604291820703fe0a7c29b805d00c603a400380ce80c7027c05e80a31732028202ed183000e099202cc02b0de2010c089800d168603bc0e9848d02ca097422f8abf011617542e987230bda070c0e3805906de05fc1cb805d0b821eea02ec11304ca178405f80b3018602ec65d80c080b316d4089819504fe0bf4073805904ca) (ReplayFast.packedGroup 6 0x1e2a18e05001e005c1a483c30726001400c8011000e2d6a008c00f002202fa00cc0010c6e0e4c2a18019003e0cbc00b83490eb20074010800100921b143138745093225a434480b2803b003c1328001009210d41e183930c6e001434f80030039007e0078393000a007c0018b2e803f03141328017000a0dd400f916112be152c1548048803f003c00b80c5173a00263db8aea800f150c3b282130086002475881f7011a001a00bc393000a005c1be8027065e011400f4019a8561124225922910e2276200bc0170552001200bc0170032003c1e18005055a012416680bb000218dc132869f00a610d400ec3d900f2411200cc00f000a0ab400b82cd16ce2f44000863703e2029c04c831715e62ef40558bcb19620e0c5e14017801e00140018b368017003c03b8bc480030e4c00580008023404c591400b800a0ab40054001801e00640028b53191a2e543ac80170002004463c80a7050a30f2008c017000a004415487ff1636048c5e481b3003e060408a4001801e001400c8b95191a2d4c008801d17920dd43d780230722029c1548c3d00921b3c24c80011635008e0088c790bba099200ec5d9000a06cc81280de8033003c0018004802f003c6468005008e0edc5e440118022033a00ac00f065e01a40b4826a8023001415683930017042408c8e210066136a002c00f1b2200445b7801115fa005c007800507ae004457e8bff065e002c5f9809512ce31241e2914d070e0adc5d78de3167d002e0078005065e004457e8bff0016005404d8baf16de099c00c8951210a2f9200cc00f0016005404d80110082024c5b78afd002f0874112822f17f10056007801117fe2bf4002832f078a03340058b3f002a2ebc13387b722c225b43e98093002e2f946dc90870092176418040178c023b1c0de80a0802b003c17c80058016001400a807f15250056007801116de033400b8b3f0e6a00545fc8afd17fe002c5f98067003214dc8874005801e004457e8baf04ce2ffc00a8bf90eaa18a436880cd001600145f2801701ce2cfc3db8937112a17b43968ed90091005e007800b000a00540088bad00e6019a00ac011175a002c36a8015000a009200ac5e500a100460078011003a00543ea8c92802b003c00e800b0faa00541e980170125005636a80148023003c00e8097003a002c011854300524814549910f00921acc1328015002100a600782f900160074011908523c201241328011801e1b1c31480110a961f544a98bd11bb63112011c023001600a4002c60f000900a600782f9001e0cbc00e80110faa31cc5e880371739008e00e800b0faa003c0118bd118e6311420c8b9c8047003c36686290022008c1118d590092098c13286c700fa1f546224023801e01b400780230faa31ca011c2650e6a1e6c29c8b4d0faa003c5ce401d801e002c0598d91003a0be419593cd00fe2a4c05a80c5002e023c05c89e1018100760078d910016007405d4021a10a02d200ec00f0166099c05f83af0da203143ac82bb002e0304058822507de0fcc44040178daa17141179211133605dc24280890461005603f8f848017003c6c8800f002e002c1a485c1002a2bf45b7800f17fe1d645fa801d17f226dc5f2826501d619a200ec00f05762ffc3ac8bf5019a18a400e826501d616b200ec00f17fe2fd4066804d0f6201ec00e8d9f17ca1274064401d8db226b43ed832300ad0056007800b002e005405f80b3003a030406282250fda035c36c80b107de01aa00ec00f017e08bc4db821d01ae1fb40624015801e1f546408265001e005436a801d188a2c8c00887650bba2fa41c48c8c802b003c00a8b22803b003c59189b7002b324c0c78b9c8017003c010800b002a2f4200bc01d002e00860058bae802f005c00e800b0029007600b8021003a1f5405c80e301661d5c623826712ca42048aa80c4803b008400880b901c602cc06287ed043a0072010c00f069217040668bf317ea2bf43ab85410be21b443e1896712ca44748408ce50f6e012459f81f317ee00e45b7401d845e0894060401784ca003c64080bf0bba31cc5ff800b17a212bc5ce40158faa02ea007c0230726005c00783050016022a009cbbd06ea2d22007c03121b217b418486d700460e7c00a8c6b003a02440e88013001e0084012c67d0b8a48442428b628043012407380210052006c01280dd005d009615d80490d5220940128b1715c60fa4059402f912e45843f8895f19b61bd42a0809f0171003e07380d90cfe0084014800f1ab60434017400f804200a42ec8265001e2c5c57e84af0165003e132874f004200a415d80e7104a224c44b87f1007a00fc662800e807f319c0408c78807b2fd40668bf317ca2fe459e8084805f0aec01f802f007a2f9201fcb1715c62bf458c80b316361d7c39a85410c4e227c4398106807b1b4c0178bf5019a2fcc59f812917f100be13380b116aa030439a806280532ebc5e18af3166e04bc5de401381221d8436b80230026012433f8029072e024418187610f4a02bc0548205031a040c08e802f087a08c42d580f50751004e25a8397013a06440c9811d01560c8c00986e8804b033c61e8b1b17ee1ffc043401b896a30e40658c79171e2c6424c86d30ffe1ad200ac3cf0046002e1c9826d070a2e8c00590d928d60f2c36b811b009600940418e2f0726002c86c86d7004a))) (q (ReplayFast.packedGroup 4 0x1400481f1015e003c0008637000a000c04c4009801e001c0048349001a002c04980cb190200141c88b1907b200440018b508023003c3ac83b706ea24dc73c8310801b0994007800905760d2400380d50002189c00287370a760c3c0068759125a24f44b383f1002202cc05a834d29720122008c00f001200343ac8349061e001c06a853b0576000439b8627127a259c1f889590d4a001436185dd0f6a000c0538012801b003c002800d03e2000435285270075003600786a500120d240038001000a0f64006804300750036197853b05761d644da88e1002a0392004c00f000a09943528003001e000406286c304ca001c5c785dd173a18dc59783750a42254c84d8008800f003c003800500060e4a003c00f000e005c1a48001000a004405f80b901861d5c1c98265005a0034053896701a200aa008c01700220ae41ba800f00021b0c39880050722005c1a482650552012434f854b061e41544ad826309b100460078007000a2d6c5a78393062e2cbc0538b5516920e0c5714007800a150c0038e0521a9001e00082650726005c1a48005000e22541108011009226bc1038019055a003c1c8828d0302226200cc265000e22541108001000a005c1a48393002201244d782070a8600641568004803300141c893c88023003c2f283d90069) (q (ReplayFast.packedGroup 2 0x11544b291328017004400580048023003c132800d0bba00040028393000600ec0048627166e2d9c6608759069623d4a5280a717790036002800700122f14005c0010c6e427c197807503b1002600780090092001c1a4800d0016024c06580010c6e00140018b51014e0dd400d4009800e0d24006800b0126) (ReplayFast.packedGroup 1 0xf001a002400380d5000200141c98265000614ec01d800b01760314061837d004e1d6459680b3065e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38231 : (runProg 6 (evenMask 217) (s38231,get4 s38231 0) p38231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h86 h87 h91 h106 h112 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38231 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z7479,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4422,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1634,Z5638,Z1634,Z1634⟩,⟨Z2421,Z6394,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z171 68),Z3577,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1116 86),(R (R Z4668 u48 48) u112 112),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u4 Z1838 4),(R (R Z5822 u48 48) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2699 120),Z6541,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3756,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1342,(R Z5244 u87 87),Z1342,Z1342⟩,⟨Z2008,Z6064,Z2008,Z2008⟩,⟨(R u57 Z2927 57),Z6852,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4100,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1532 78),(R Z5463 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2225,Z6218,Z2225,Z2225⟩,⟨Z3087,Z7078,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3418,Z7614,(R u65 Z27 65)⟩,⟨Z926,Z4466,Z926,Z926⟩,⟨Z1680,(R (R Z5690 u48 48) u112 112),Z1680,Z1680⟩,⟨(R Z2451 u112 112),Z6432,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3632,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1182,Z4731,Z1182,Z1182⟩,⟨(R u53 Z1891 53),Z5868,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2727 53),Z6574,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z493,Z3795,Z493,Z493⟩,⟨Z1398,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1398,Z1398⟩,⟨(R (R Z2051 u48 48) u56 56),Z6094,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2943 121),Z6907,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z709,(R Z4244 u87 87),Z709,Z709⟩,⟨Z1554,(R Z5496 u91 91),Z1554,Z1554⟩,⟨(R Z2267 u48 48),(R Z6270 u77 77),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7185 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3470,Z7755,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z4563 u48 48) u106 106) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1750,(R (R Z5735 u48 48) u112 112),Z1750,Z1750⟩,⟨Z2582,Z6468,Z2582,Z2582⟩⟩,⟨⟨(R Z328 u87 87),Z3682,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1268 121),(R (R Z4984 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1946,Z5990,Z1946,Z1946⟩,⟨(R (R u117 Z2752 117) u118 118),Z6614,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u4 Z548 4),Z3840,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1443 u91 91),Z5346,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u57 Z2095 57),Z6142,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2976 121),Z6934,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z737,Z4296,Z737,Z737⟩,⟨Z1571,(R (R (R Z5544 u48 48) u106 106) u112 112),Z1571,Z1571⟩,⟨Z2318,Z6310,Z2318,Z2318⟩,⟨(R u64 Z3221 64),Z7253,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3536,Z7837,(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),(R (R Z4624 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1808,(R (R (R Z5773 u48 48) u106 106) u112 112),Z1808,Z1808⟩,⟨Z2648,Z6508,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z361 68),Z3721,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1313,Z5042,Z1313,Z1313⟩,⟨(R Z1976 u118 118),Z6032,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2891 120),Z6658,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z587 68),Z3880,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1475,Z5417,Z1475,Z1475⟩,⟨Z2193,Z6186,Z2193,Z2193⟩,⟨(R u121 Z3026 121),Z6997,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z766,(R Z4366 u91 91),Z766,Z766⟩,⟨Z1612,Z5599,Z1612,Z1612⟩,⟨Z2365,Z6338,Z2365,Z2365⟩,⟨Z3319,(R Z7340 u77 77),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3376,Z7522,(R u1 Z13 1)⟩,⟨Z873,(R Z4430 u106 106),Z873,Z873⟩,⟨Z1640,Z5652,Z1640,Z1640⟩,⟨Z2439,Z6408,Z2439,Z2439⟩⟩,⟨⟨Z175,Z3583,Z175,Z175⟩,⟨(R (R u86 Z1126 86) u118 118),(R (R Z4672 u48 48) u112 112),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u68 Z1854 68),(R (R Z5840 u48 48) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2705 120),Z6546,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3776,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,(R Z5255 u87 87),Z1347,Z1347⟩,⟨Z2014,Z6074,Z2014,Z2014⟩,⟨(R u121 Z2931 121),Z6878,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4120,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1536 78),(R (R Z5471 u91 91) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2234,Z6226,Z2234,Z2234⟩,⟨Z3094,Z7124,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3425,Z7689,(R u65 Z31 65)⟩,⟨Z940,Z4512,Z940,Z940⟩,⟨(R u65 Z1698 65),Z5699,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6440,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u86 Z264 86),Z3639,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R (R Z1208 u22 22) u56 56),(R (R Z4945 u48 48) u112 112),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨(R u117 Z1907 117),Z5958,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6582,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z515,Z3801,Z515,Z515⟩,⟨Z1418,(R Z5312 u87 87),Z1418,Z1418⟩,⟨(R (R Z2056 u48 48) u56 56),Z6114,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2947 57),Z6914,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z713,(R Z4254 u91 91),Z713,Z713⟩,⟨Z1558,(R Z5508 u91 91),Z1558,Z1558⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6278 u77 77),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7193,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3475,Z7777,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R Z4572 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1763 u106 106),Z5752,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2606,Z6478,Z2606,Z2606⟩⟩,⟨⟨(R Z333 u87 87),Z3690,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 Z1280 121),(R (R Z5005 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1951,Z6002,Z1951,Z1951⟩,⟨(R u53 Z2817 53),Z6622,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3859,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R (R Z5366 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u121 Z2126 121),Z6150,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2998 u106 106),Z6938,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z741,(R Z4318 u91 91),Z741,Z741⟩,⟨Z1583,(R (R Z5566 u48 48) u112 112),Z1583,Z1583⟩,⟨Z2322,Z6318,Z2322,Z2322⟩,⟨(R Z3258 u128 128),Z7268,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3542,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1039 53),(R (R Z4650 u48 48) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1816,Z5794,Z1816,Z1816⟩,⟨Z2662,Z6514,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z371 68),Z3727,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1322,(R (R Z5209 u87 87) u91 91),Z1322,Z1322⟩,⟨Z1983,(R Z6040 u77 77),Z1983,Z1983⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z6666,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨Z615,Z3884,Z615,Z615⟩,⟨(R Z1497 u77 77),(R Z5429 u91 91),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2198,Z6194,Z2198,Z2198⟩,⟨(R u121 Z3037 121),Z7011,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4380,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u64 Z1616 64),Z5605,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u78 Z2394 78),Z6358,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3327,(R Z7372 u77 77),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,Z7582,(R u1 Z17 1)⟩,⟨Z888,(R (R Z4442 u48 48) u112 112),Z888,Z888⟩,⟨Z1649,(R (R (R Z5665 u48 48) u106 106) u112 112),Z1649,Z1649⟩,⟨Z2443,Z6414,Z2443,Z2443⟩⟩,⟨⟨(R u1 Z186 1),Z3591,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,Z4688,Z1135,Z1135⟩,⟨(R u68 Z1862 68),(R (R Z5845 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2710 120),Z6552,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R Z461 u14 14),Z3784,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1353,(R Z5267 u87 87),Z1353,Z1353⟩,⟨Z2025,Z6081,Z2025,Z2025⟩,⟨(R u121 Z2935 121),Z6888,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),(R Z4212 u87 87),(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R Z5483 u91 91),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨Z2238,(R Z6242 u77 77),Z2238,Z2238⟩,⟨(R Z3101 u128 128),(R Z7173 u77 77),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3441,Z7723,Z35⟩,⟨(R Z966 u87 87),(R (R Z4528 u48 48) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1718,(R (R (R Z5710 u48 48) u106 106) u112 112),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6453,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z281,Z3645,Z281,Z281⟩,⟨(R u120 Z1226 120),(R Z4960 u91 91),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u117 Z1914 117),Z5972,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2743 117),Z6592,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z526,Z3808,Z526,Z526⟩,⟨Z1432,(R Z5322 u91 91),Z1432,Z1432⟩,⟨(R u120 Z2068 120),Z6126,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2951 57),(R Z6921 u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z718,(R Z4275 u106 106),Z718,Z718⟩,⟨Z1563,Z5515,Z1563,Z1563⟩,⟨(R Z2293 u112 112),Z6296,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u64 Z3173 64),Z7198,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3493,Z7784,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4596 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1773,(R Z5756 u106 106),Z1773,Z1773⟩,⟨(R Z2611 u118 118),Z6486,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u4 Z340 4),Z3707,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1294,(R (R (R Z5014 u48 48) u106 106) u112 112),Z1294,Z1294⟩,⟨Z1961,Z6010,Z1961,Z1961⟩,⟨(R u53 Z2821 53),Z6636,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3868,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1455,(R (R Z5390 u48 48) u112 112),Z1455,Z1455⟩,⟨Z2149,Z6162,Z2149,Z2149⟩,⟨(R u57 Z3002 57),Z6960,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z751,(R (R (R Z4342 u48 48) u91 91) u112 112),Z751,Z751⟩,⟨(R (R Z1601 u87 87) u91 91),(R (R Z5571 u48 48) u112 112),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R Z2344 u77 77),Z6326,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3263,(R Z7297 u77 77),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3550,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R (R Z4656 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1825 4),(R (R Z5800 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2689 u56 56),Z6522,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z378 68),Z3733,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1329,(R (R Z5221 u87 87) u91 91),Z1329,Z1329⟩,⟨Z1990,Z6050,Z1990,Z1990⟩,⟨(R (R u120 (R Z2911 u118 118) 120) u128 128),Z6681,(R (R u120 (R Z2911 u118 118) 120) u128 128),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z621 u14 14),Z3891,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1501,(R Z5437 u91 91),Z1501,Z1501⟩,⟨Z2212,Z6202,Z2212,Z2212⟩,⟨(R u64 Z3057 64),Z7031,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u78 Z787 78),(R (R Z4396 u48 48) u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1620,Z5617,Z1620,Z1620⟩,⟨Z2413,Z6366,Z2413,Z2413⟩,⟨Z3337,Z7412,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,Z7598,(R u65 Z22 65)⟩,⟨(R u86 Z908 86),Z4450,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1657 u128 128),(R (R Z5680 u48 48) u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2447,Z6424,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z214 65),Z3596,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,Z4704,Z1151,Z1151⟩,⟨(R u53 Z1874 53),(R (R Z5852 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2723 53),Z6561,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3791,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1367,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1367,Z1367⟩,⟨Z2029,Z6086,Z2029,Z2029⟩,⟨(R u121 Z2939 121),(R Z6901 u77 77),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z705,(R (R (R Z4228 u48 48) u87 87) u112 112),Z705,Z705⟩,⟨(R u86 Z1544 86),(R (R (R Z5491 u48 48) u91 91) u112 112),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2242,(R Z6258 u77 77),Z2242,Z2242⟩,⟨Z3105,(R Z7179 u77 77),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3462,Z7738,(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,Z4552,Z970,Z970⟩,⟨Z1735,(R (R Z5725 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2572,Z6460,Z2572,Z2572⟩⟩,⟨⟨Z303,Z3671,Z303,Z303⟩,⟨(R u57 Z1242 57),Z4978,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1937,Z5984,Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z6606,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3833,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1438,Z5339,Z1438,Z1438⟩,⟨(R u57 Z2086 57),Z6132,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),(R Z6927 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z723,(R (R Z4288 u48 48) u112 112),Z723,Z723⟩,⟨Z1567,Z5530,Z1567,Z1567⟩,⟨Z2299,Z6304,Z2299,Z2299⟩,⟨(R (R Z3206 u118 118) u128 128),Z7221,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3501,Z7804,(R u4 Z150 4)⟩,⟨(R u68 Z1010 68),Z4620,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1789,Z1789⟩,⟨Z2635,Z6498,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z347 4),Z3713,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R (R Z5037 u48 48) u112 112),Z1302,Z1302⟩,⟨(R Z1971 u118 118),Z6018,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6644,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z580 68),Z3876,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,(R (R Z5401 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2159,Z6176,Z2159,Z2159⟩,⟨(R u57 Z3012 57),Z6983,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z755 u77 77),(R Z4350 u91 91),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R (R Z1605 u87 87) u91 91),Z5586,(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2348,Z6332,Z2348,Z2348⟩,⟨(R u64 Z3277 64),(R Z7302 u77 77),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3570,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1105 86),(R (R Z4664 u48 48) u112 112),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u4 Z1833 4),(R (R Z5817 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2693 120),Z6536,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3739,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,(R Z5236 u87 87),Z1337,Z1337⟩,⟨Z2003,Z6058,Z2003,Z2003⟩,⟨(R u57 Z2920 57),Z6694,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4084 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1527,(R Z5449 u91 91),Z1527,Z1527⟩,⟨Z2220,Z6212,Z2220,Z2220⟩,⟨(R u64 Z3071 64),Z7049,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z809 u112 112),Z4404,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u64 Z1624 64),(R (R Z5633 u48 48) u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2417,Z6378,Z2417,Z2417⟩,⟨Z3352,Z7440,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,Z7490,(R u1 Z8 1)⟩,⟨(R u65 Z851 65),Z4424,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1635,Z5641,Z1635,Z1635⟩,⟨(R Z2423 u48 48),Z6402,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u68 Z172 68),Z3578,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1119 86),(R (R Z4669 u48 48) u112 112),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u68 Z1848 68),Z5823,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,Z6542,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z421 65),Z3757,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1343,(R Z5245 u87 87),Z1343,Z1343⟩,⟨Z2009,Z6068,Z2009,Z2009⟩,⟨(R u57 Z2928 57),Z6853,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4104,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1533,(R (R Z5465 u91 91) u106 106),Z1533,Z1533⟩,⟨Z2228,Z6220,Z2228,Z2228⟩,⟨Z3088,Z7086,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3420,Z7627,(R u65 Z28 65)⟩,⟨Z928,Z4468,Z928,Z928⟩,⟨(R u65 Z1689 65),(R (R Z5691 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u112 112),Z6434,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3633,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R Z1203 u22 22),Z4732,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u117 Z1900 117),Z5914,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2728 53),Z6578,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z499,Z3797,Z499,Z499⟩,⟨Z1401,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1401,Z1401⟩,⟨(R Z2052 u48 48),Z6102,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2944 121),Z6908,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z710,(R Z4248 u87 87),Z710,Z710⟩,⟨Z1555,(R Z5498 u91 91),Z1555,Z1555⟩,⟨(R Z2268 u48 48),(R Z6272 u77 77),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7190,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3471,Z7763,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4564 u48 48) u106 106) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1760 u106 106),(R (R Z5736 u48 48) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2585,Z6470,Z2585,Z2585⟩⟩,⟨⟨Z329,Z3684,Z329,Z329⟩,⟨(R u121 Z1270 121),Z4989,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1948,Z5994,Z1948,Z1948⟩,⟨(R u53 Z2758 53),Z6616,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3841,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1444 u91 91),Z5350,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u121 Z2121 121),Z6144,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2977 121),Z6935,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z738,Z4308,Z738,Z738⟩,⟨Z1572,(R (R Z5552 u48 48) u112 112),Z1572,Z1572⟩,⟨Z2319,Z6312,Z2319,Z2319⟩,⟨Z3237,Z7259,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3538,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,Z4632,Z1023,Z1023⟩,⟨Z1813,(R Z5776 u106 106),Z1813,Z1813⟩,⟨Z2649,Z6510,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z365 68),Z3722,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,(R (R (R Z5201 u48 48) u87 87) u112 112),Z1316,Z1316⟩,⟨Z1977,Z6034,Z1977,Z1977⟩,⟨(R u120 Z2892 120),Z6660,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z589 68),Z3881,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1484,(R Z5418 u91 91),Z1484,Z1484⟩,⟨Z2194,Z6188,Z2194,Z2194⟩,⟨(R u121 Z3027 121),Z7002,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z779 u14 14),(R Z4368 u91 91),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u64 Z1613 64),Z5600,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2382,Z6340,Z2382,Z2382⟩,⟨Z3321,(R Z7358 u77 77),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3380,Z7578,(R u1 Z14 1)⟩,⟨Z879,(R Z4432 u106 106),Z879,Z879⟩,⟨Z1643,(R (R Z5656 u48 48) u112 112),Z1643,Z1643⟩,⟨Z2440,Z6409,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z176 1),Z3585,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R u86 Z1127 86) u118 118),Z4674,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u68 Z1857 68),(R (R Z5841 u48 48) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,Z6548,Z2706,Z2706⟩⟩,⟨⟨(R Z436 u77 77),Z3778,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1348,(R Z5257 u87 87),Z1348,Z1348⟩,⟨Z2021,Z6076,Z2021,Z2021⟩,⟨(R u121 Z2932 121),Z6884,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4200 u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u86 Z1537 86),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2235,(R Z6234 u77 77),Z2235,Z2235⟩,⟨Z3098,Z7128,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,Z7698,(R u65 Z32 65)⟩,⟨Z941,(R Z4516 u106 106),Z941,Z941⟩,⟨(R u65 Z1700 65),Z5701,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6442,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3641,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z4946,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨(R u117 Z1909 117),Z5962,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),Z6584,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z517,Z3803,Z517,Z517⟩,⟨Z1419,(R Z5315 u91 91),Z1419,Z1419⟩,⟨(R u120 Z2059 120),Z6118,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2948 57),(R Z6917 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z714,Z4260,Z714,Z714⟩,⟨Z1559,Z5510,Z1559,Z1559⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6282 u77 77),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3158,Z7194,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3488,Z7779,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R Z4584 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1764 u106 106),(R Z5753 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2607 u118 118),Z6480,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z334,Z3691,Z334,Z334⟩,⟨(R Z1282 u91 91),Z5007,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z1952,Z6004,Z1952,Z1952⟩,⟨(R u53 Z2818 53),Z6630,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3860,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1448,(R (R (R Z5375 u48 48) u106 106) u112 112),Z1448,Z1448⟩,⟨(R u121 Z2128 121),Z6154,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2999,Z6941,Z2999,Z2999⟩⟩,⟨⟨Z748,(R Z4320 u91 91),Z748,Z748⟩,⟨Z1589,(R (R Z5567 u48 48) u112 112),Z1589,Z1589⟩,⟨Z2323,Z6320,Z2323,Z2323⟩,⟨(R Z3259 u128 128),Z7283,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3543,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4652 u48 48) u112 112),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1817,(R (R Z5796 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2665,Z6517,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z372 68),Z3729,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),Z1325,Z1325⟩,⟨Z1984,Z6042,Z1984,Z1984⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z6674,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,⟨(R Z1498 u77 77),(R Z5430 u91 91),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2206,Z6196,Z2206,Z2206⟩,⟨(R u121 Z3039 121),Z7012,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z783 u48 48),Z4388,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1617,(R (R (R Z5610 u48 48) u106 106) u112 112),Z1617,Z1617⟩,⟨(R (R Z2395 u106 106) u112 112),Z6360,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3331,(R Z7373 u77 77),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,Z7586,(R u1 Z18 1)⟩,⟨(R u86 Z895 86),(R (R Z4444 u48 48) u112 112),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1654 u128 128),(R Z5671 u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2444,Z6416,Z2444,Z2444⟩⟩,⟨⟨(R u1 Z193 1),Z3593,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1137,Z4690,Z1137,Z1137⟩,⟨(R u68 Z1863 68),(R (R Z5846 u48 48) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2716,Z6553,Z2716,Z2716⟩⟩,⟨⟨(R Z462 u14 14),Z3786,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1358,(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),Z1358,Z1358⟩,⟨Z2026,Z6082,Z2026,Z2026⟩,⟨(R u121 Z2936 121),Z6893,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),(R (R Z4216 u87 87) u106 106),(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨(R u86 Z1541 86),(R Z5487 u91 91),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2239,(R Z6246 u77 77),Z2239,Z2239⟩,⟨Z3102,(R Z7176 u77 77),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3443,Z7733,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u91 91),Z4532,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1723,(R Z5715 u106 106),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6454,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z289,Z3647,Z289,Z289⟩,⟨(R u120 Z1228 120),(R Z4965 u91 91),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u117 Z1917 117),Z5974,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),Z6594,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z532,Z3809,Z532,Z532⟩,⟨Z1433,(R Z5325 u91 91),Z1433,Z1433⟩,⟨(R u120 Z2072 120),Z6128,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2952 57),(R Z6922 u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z719,(R Z4276 u106 106),Z719,Z719⟩,⟨Z1564,Z5519,Z1564,Z1564⟩,⟨(R (R Z2294 u106 106) u112 112),Z6298,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u64 Z3174 64),Z7199,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3495,Z7787,(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),Z4604,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1782,(R Z5759 u106 106),Z1782,Z1782⟩,⟨Z2621,Z6493,Z2621,Z2621⟩⟩,⟨⟨(R u4 Z341 4),Z3708,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1296,(R (R Z5022 u48 48) u112 112),Z1296,Z1296⟩,⟨Z1963,Z6012,Z1963,Z1963⟩,⟨(R u53 Z2822 53),Z6638,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3873,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1464,(R (R Z5397 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2151,(R Z6170 u77 77),Z2151,Z2151⟩,⟨(R u57 Z3003 57),Z6961,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z752 u77 77),(R (R (R Z4344 u48 48) u91 91) u112 112),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R Z1602 u91 91),Z5572,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2345 u77 77),Z6328,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u64 Z3265 64),(R Z7298 u77 77),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3563,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R Z4661 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1827 4),(R (R Z5801 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2690,Z6524,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z379 68),Z3735,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1330,Z1330⟩,⟨Z1995,Z6052,Z1995,Z1995⟩,⟨(R u57 Z2916 57),Z6682,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z622 u14 14),Z3954,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1504,(R Z5441 u91 91),Z1504,Z1504⟩,⟨Z2215,Z6206,Z2215,Z2215⟩,⟨Z3060,(R Z7037 u77 77),Z3060,Z3060⟩⟩,⟨⟨Z790,Z4398,Z790,Z790⟩,⟨(R u64 Z1621 64),(R (R Z5618 u48 48) u112 112),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2414,Z6368,Z2414,Z2414⟩,⟨Z3339,Z7423,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,Z7599,(R u65 Z24 65)⟩,⟨Z914,Z4452,Z914,Z914⟩,⟨(R Z1658 u128 128),Z5686,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2448 u112 112),Z6426,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R Z225 u77 77),Z3613,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1153,Z4706,Z1153,Z1153⟩,⟨(R u53 Z1879 53),Z5854,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z6564,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3792,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1394,(R (R (R Z5292 u48 48) u87 87) u112 112),Z1394,Z1394⟩,⟨Z2030,Z6088,Z2030,Z2030⟩,⟨(R u121 Z2940 121),Z6902,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z706,(R Z4230 u87 87),Z706,Z706⟩,⟨(R u78 Z1545 78),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2245,(R Z6260 u77 77),Z2245,Z2245⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7180 u77 77),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3465,Z7739,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R Z4556 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1736,Z5730,Z1736,Z1736⟩,⟨Z2573,Z6462,Z2573,Z2573⟩⟩,⟨⟨Z304,Z3675,Z304,Z304⟩,⟨(R u57 Z1248 57),Z4979,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1939,Z5986,Z1939,Z1939⟩,⟨(R u117 Z2749 117),Z6608,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3835,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1439,Z5340,Z1439,Z1439⟩,⟨(R u57 Z2089 57),Z6134,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2956 57),(R Z6928 u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z729,Z4290,Z729,Z729⟩,⟨Z1568,Z5531,Z1568,Z1568⟩,⟨Z2308,Z6306,Z2308,Z2308⟩,⟨(R (R Z3208 u118 118) u128 128),Z7224,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3503,Z7805,(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R (R Z4621 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1790,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1790,Z1790⟩,⟨Z2639,Z6500,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z351 4),Z3716,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,(R (R Z5039 u48 48) u112 112),Z1305,Z1305⟩,⟨(R Z1973 u118 118),Z6020,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2843 117),Z6646,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3877,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,(R (R Z5402 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2161,Z6178,Z2161,Z2161⟩,⟨(R u57 Z3013 57),Z6987,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z756,(R Z4352 u91 91),Z756,Z756⟩,⟨Z1606,(R (R Z5591 u48 48) u112 112),Z1606,Z1606⟩,⟨Z2353,Z6333,Z2353,Z2353⟩,⟨(R u64 (R (R Z3289 u48 48) u56 56) 64),(R Z7303 u77 77),(R u64 (R (R Z3289 u48 48) u56 56) 64),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3572,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1108 86),(R (R Z4665 u48 48) u112 112),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u4 Z1834 4),(R (R Z5818 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2694,Z6537,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z392 1),Z3741,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,(R Z5238 u87 87),Z1338,Z1338⟩,⟨Z2004,Z6060,Z2004,Z2004⟩,⟨(R u57 Z2922 57),Z6702,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4092,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u86 Z1528 86),(R Z5451 u91 91),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2221,Z6213,Z2221,Z2221⟩,⟨Z3072,(R Z7053 u77 77),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z814 1),Z4416,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1625 64),(R (R Z5635 u48 48) u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2418,Z6382,Z2418,Z2418⟩,⟨Z3353,Z7455,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3373,Z7492,(R u1 Z11 1)⟩,⟨Z859,Z4426,Z859,Z859⟩,⟨Z1637,Z5642,Z1637,Z1637⟩,⟨(R Z2426 u48 48),Z6404,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3579,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R u86 Z1124 86) u118 118),(R (R Z4670 u48 48) u112 112),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u68 Z1851 68),Z5837,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2701,Z6544,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z422 65),Z3763,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1344,(R Z5246 u87 87),Z1344,Z1344⟩,⟨Z2010,Z6070,Z2010,Z2010⟩,⟨(R u57 Z2929 57),Z6860,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4116,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R (R (R Z5466 u48 48) u91 91) u106 106) u112 112),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2230,Z6222,Z2230,Z2230⟩,⟨Z3092,Z7098,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,Z7633,(R u65 Z29 65)⟩,⟨Z935,(R Z4476 u106 106),Z935,Z935⟩,⟨(R u65 Z1692 65),(R (R Z5692 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2453,Z6436,Z2453,Z2453⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3635,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R (R Z4930 u48 48) u87 87) u112 112),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u117 Z1903 117),Z5954,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6580,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z512,Z3799,Z512,Z512⟩,⟨Z1407,(R Z5302 u87 87),Z1407,Z1407⟩,⟨(R (R Z2054 u48 48) u56 56),Z6110,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z2945 121),Z6909,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z711,(R Z4250 u87 87),Z711,Z711⟩,⟨Z1556,(R Z5500 u91 91),Z1556,Z1556⟩,⟨Z2276,(R Z6274 u77 77),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7191,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3472,Z7772,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R Z4566 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1761,(R (R Z5737 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2601,Z6474,Z2601,Z2601⟩⟩,⟨⟨(R Z330 u87 87),Z3686,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1271 121),(R (R Z4995 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1949,Z5996,Z1949,Z1949⟩,⟨(R u53 Z2759 53),Z6618,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3854,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1445 u91 91),Z5351,(R Z1445 u91 91),(R Z1445 u91 91)⟩,⟨(R u121 Z2123 121),Z6146,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),Z6936,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,(R Z4314 u91 91),Z739,Z739⟩,⟨Z1573,(R (R Z5559 u48 48) u112 112),Z1573,Z1573⟩,⟨Z2320,Z6314,Z2320,Z2320⟩,⟨Z3256,Z7260,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3539,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1036 53),Z4648,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1814,(R Z5781 u106 106),Z1814,Z1814⟩,⟨Z2660,Z6512,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z366 68),Z3725,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,(R Z5202 u87 87),Z1317,Z1317⟩,⟨Z1978,Z6036,Z1978,Z1978⟩,⟨(R u120 Z2895 120),Z6662,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z590 68),Z3882,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1495,(R Z5422 u91 91),Z1495,Z1495⟩,⟨Z2195,Z6192,Z2195,Z2195⟩,⟨(R u121 Z3028 121),Z7003,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4370,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1614,(R (R Z5601 u48 48) u112 112),Z1614,Z1614⟩,⟨(R u78 Z2383 78),Z6342,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3323,(R Z7364 u77 77),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z7579,(R u1 Z15 1)⟩,⟨(R Z885 u22 22),Z4436,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1644,Z5662,Z1644,Z1644⟩,⟨Z2441,Z6410,Z2441,Z2441⟩⟩,⟨⟨(R u1 Z180 1),Z3586,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R u86 Z1128 86) u118 118),Z4676,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u68 Z1859 68),(R (R Z5842 u48 48) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,Z6549,Z2707,Z2707⟩⟩,⟨⟨Z440,Z3780,Z440,Z440⟩,⟨Z1349,(R (R (R Z5261 u48 48) u87 87) u112 112),Z1349,Z1349⟩,⟨Z2023,Z6078,Z2023,Z2023⟩,⟨(R u121 Z2933 121),(R Z6885 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R Z4202 u87 87),(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨(R u78 Z1538 78),(R Z5479 u91 91),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2236,(R Z6236 u77 77),Z2236,Z2236⟩,⟨(R Z3099 u128 128),Z7153,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3428,Z7699,(R u65 Z33 65)⟩,⟨Z942,Z4520,Z942,Z942⟩,⟨Z1706,Z5706,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6450,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z269 78),Z3642,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u120 (R u86 Z1223 86) 120),(R Z4952 u91 91),(R u120 (R u86 Z1223 86) 120),(R u120 (R u86 Z1223 86) 120)⟩,⟨(R u117 Z1911 117),(R Z5966 u77 77),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2736 53),Z6589,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z518,Z3805,Z518,Z518⟩,⟨Z1420,(R (R Z5317 u91 91) u106 106),Z1420,Z1420⟩,⟨(R u120 Z2062 120),Z6122,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2949 57),(R Z6919 u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z716,Z4262,Z716,Z716⟩,⟨Z1560,(R Z5511 u106 106),Z1560,Z1560⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6284 u77 77),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u64 Z3171 64),Z7196,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3489,Z7782,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),(R Z4588 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1765,Z1765⟩,⟨(R Z2608 u118 118),Z6482,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u4 Z335 4),Z3692,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,Z5011,Z1288,Z1288⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨(R u53 Z2819 53),Z6632,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3861,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1450,(R Z5376 u106 106),Z1450,Z1450⟩,⟨Z2138,Z6158,Z2138,Z2138⟩,⟨(R u57 Z3000 57),Z6942,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z749,(R Z4328 u91 91),Z749,Z749⟩,⟨Z1595,(R (R Z5569 u48 48) u112 112),Z1595,Z1595⟩,⟨Z2332,Z6322,Z2332,Z2332⟩,⟨(R Z3260 u128 128),(R Z7295 u77 77),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3546,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4653 u48 48) u112 112),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1818,(R (R Z5797 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2666,Z6518,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z373 68),Z3730,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1326,(R (R Z5217 u87 87) u91 91),Z1326,Z1326⟩,⟨Z1985,Z6044,Z1985,Z1985⟩,⟨(R u120 (R Z2908 u118 118) 120),Z6676,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨Z619,Z3886,Z619,Z619⟩,⟨(R Z1499 u77 77),(R Z5434 u91 91),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2207,Z6198,Z2207,Z2207⟩,⟨(R Z3050 u91 91),Z7027,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z4393 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1618,(R Z5612 u106 106),Z1618,Z1618⟩,⟨Z2401,Z6361,Z2401,Z2401⟩,⟨Z3333,(R Z7388 u77 77),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,Z7595,(R u65 Z20 65)⟩,⟨(R u86 Z901 86),Z4446,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1655 u128 128),(R (R Z5673 u48 48) u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2445,Z6418,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z202 65),Z3594,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,Z4692,Z1146,Z1146⟩,⟨(R u68 Z1864 68),(R (R Z5850 u48 48) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),Z6554,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z464,Z3787,Z464,Z464⟩,⟨Z1363,(R (R Z5275 u87 87) u106 106),Z1363,Z1363⟩,⟨Z2027,Z6084,Z2027,Z2027⟩,⟨(R u121 Z2937 121),Z6896,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),(R Z4220 u87 87),(R u78 (R Z703 u77 77) 78),(R u78 (R Z703 u77 77) 78)⟩,⟨(R u78 Z1542 78),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2240,(R Z6253 u77 77),Z2240,Z2240⟩,⟨(R Z3103 u128 128),(R Z7177 u77 77),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3445,Z7735,(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z968 u87 87) u91 91),Z4536,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1729,(R (R Z5718 u48 48) u112 112),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6456,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z301,Z3649,Z301,Z301⟩,⟨Z1235,(R (R Z4972 u48 48) u112 112),Z1235,Z1235⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z6602,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3823,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1435,Z5328,Z1435,Z1435⟩,⟨(R Z2078 u112 112),Z6129,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2953 57),(R Z6923 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z720,Z4280,Z720,Z720⟩,⟨Z1565,Z5520,Z1565,Z1565⟩,⟨Z2295,Z6300,Z2295,Z2295⟩,⟨Z3183,Z7216,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3498,Z7788,(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),Z4609,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1787,(R (R (R Z5761 u48 48) u106 106) u112 112),Z1787,Z1787⟩,⟨Z2623,Z6494,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z345 4),Z3710,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,(R (R Z5029 u48 48) u112 112),Z1299,Z1299⟩,⟨Z1965,Z6014,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6640,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z574 68),Z3874,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,(R (R Z5398 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2154,(R Z6172 u77 77),Z2154,Z2154⟩,⟨(R u57 Z3010 57),Z6962,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z753 u77 77),(R Z4346 u91 91),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R Z1603 u87 87),Z5576,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R Z2346 u77 77),Z6329,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u64 Z3268 64),(R Z7299 u77 77),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3566,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1103 86),(R (R Z4662 u48 48) u112 112),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u4 Z1828 4),Z5802,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2691 u56 56),Z6526,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z384,Z3737,Z384,Z384⟩,⟨Z1335,(R Z5233 u87 87),Z1335,Z1335⟩,⟨Z2001,Z6054,Z2001,Z2001⟩,⟨(R u57 Z2917 57),Z6690,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4056 u87 87),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1507,(R Z5442 u91 91),Z1507,Z1507⟩,⟨Z2216,Z6208,Z2216,Z2216⟩,⟨(R u64 Z3069 64),Z7038,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u78 Z796 78),Z4400,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u64 Z1622 64),(R (R Z5625 u48 48) u112 112),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2415,Z6370,Z2415,Z2415⟩,⟨Z3341,Z7424,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,Z7600,(R u65 Z25 65)⟩,⟨Z917,Z4460,Z917,Z917⟩,⟨(R u1 Z1663 1),(R (R Z5687 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u112 112),Z6428,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z228,Z3620,Z228,Z228⟩,⟨Z1154,Z4708,Z1154,Z1154⟩,⟨(R u53 Z1885 53),Z5855,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),Z6570,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3793,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1395,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1395,Z1395⟩,⟨Z2031,Z6090,Z2031,Z2031⟩,⟨(R u121 Z2941 121),Z6905,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z707,(R Z4232 u87 87),Z707,Z707⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R Z2264 u48 48),(R Z6262 u77 77),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7182 u77 77),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3467,Z7744,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R (R Z4561 u48 48) u106 106) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1739,(R (R Z5732 u48 48) u112 112),Z1739,Z1739⟩,⟨Z2576,Z6464,Z2576,Z2576⟩⟩,⟨⟨Z306,Z3677,Z306,Z306⟩,⟨(R u57 Z1250 57),(R Z4981 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1942,Z5988,Z1942,Z1942⟩,⟨(R u117 Z2750 117),Z6610,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3837,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1441 u91 91),(R Z5342 u106 106),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨(R u57 Z2091 57),Z6136,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2973 121),(R Z6929 u77 77),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z730,Z4292,Z730,Z730⟩,⟨Z1569,(R (R Z5535 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2313,Z6308,Z2313,Z2313⟩,⟨(R Z3209 u118 118),Z7242,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3505,Z7812,(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R (R Z4622 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1791,(R (R (R Z5771 u48 48) u106 106) u112 112),Z1791,Z1791⟩,⟨Z2645,Z6502,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z352 4),Z3718,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,(R (R Z5040 u48 48) u112 112),Z1310,Z1310⟩,⟨(R Z1974 u118 118),Z6022,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2844 117),Z6654,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3878,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,Z5403,Z1473,Z1473⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u57 Z3014 57),Z6992,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z757 u77 77),(R Z4360 u91 91),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨Z1609,Z5595,Z1609,Z1609⟩,⟨Z2354,Z6334,Z2354,Z2354⟩,⟨(R u64 (R (R Z3290 u48 48) u56 56) 64),(R Z7304 u77 77),(R u64 (R (R Z3290 u48 48) u56 56) 64),(R u64 (R (R Z3290 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3574,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1113 86),(R (R Z4666 u48 48) u112 112),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u4 Z1836 4),(R (R Z5820 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2697 120),Z6538,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3750,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,(R (R (R Z5240 u48 48) u87 87) u112 112),Z1339,Z1339⟩,⟨Z2005,Z6061,Z2005,Z2005⟩,⟨(R u57 Z2925 57),Z6726,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4094 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1529 78),(R Z5453 u91 91),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2222,Z6214,Z2222,Z2222⟩,⟨Z3076,(R Z7060 u77 77),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z840 65),Z4418,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1626 64),(R (R Z5636 u48 48) u112 112),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2419,Z6386,Z2419,Z2419⟩,⟨Z3355,Z7456,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z7513,(R u1 Z12 1)⟩,⟨Z864,Z4428,Z864,Z864⟩,⟨Z1638,Z5645,Z1638,Z1638⟩,⟨Z2438,Z6406,Z2438,Z2438⟩⟩,⟨⟨(R u68 Z174 68),Z3582,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R u86 Z1125 86) u118 118),(R (R Z4671 u48 48) u112 112),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u68 Z1853 68),(R (R Z5838 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2703 120),Z6545,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3775,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1346,Z1346⟩,⟨Z2012,Z6072,Z2012,Z2012⟩,⟨(R u121 Z2930 121),Z6871,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4118,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u86 Z1535 86),(R (R Z5468 u91 91) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2233,Z6224,Z2233,Z2233⟩,⟨Z3093,Z7119,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,Z7688,(R u65 Z30 65)⟩,⟨Z938,(R (R Z4488 u48 48) u112 112),Z938,Z938⟩,⟨(R u65 Z1694 65),Z5696,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6438,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z263 78),Z3637,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1207 u56 56),(R Z4934 u87 87),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u117 Z1905 117),Z5956,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z6581,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z514,Z3800,Z514,Z514⟩,⟨Z1415,(R Z5305 u87 87),Z1415,Z1415⟩,⟨(R (R Z2055 u48 48) u56 56),Z6112,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z2946,Z6913,Z2946,Z2946⟩⟩,⟨⟨Z712,(R Z4252 u87 87),Z712,Z712⟩,⟨Z1557,(R Z5501 u91 91),Z1557,Z1557⟩,⟨Z2278,(R Z6276 u77 77),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7192,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3473,Z7776,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),(R Z4568 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1762 u106 106),Z5738,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,Z6476,Z2602,Z2602⟩⟩,⟨⟨(R Z332 u87 87),Z3689,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 Z1279 121),Z5001,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1950,Z5998,Z1950,Z1950⟩,⟨(R u53 Z2761 53),Z6620,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3858,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1446,(R (R Z5356 u48 48) u112 112),Z1446,Z1446⟩,⟨(R u121 Z2125 121),Z6148,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),Z6937,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z740,(R Z4316 u91 91),Z740,Z740⟩,⟨Z1582,Z5564,Z1582,Z1582⟩,⟨Z2321,Z6316,Z2321,Z2321⟩,⟨Z3257,Z7267,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3540,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),(R (R Z4649 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1815,(R (R Z5789 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2661,Z6513,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z367 68),Z3726,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1319,(R (R Z5208 u87 87) u91 91),Z1319,Z1319⟩,⟨Z1982,(R Z6038 u77 77),Z1982,Z1982⟩,⟨(R u120 Z2904 120),Z6664,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z592 68),Z3883,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1496 u77 77),(R (R (R Z5424 u48 48) u91 91) u112 112),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2196,Z6193,Z2196,Z2196⟩,⟨(R u121 Z3036 121),Z7006,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4372,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u64 Z1615 64),Z5603,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u78 Z2384 78),Z6350,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3325,(R Z7365 u77 77),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,Z7580,(R u1 Z16 1)⟩,⟨(R Z887 u22 22),Z4440,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1646,(R Z5663 u106 106),Z1646,Z1646⟩,⟨Z2442,Z6412,Z2442,Z2442⟩⟩,⟨⟨(R u1 Z181 1),Z3589,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1134,Z4686,Z1134,Z1134⟩,⟨(R u68 Z1860 68),(R (R Z5844 u48 48) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2709 120),Z6550,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z450,Z3782,Z450,Z450⟩,⟨Z1352,(R Z5266 u87 87),Z1352,Z1352⟩,⟨Z2024,Z6080,Z2024,Z2024⟩,⟨(R u121 Z2934 121),Z6886,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),(R Z4204 u87 87),(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨Z1539,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1539,Z1539⟩,⟨Z2237,(R Z6238 u77 77),Z2237,Z2237⟩,⟨(R Z3100 u128 128),Z7158,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,Z7700,(R u65 Z34 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z4524,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1712,Z5707,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6452,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3644,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u120 (R u86 Z1224 86) 120),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R u117 Z1913 117),Z5970,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),Z6590,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z523,Z3806,Z523,Z523⟩,⟨Z1431,(R (R (R Z5320 u48 48) u91 91) u112 112),Z1431,Z1431⟩,⟨(R u120 Z2066 120),Z6124,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2950 57),(R Z6920 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z717,Z4264,Z717,Z717⟩,⟨Z1562,(R (R Z5514 u48 48) u112 112),Z1562,Z1562⟩,⟨(R Z2292 u106 106),Z6294,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3172 64),Z7197,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3491,Z7783,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z4592,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1770,(R Z5755 u106 106),Z1770,Z1770⟩,⟨(R Z2609 u118 118),Z6484,(R Z2609 u118 118),(R Z2609 u118 118)⟩⟩,⟨⟨(R u4 Z339 4),Z3696,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1293,(R Z5013 u106 106),Z1293,Z1293⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,⟨(R u53 Z2820 53),Z6634,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3866,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1453,(R (R Z5383 u48 48) u112 112),Z1453,Z1453⟩,⟨Z2147,Z6160,Z2147,Z2147⟩,⟨(R u57 Z3001 57),Z6943,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z750,(R Z4336 u91 91),Z750,Z750⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R Z5570 u48 48) u112 112),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2342,Z6324,Z2342,Z2342⟩,⟨(R Z3261 u128 128),(R Z7296 u77 77),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3548,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4654 u48 48) u112 112),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u4 Z1822 4),(R (R Z5799 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2668,Z6520,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z377 68),Z3732,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1328,(R (R Z5220 u87 87) u91 91),Z1328,Z1328⟩,⟨Z1986,Z6046,Z1986,Z1986⟩,⟨(R (R u120 (R Z2909 u118 118) 120) u128 128),Z6678,(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z620 u14 14),Z3890,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1500,(R (R (R Z5436 u48 48) u91 91) u112 112),Z1500,Z1500⟩,⟨Z2210,Z6200,Z2210,Z2210⟩,⟨Z3052,Z7028,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4395 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u64 Z1619 64),(R Z5614 u106 106),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2412,Z6362,Z2412,Z2412⟩,⟨Z3335,(R Z7392 u77 77),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,Z7597,(R u65 Z21 65)⟩,⟨(R u86 Z903 86),Z4448,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1656 u128 128),Z5679,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2446,Z6422,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z213 65),Z3595,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1150,Z4700,Z1150,Z1150⟩,⟨Z1871,(R (R Z5851 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u53 Z2722 53),Z6557,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3789,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1364,(R (R (R Z5278 u48 48) u87 87) u112 112),Z1364,Z1364⟩,⟨Z2028,Z6085,Z2028,Z2028⟩,⟨(R u121 Z2938 121),Z6897,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2241,(R Z6254 u77 77),Z2241,Z2241⟩,⟨(R Z3104 u128 128),(R Z7178 u77 77),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3446,Z7736,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z969 u87 87) u91 91),Z4548,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1734,Z5723,Z1734,Z1734⟩,⟨Z2560,Z6458,Z2560,Z2560⟩⟩,⟨⟨Z302,Z3651,Z302,Z302⟩,⟨(R u57 Z1239 57),Z4976,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1935,Z5982,Z1935,Z1935⟩,⟨(R u117 Z2747 117),Z6604,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z541,Z3830,Z541,Z541⟩,⟨Z1436,(R (R Z5333 u48 48) u112 112),Z1436,Z1436⟩,⟨Z2083,Z6130,Z2083,Z2083⟩,⟨(R u57 Z2954 57),(R Z6924 u77 77),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z722,(R (R Z4286 u48 48) u112 112),Z722,Z722⟩,⟨Z1566,(R (R Z5525 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2296,Z6302,Z2296,Z2296⟩,⟨(R (R Z3205 u118 118) u128 128),Z7218,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3500,Z7799,(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),Z4616,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1788,(R Z5762 u106 106),Z1788,Z1788⟩,⟨Z2634,Z6496,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z346 4),Z3712,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,(R (R Z5036 u48 48) u112 112),Z1300,Z1300⟩,⟨Z1968,Z6016,Z1968,Z1968⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6642,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z577 68),Z3875,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,(R (R Z5400 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2157,Z6174,Z2157,Z2157⟩,⟨(R u57 Z3011 57),Z6982,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z754 u77 77),(R Z4348 u91 91),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R (R Z1604 u87 87) u91 91),Z5579,(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R Z2347 u77 77),Z6330,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u64 Z3271 64),(R Z7301 u77 77),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3568,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1104 86),(R (R Z4663 u48 48) u112 112),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u4 Z1831 4),Z5816,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2692 u56 56),Z6533,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z387,Z3738,Z387,Z387⟩,⟨Z1336,(R Z5234 u87 87),Z1336,Z1336⟩,⟨Z2002,Z6056,Z2002,Z2002⟩,⟨(R u57 Z2918 57),Z6692,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4080,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1513,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1513,Z1513⟩,⟨Z2219,Z6210,Z2219,Z2219⟩,⟨(R u64 Z3070 64),Z7045,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u78 Z798 78),Z4402,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1623,(R (R Z5632 u48 48) u112 112),Z1623,Z1623⟩,⟨Z2416,Z6374,Z2416,Z2416⟩,⟨Z3351,Z7434,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,Z7608,(R u65 Z26 65)⟩,⟨Z922,Z4464,Z922,Z922⟩,⟨(R u1 Z1677 1),(R (R Z5688 u48 48) u112 112),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2450 u112 112),Z6430,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3621,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1155,Z4724,Z1155,Z1155⟩,⟨(R u53 Z1888 53),Z5856,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2726 53),Z6572,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3794,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1396,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1396,Z1396⟩,⟨Z2034,Z6092,Z2034,Z2034⟩,⟨(R u121 Z2942 121),Z6906,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z708,(R Z4236 u87 87),Z708,Z708⟩,⟨Z1553,(R Z5494 u91 91),Z1553,Z1553⟩,⟨Z2266,(R Z6266 u77 77),Z2266,Z2266⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7184 u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3469,Z7750,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4562 u48 48) u106 106) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1744,(R (R Z5733 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2581,Z6466,Z2581,Z2581⟩⟩,⟨⟨Z316,Z3680,Z316,Z316⟩,⟨(R u57 Z1251 57),Z4983,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1945,Z5989,Z1945,Z1945⟩,⟨(R u117 Z2751 117),Z6612,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z546,Z3839,Z546,Z546⟩,⟨(R Z1442 u91 91),(R (R Z5345 u48 48) u112 112),(R Z1442 u91 91),(R Z1442 u91 91)⟩,⟨(R u57 Z2093 57),Z6138,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2974 121),Z6933,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z736,Z4294,Z736,Z736⟩,⟨Z1570,Z5541,Z1570,Z1570⟩,⟨Z2316,Z6309,Z2316,Z2316⟩,⟨Z3211,Z7248,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3506,Z7827,(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R (R Z4623 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1799,(R (R (R Z5772 u48 48) u106 106) u112 112),Z1799,Z1799⟩,⟨Z2646,Z6506,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z353 4),Z3719,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,(R (R Z5041 u48 48) u112 112),Z1311,Z1311⟩,⟨(R Z1975 u118 118),Z6030,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2846 117),Z6656,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3879,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1474,Z5407,Z1474,Z1474⟩,⟨Z2190,Z6184,Z2190,Z2190⟩,⟨(R u57 Z3015 57),Z6996,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z758,(R Z4364 u91 91),Z758,Z758⟩,⟨(R u64 Z1610 64),Z5597,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2356,Z6336,Z2356,Z2356⟩,⟨Z3317,(R Z7329 u77 77),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3575,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1114 86),(R (R Z4667 u48 48) u112 112),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u4 Z1837 4),(R (R Z5821 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2698 120),Z6540,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u1 Z405 1),Z3753,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1340,(R Z5242 u87 87),Z1340,Z1340⟩,⟨Z2007,Z6062,Z2007,Z2007⟩,⟨(R u57 Z2926 57),(R Z6776 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4096 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1530,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1530,Z1530⟩,⟨Z2224,Z6216,Z2224,Z2224⟩,⟨Z3086,(R Z7064 u77 77),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z845 65),Z4420,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1633,(R (R Z5637 u48 48) u112 112),Z1633,Z1633⟩,⟨Z2420,Z6390,Z2420,Z2420⟩,⟨Z3357,Z7464,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38231 ok38231)
