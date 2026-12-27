import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s32936 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227927) (lf 286725) (lf 286725)) (node (lf 12282306727) (lf 100067101294636) (lf 12282306727) (lf 12282306727)) (node (lf 47834058006599) (lf 846764697520144416) (lf 47834058006599) (lf 47834058006599)) (node (lf 811075) (lf 8117261029244364079126) (lf 811075) (lf 811075))) (node (node (lf 1812045835) (lf 3490127) (lf 1812045835) (lf 1812045835)) (node (lf 11879637135) (lf 136351656640566) (lf 11879637135) (lf 11879637135)) (node (lf 114912724082885) (lf 999902478013808700) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958091) (lf 6936714446720102334490) (lf 1958091) (lf 1958091))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 119861129461846) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823360118984) (lf 8191291194421656813580) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 811059) (lf 8117540257918819696672) (lf 811059) (lf 811059))) (node (node (lf 14832279693) (lf 1026922978548154426) (lf 14832279693) (lf 14832279693)) (node (lf 12685107373) (lf 1022413881966198798) (lf 12685107373) (lf 12685107373)) (node (lf 136903762043033) (lf 6051207677487115059220) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056315) (lf 7969876248729490063420) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335435) (lf 3260711) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 131952938975276) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489772093574) (lf 1130511269615927332) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 7674584207470803320854) (lf 1892455) (lf 1892455))) (node (node (lf 11610988683) (lf 3211609) (lf 11610988683) (lf 11610988683)) (node (lf 1450033) (lf 9298140900131284402234) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 1022435876628267088) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 8191210137324945391642) (lf 8389501005) (lf 8389501005))) (node (node (lf 819738705199775878) (lf 3539327) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307581975) (lf 9371972930014716657754) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 7010438366023221690382) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 8191201135623248773156) (lf 1859763) (lf 1859763))) (node (node (lf 4228128783) (lf 13825531982) (lf 4228128783) (lf 4228128783)) (node (lf 8523341879) (lf 1022420479438716948) (lf 8523341879) (lf 8523341879)) (node (lf 104576584816600607743361050) (lf 6493974571253223391252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1139548161054703836) (lf 8117459212916736180292) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 319495) (lf 3211577) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 9371864822732938641460) (lf 12550758539) (lf 12550758539)) (node (lf 1646789) (lf 846773493613166640) (lf 1646789) (lf 1646789)) (node (lf 16712081637) (lf 990874387568066582) (lf 16712081637) (lf 16712081637))) (node (node (lf 2214731789) (lf 3391845) (lf 2214731789) (lf 2214731789)) (node (lf 16174686377) (lf 119860458373196) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 6936642381429482881036) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751535) (lf 6494001599448057430048) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268893333) (lf 1080958477495304236) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813337) (lf 139654889193596) (lf 31339772813337) (lf 31339772813337)) (node (lf 65427317923927) (lf 6051252710184853962766) (lf 65427317923927) (lf 65427317923927)) (node (lf 16712114357) (lf 7674728331454972461094) (lf 16712114357) (lf 16712114357))) (node (node (lf 158331889188880) (lf 1080983766262743130) (lf 158331889188880) (lf 158331889188880)) (node (lf 12752224432) (lf 846759199962005526) (lf 12752224432) (lf 12752224432)) (node (lf 68725718605901) (lf 6936723450620822208532) (lf 68725718605901) (lf 68725718605901)) (lf 8523817073))) (node (node (node (lf 1253511) (lf 3227973) (lf 1253511) (lf 1253511)) (node (lf 130304007577765) (lf 9371972909123995729972) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 124809065988152) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 8117450180428713984022) (lf 892971) (lf 892971))) (node (node (lf 7674638256168252850316) (lf 3539307) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 136353267253326) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125265038) (lf 6936696424625011425292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210993) (lf 990879885126205472) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805797005) (lf 1080962875541815348) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029098) (lf 1130491476795719692) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976631447) (lf 846754799298215950) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130791) (lf 936852081955274808) (lf 16712130791) (lf 16712130791))) (node (node (lf 88255274414894044227608580) (lf 17046683655) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 46734412161093) (lf 846761398985261082) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364418639) (lf 7231979442191768993812) (lf 69825364418639) (lf 69825364418639)) (lf 3260681)))) (node (node (node (node (lf 548871) (lf 3211553) (lf 548871) (lf 548871)) (node (lf 15503646887) (lf 9371783753541599313964) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 1130512368859136032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 6493974572352735019030) (lf 1859779) (lf 1859779))) (node (node (lf 11476770955) (lf 3260753) (lf 11476770955) (lf 11476770955)) (node (lf 16040468623) (lf 9372080996614564446262) (lf 16040468623) (lf 16040468623)) (node (lf 112713566560397) (lf 1022431477373730878) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 792718200571035674) (lf 2056395) (lf 2056395))) (node (node (lf 10182981044251920580612) (lf 3391869) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098981675319574676) (lf 131955757547606) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1080978823360086160) (lf 5903624714399380570126) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056437) (lf 8117360116132747804708) (lf 2056437) (lf 2056437))) (node (node (lf 990879889287708812) (lf 981896877879017548) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16980091061) (lf 1022431474152505358) (lf 16980091061) (lf 16980091061)) (node (lf 1117012018962432152) (lf 6936651393026784149524) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007675) (lf 8191246184813662093372) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597603) (lf 3457325) (lf 1597603) (lf 1597603)) (node (lf 3020251171) (lf 8855464070661142249516) (lf 3020251171) (lf 3020251171)) (node (lf 5436416071) (lf 1130525563267301412) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 7305658333195195957270) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758734477) (lf 3342681) (lf 13758734477) (lf 13758734477)) (node (lf 1369155862660448272) (lf 131953878499386) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1695823) (lf 1022438076188426328) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 8117504225823265783834) (lf 16980517101) (lf 16980517101))) (node (node (lf 963870385950048390) (lf 819749699107340332) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841255) (lf 136354743648356) (lf 105015642841255) (lf 105015642841255)) (node (lf 51132995625029) (lf 8117243010447808053262) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 8191246171619522560036) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228079639) (lf 1089620) (lf 4228079639) (lf 4228079639)) (node (lf 1564855) (lf 1130511268542185492) (lf 1564855) (lf 1564855)) (node (lf 121510733439131) (lf 7231844334202947633172) (lf 121510733439131) (lf 121510733439131)) (node (lf 9335178535360133824700) (lf 8191345269503022563398) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1368199) (lf 3326265) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 1026919677798547508) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 1022431476434206768) (lf 1663051) (lf 1663051)) (node (lf 16711983273) (lf 7305757412386998288406) (lf 16711983273) (lf 16711983273))) (node (node (lf 5436088337) (lf 3539301) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 136353133035596) (lf 3959857203) (lf 3959857203)) (node (lf 131406606508239) (lf 6493929530858903093260) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523735119) (lf 7674593220167616217120) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877013) (lf 1144008872412823596) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289750265880) (lf 9372081021903331885156) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103367511432038939215151174) (lf 7010483402019495477262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 999895880608186416) (lf 2023543) (lf 2023543))) (node (node (lf 2617548835) (lf 15301910628) (lf 2617548835) (lf 2617548835)) (node (lf 12617908384) (lf 1022424877619511318) (lf 12617908384) (lf 12617908384)) (node (lf 139103053766861) (lf 8191147083631627206676) (lf 139103053766861) (lf 139103053766861)) (lf 3162371))) (node (node (node (lf 1253509) (lf 3162439) (lf 1253509) (lf 1253509)) (node (lf 130304812884133) (lf 9372080995515052818484) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458688581) (lf 855787289937690684) (lf 51132458688581) (lf 51132458688581)) (node (lf 909355) (lf 8191291199919214952470) (lf 909355) (lf 909355))) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834789) (lf 14362001492) (lf 33538661834789) (lf 33538661834789)) (node (lf 12396716465226540220488) (lf 8191075021639542636556) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194321) (lf 7674692299359418548256) (lf 16175194321) (lf 16175194321))) (node (node (lf 12684845205) (lf 981884783251111990) (lf 12684845205) (lf 12684845205)) (node (lf 9224227823600260169882) (lf 846753702403866636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191327264458147414166) (lf 7674692289463813898254) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 936853181466918968) (lf 17114783959) (lf 17114783959))) (node (node (lf 99517413531813) (lf 1135032459483644004) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 1022431474957811738) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 8117423157731438084116) (lf 122610245099727) (lf 122610245099727)) (lf 3195149)))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 11543412780) (lf 3288670247) (lf 3288670247)) (node (lf 118211393167559) (lf 1130524463487221792) (lf 118211393167559) (lf 118211393167559)) (node (lf 13134604257418382426148) (lf 7231844335302459260950) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 13624270987) (lf 3473749) (lf 13624270987) (lf 13624270987)) (node (lf 12819161231) (lf 113262180548666) (lf 12819161231) (lf 12819161231)) (node (lf 130306960662733) (lf 1022431477776384068) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 8191147086930162090010) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 3506557) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 9298194958719975735382) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 7674512145478718750734) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 882795691481956388) (lf 2056439) (lf 2056439))) (node (node (lf 990895282853150860) (lf 13691314252) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12685058221) (lf 675621314609987604) (lf 12685058221) (lf 12685058221)) (node (lf 52233044189259) (lf 7969669061156398088212) (lf 52233044189259) (lf 52233044189259)) (node (lf 2056379) (lf 8191345264005464424508) (lf 2056379) (lf 2056379)))) (node (node (node (lf 303109) (lf 3260721) (lf 303109) (lf 303109)) (node (lf 1417387) (lf 100067638165556) (lf 1417387) (lf 1417387)) (node (lf 5973352521) (lf 1022420480646676518) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 6936768487716607623190) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593089371192508422) (lf 3473755) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686381) (lf 8855464078357723643962) (lf 16174686381) (lf 16174686381)) (node (lf 43435743043599) (lf 1130525567025397852) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676941) (lf 6125057710773940551712) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410071) (lf 94566926155820) (lf 3825410071) (lf 3825410071)) (node (lf 135801968320663) (lf 136354877866086) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133264076821) (lf 693632411698937870) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566565) (lf 846767993437749286) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375858203) (lf 139646903238740) (lf 6375858203) (lf 6375858203)) (node (lf 140200551866551) (lf 1130524462681915412) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224371956933029675210) (lf 8191075026037589147668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 140203773386943))) (node (node (node (lf 204817) (lf 3473723) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 119858847760436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521091) (lf 1130525564072607792) (lf 6107521091) (lf 6107521091)) (node (lf 1117024664420122792) (lf 8191201127926667378710) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 11879456911) (lf 3457383) (lf 11879456911) (lf 11879456911)) (node (lf 12282405043) (lf 1080977167783460942) (lf 12282405043) (lf 12282405043)) (node (lf 122609439694991) (lf 8117243009348296425484) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974511) (lf 7305703374689027883040) (lf 1974511) (lf 1974511))) (node (node (lf 6107389979) (lf 918833289090400308) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487963) (lf 9298276037806919712880) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311441748167) (lf 8117288046444081840142) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 7305793455477668479024) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013854883) (lf 16107233392) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1022438071759241238) (lf 13356277955) (lf 13356277955)) (node (lf 138553297944780) (lf 972858889278521364) (lf 138553297944780) (lf 138553297944780)) (lf 3293443))) (node (node (node (lf 1384593) (lf 3342663) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 113261912113206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 891816086956720188) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 6936696432321592819738) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403094675) (lf 3473779) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 15301640276) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396716465226405969936) (lf 7674638245168773726220) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085498367919390896) (lf 7674701306558673305632) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14832607387) (lf 1135007170581987382) (lf 14832607387) (lf 14832607387)) (node (lf 68723570860077) (lf 1022431474018287628) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798001593970114710) (lf 7674701296663068655630) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 936856480001851448) (lf 16577650871) (lf 16577650871))) (node (node (lf 8412490009117514285188) (lf 810742496564248620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342723) (lf 1022439171539320858) (lf 112713432342723) (lf 112713432342723)) (node (lf 1144036915530088654) (lf 6051225692985136201750) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 119858310889516) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 846766896543399972) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547845) (lf 8191075027137100775446) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 1071953479747289230) (lf 1144016568389894202) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 121509793800333) (lf 1022439174357893188) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 7010609509406131847194) (lf 7584194605) (lf 7584194605))) (node (node (lf 84023517546404981246148614) (lf 3408255) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 131956025983066) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698602707) (lf 6051207674188580175886) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 7231970443788607258660) (lf 2056419) (lf 2056419))) (node (node (lf 6375612443) (lf 1144026464598868044) (lf 6375612443) (lf 6375612443)) (node (lf 1564735) (lf 1022407285298987028) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 6936669407425293664276) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852565098911132447113276) (lf 7969930293024530235454) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1351813) (lf 3408183) (lf 1351813) (lf 1351813)) (node (lf 1400995) (lf 102266661453876) (lf 1400995) (lf 1400995)) (node (lf 14564270279) (lf 1022438072832983078) (lf 14564270279) (lf 14564270279)) (node (lf 16712081639) (lf 8191147084731138834454) (lf 16712081639) (lf 16712081639))) (node (node (lf 1140973581) (lf 3277149) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 9372080998813587701818) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929432590) (lf 7674485122781442850828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906480301) (lf 7010501426313609642016) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893717) (lf 11543830572) (lf 5972893717) (lf 5972893717)) (node (lf 1107986125593821334) (lf 138554572243056) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762974726246480931749908) (lf 7305604285601620901902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852564533) (lf 8117414160427787976742) (lf 7852564533) (lf 7852564533))) (node (node (lf 6375858191) (lf 14630821978) (lf 6375858191) (lf 6375858191)) (node (lf 12819341473) (lf 1022405086409916438) (lf 12819341473) (lf 12819341473)) (node (lf 9224371956382669815962) (lf 7674584206371291693076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1148555359906676926))) (node (node (node (lf 598057) (lf 3547567) (lf 598057) (lf 598057)) (node (lf 103915460059301) (lf 136351522422836) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698520779) (lf 104460248924216) (lf 14698520779) (lf 14698520779)) (node (lf 1117024664285675688) (lf 8191210135125922136086) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14026940557) (lf 3391851) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 9298140911126400680014) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125297862) (lf 6051252709085342334988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 846764694902865952) (lf 17114718415) (lf 17114718415))) (node (node (lf 14698111115) (lf 12080021511) (lf 14698111115) (lf 14698111115)) (node (lf 94905178115550791936065562) (lf 124807724097604) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881943) (lf 8191093037137563779086) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 8191246178216592326704) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894341157) (lf 16644104312) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1022405086678351898) (lf 14161600707) (lf 14161600707)) (node (lf 6376087639) (lf 7674692292762348781588) (lf 6376087639) (lf 6376087639)) (lf 3383707))) (node (node (node (lf 1646761) (lf 3490125) (lf 1646761) (lf 1646761)) (node (lf 11879669927) (lf 119858981978166) (lf 11879669927) (lf 11879669927)) (node (lf 100344827885064449117683724) (lf 1022435875286089788) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941707) (lf 7674566195271317061658) (lf 1941707) (lf 1941707))) (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 16912449620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178595529) (lf 8117414146134136815628) (lf 132505178595529) (lf 132505178595529)) (node (lf 974947) (lf 7969876233336327274528) (lf 974947) (lf 974947))) (node (node (lf 12684894349) (lf 12482723845) (lf 12684894349) (lf 12684894349)) (node (lf 1548475) (lf 1022401787338113038) (lf 1548475) (lf 1548475)) (node (lf 12691760790363645214744) (lf 8117450176030667472910) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13872496543863466033208) (lf 7231979464182001549372) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1368103) (lf 8855247897879028072492) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 1022413883174158368) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139652943757518) (lf 7010456384819777716246) (lf 139652943757518) (lf 139652943757518)) (lf 3293461))))) (node (node (node (node (node (lf 548869) (lf 3490079) (lf 548869) (lf 548869)) (node (lf 12282290339) (lf 102266124582956) (lf 12282290339) (lf 12282290339)) (node (lf 56630151028807) (lf 1022420480244023328) (lf 56630151028807) (lf 56630151028807)) (node (lf 811043) (lf 8191048005539336503318) (lf 811043) (lf 811043))) (node (node (lf 1812062219) (lf 3178833) (lf 1812062219) (lf 1812062219)) (node (lf 16040468647) (lf 138550679928886) (lf 16040468647) (lf 16040468647)) (node (lf 121510062301387) (lf 1022439173821022268) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 7674584209669826576410) (lf 1958059) (lf 1958059))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 9298140915524447191126) (lf 134702322458773) (lf 134702322458773)) (node (lf 941365585509941392) (lf 8191345237617185357836) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 8191345248612301635616) (lf 679987) (lf 679987))) (node (node (lf 14832607381) (lf 1026922978682372154) (lf 14832607381) (lf 14832607381)) (node (lf 16980091067) (lf 846754801915494414) (lf 16980091067) (lf 16980091067)) (node (lf 136354006221000) (lf 6124994653782087483412) (lf 136354006221000) (lf 136354006221000)) (node (lf 1024123) (lf 8117450201319434911804) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597579) (lf 3309863) (lf 1597579) (lf 1597579)) (node (lf 1384613) (lf 136350985551916) (lf 1384613) (lf 1384613)) (node (lf 8486466157489704943750) (lf 1022431475628900388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219142) (lf 8191093041535610290198) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 13758472331) (lf 3227993) (lf 13758472331) (lf 13758472331)) (node (lf 62125695672361) (lf 9371927876426256826426) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854109071898132620) (lf 1022438075651555408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 7674728324857902694426) (lf 8389500973) (lf 8389500973))) (node (node (lf 963853893275631750) (lf 3309953) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 9372081016405773746266) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 981902380672499858) (lf 7231799294908138962958) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1728691) (lf 7231979450987862016036) (lf 1728691) (lf 1728691))) (node (node (lf 6375612431) (lf 1135020364855738446) (lf 6375612431) (lf 6375612431)) (node (lf 12819325111) (lf 1130506870495608852) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825607806998102042) (lf 720657307998093332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1139548161054703804) (lf 8117504248913009967172) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 581639) (lf 3227961) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 113261777895476) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 1022420481317765168) (lf 14564335817) (lf 14564335817)) (node (lf 16175112393) (lf 999881586957025302) (lf 16175112393) (lf 16175112393))) (node (node (lf 3288473613) (lf 3424613) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 125358016593996) (lf 16174686353) (lf 16174686353)) (node (lf 122609573945543) (lf 7231790286609372577804) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584211023) (lf 747685502832132128) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805780631) (lf 1135001673023848492) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136309) (lf 9298194966416557129828) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775720983) (lf 6493974567954688507918) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549861) (lf 8117504232420335550502) (lf 16980549861) (lf 16980549861))) (node (node (lf 1319065) (lf 1135026961791287386) (lf 1319065) (lf 1319065)) (node (lf 12752224416) (lf 1022420479572934678) (lf 12752224416) (lf 12752224416)) (node (lf 68725718556749) (lf 7010510426915794632724) (lf 68725718556749) (lf 68725718556749)) (lf 8389599345))) (node (node (node (lf 1384583) (lf 3260741) (lf 1384583) (lf 1384583)) (node (lf 103915728511117) (lf 9371981916323250487348) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 124809334456376) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 7674737329858134196246) (lf 909411) (lf 909411))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 138552290541646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092016033906830) (lf 7231844329804901122060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194609) (lf 999887084515164192) (lf 7584194609) (lf 7584194609))) (node (node (lf 12684894363) (lf 1135006071070359604) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150620029082) (lf 1022407284762116108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 118211661586583) (lf 990869989521555470) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 972880879511109688) (lf 16712130775) (lf 16712130775))) (node (node (lf 99517413499043) (lf 17046757502) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505183301) (lf 1022424877887946778) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376054863) (lf 7305766418486741418004) (lf 6376054863) (lf 6376054863)) (lf 3293449)))) (node (node (node (node (lf 548875) (lf 3244321) (lf 548875) (lf 548875)) (node (lf 8486322021408760414342) (lf 112161729380396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 1022431475360464928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 720658407509721110) (lf 1859747) (lf 1859747))) (node (node (lf 13624254603) (lf 3342673) (lf 13624254603) (lf 13624254603)) (node (lf 12819194023) (lf 112162668904506) (lf 12819194023) (lf 12819194023)) (node (lf 121510062301381) (lf 972881979761164350) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 7231916395095520575514) (lf 2056363) (lf 2056363))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 136353804124246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1080978823225868432) (lf 666610813934665742) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007267) (lf 8191147092427720228900) (lf 2007267) (lf 2007267))) (node (node (lf 990895282853200020) (lf 13690830853) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1548461) (lf 1022438071222370318) (lf 1548461) (lf 1548461)) (node (lf 1117012018962432152) (lf 7010438369321756573716) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072827) (lf 8117504244514963456060) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 9298239971626505338924) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 1022413883576811558) (lf 5973286983) (lf 5973286983)) (node (lf 16577781959) (lf 7674593214670058078230) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 136351925076026) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232238784583) (lf 999917871176597592) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177933) (lf 8191291202118238208026) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253401) (lf 837764097616855084) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 138553766936676) (lf 105015642841239) (lf 105015642841239)) (node (lf 51132995624981) (lf 8191029986742780477454) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131109) (lf 8191291207615796346916) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375563287) (lf 1106004) (lf 6375563287) (lf 6375563287)) (node (lf 17114325175) (lf 1022431474555158548) (lf 17114325175) (lf 17114325175)) (node (lf 121510733373595) (lf 7674566191972782178324) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 8191345275000580702288) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630343) (lf 3359035) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1080962874132299828) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1022438073504071728) (lf 5302231115) (lf 5302231115)) (node (lf 16712081609) (lf 7674692293861860409366) (lf 16712081609) (lf 16712081609))) (node (node (lf 5436219409) (lf 3359079) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 138552156323916) (lf 3959873587) (lf 3959873587)) (node (lf 122609573945487) (lf 6936651388628737638412) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194343) (lf 8117315077937450762272) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563942553) (lf 819754097153851444) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 9150666050922397696102) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103367511432038939215151126) (lf 7231844330904412749838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 8117414165925346115632) (lf 8523817079) (lf 8523817079))) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1022431474689376278) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 846758097833099284) (lf 14832853197) (lf 14832853197)) (lf 3195139))) (node (node (node (lf 1384581) (lf 3211591) (lf 1384581) (lf 1384581)) (node (lf 130303739076749) (lf 102266795671606) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 1130507972691607612) (lf 42336231399437) (lf 42336231399437)) (node (lf 811083) (lf 8191345243114743496726) (lf 811083) (lf 811083))) (node (node (lf 5570207763) (lf 3359091) (lf 5570207763) (lf 5570207763)) (node (lf 33538661834773) (lf 1080981565829988436) (lf 33538661834773) (lf 33538661834773)) (node (lf 12396576851988690042896) (lf 7231862344203410636812) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16175177937) (lf 7969840204539308245024) (lf 16175177937) (lf 16175177937))) (node (node (lf 14832328853) (lf 12214902838) (lf 14832328853) (lf 14832328853)) (node (lf 1548349) (lf 1022420478901846028) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571222) (lf 7969840194643703595022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783927) (lf 972881979022753848) (lf 17114783927) (lf 17114783927))) (node (node (lf 125905692598437) (lf 1135033558861054054) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 1130517866014703642) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612375) (lf 8191210134026410508308) (lf 140202699612375) (lf 140202699612375)) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 1116987273641623596) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 1022439171941974048) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076771388835266596) (lf 7305631311597431685142) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476885643) (lf 3490133) (lf 11476885643) (lf 11476885643)) (node (lf 16040583311) (lf 8855364999165921312826) (lf 16040583311) (lf 16040583311)) (node (lf 121510062301325) (lf 1022435875822960708) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194661) (lf 846761396367982618) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 3539325) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930803) (lf 9372081014206750490710) (lf 34638441930803) (lf 34638441930803)) (node (lf 5704933443) (lf 8191020979543525720078) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 936838887815708708) (lf 2023651) (lf 2023651))) (node (node (lf 2214813719) (lf 1026932874152804428) (lf 2214813719) (lf 2214813719)) (node (lf 139100905971885) (lf 1130488178797658132) (lf 139100905971885) (lf 139100905971885)) (node (lf 52233044189211) (lf 8191029990041315360788) (lf 52233044189211) (lf 52233044189211)) (node (lf 2072701) (lf 7969876249829001691198) (lf 2072701) (lf 2072701)))) (node (node (node (lf 565253) (lf 3375413) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 9297978767246163886132) (lf 11611234467) (lf 11611234467)) (node (lf 12101460473106039095364) (lf 1022424878693253158) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175128805) (lf 7231916392896497319958) (lf 16175128805) (lf 16175128805))) (node (node (lf 13892722831) (lf 3490139) (lf 13892722831) (lf 13892722831)) (node (lf 1450153) (lf 9371972912422530613306) (lf 1450153) (lf 1450153)) (node (lf 52232104501263) (lf 5903597691702104670220) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676909) (lf 6493992592248802672672) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893719) (lf 963864887183458348) (lf 5972893719) (lf 5972893719)) (node (lf 855784546461073558) (lf 138553901154406) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48933972254741) (lf 6936669404126758780942) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 936839987327336486) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228046863) (lf 14362386518) (lf 4228046863) (lf 4228046863)) (node (lf 17114325179) (lf 1130525562193559572) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 6936714443421567451156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1148555360443678942))) (node (node (node (lf 335889) (lf 3506491) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 9371927873127721943092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107521035) (lf 103360737280056) (lf 6107521035) (lf 6107521035)) (node (lf 1080990369708572840) (lf 7305766419586253045782) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 14026940559) (lf 3506535) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 117661569302606) (lf 12550840499) (lf 12550840499)) (node (lf 122609439662223) (lf 8191029985643268849676) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718439) (lf 7674638256163890004000) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627475) (lf 98961684070407) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 9372063014101892137072) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748119) (lf 8191075022739054264334) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 7674728336952530599984) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013887651) (lf 16643981317) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 1130524462816133142) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 990873288056438804) (lf 1826911) (lf 1826911)) (lf 3326211))) (node (node (node (lf 1646737) (lf 3457353) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 12214501430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140365) (lf 936852083230507068) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958125) (lf 7010483408616565243930) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 3506547) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 15435874388) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858317001) (lf 8117360102938608271372) (lf 114912858317001) (lf 114912858317001)) (node (lf 958563) (lf 8117423164328507850784) (lf 958563) (lf 958563))) (node (node (lf 10805747853) (lf 918836587491065914) (lf 10805747853) (lf 10805747853)) (node (lf 68723570810925) (lf 1022438071088152588) (lf 68723570810925) (lf 68723570810925)) (node (lf 1777753) (lf 8117423154432903200782) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 990906273405468728) (lf 2039929) (lf 2039929))) (node (node (lf 8412526037914533249156) (lf 8043591158634331406380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 1130525562596212762) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610177982670) (lf 6493947550754970746902) (lf 122610177982670) (lf 122610177982670)) (lf 3195157)))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 9371927868729675431980) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 1022420480512458788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547813) (lf 738672806019235862) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652990688889487364) (lf 3473751) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176731369614) (lf 117660227125306) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130305886822541) (lf 1022435875957178438) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501029) (lf 8117414153830718210074) (lf 8389501029) (lf 8389501029))) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 136354072559706) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134467) (lf 6493929531958414721038) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 7674692301558441803812) (lf 2056403) (lf 2056403))) (node (node (lf 2214780943) (lf 963883579015348302) (lf 2214780943) (lf 2214780943)) (node (lf 4228341815) (lf 124804502323220) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357961290) (lf 7674539170375017906196) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104664527069) (lf 8117540274411494113342) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1613957) (lf 3424567) (lf 1613957) (lf 1613957)) (node (lf 1532075) (lf 9371783757939645825076) (lf 1532075) (lf 1532075)) (node (lf 1646791) (lf 1130524463889874982) (lf 1646791) (lf 1646791)) (node (lf 16175128745) (lf 846759197344727062) (lf 16175128745) (lf 16175128745))) (node (node (lf 2214731791) (lf 3318163) (lf 2214731791) (lf 2214731791)) (node (lf 11879686289) (lf 113263388508236) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644899552838074382) (lf 8190993956846249820172) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007367613317292) (lf 7674584212968361459744) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825475609) (lf 1026915281966759980) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974220062870) (lf 139654083887216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1761367) (lf 7674539167076483022862) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 7674701309857208188966) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551960982613844508694) (lf 14630838362) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12819243169) (lf 792716004433461270) (lf 12819243169) (lf 12819243169)) (node (lf 1810525) (lf 8117306064141126238228) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054))) (node (node (node (lf 79791760605869320014184452) (lf 3490115) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 138550545711156) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 124807723647032) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 7305793441184017317910) (lf 909421) (lf 909421))) (node (node (lf 11879587985) (lf 3441003) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 125358150811726) (lf 12282388643) (lf 12282388643)) (node (lf 8191291231262545068174) (lf 6125039685380314759180) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2089199) (lf 855771894291824672) (lf 2089199) (lf 2089199))) (node (node (lf 14698373275) (lf 12080701492) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 124809334710364) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804250415303) (lf 6936723447322287325198) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 8117504237917893689392) (lf 7986798647) (lf 7986798647))) (node (node (lf 88253503491431971867082756) (lf 16912523388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 1130491477735243802) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451407) (lf 7969840197942238478356) (lf 69825364451407) (lf 69825364451407)) (lf 3178761))) (node (node (node (lf 7379454317793767374980) (lf 3359055) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819243179) (lf 125356540198966) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939109294114947084) (lf 1130522266342981692) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941675) (lf 8117288053041151606810) (lf 1941675) (lf 1941675))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 17046683732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595473) (lf 8191201122429109239820) (lf 132505178595473) (lf 132505178595473)) (node (lf 974931) (lf 8117450185926272122912) (lf 974931) (lf 974931))) (node (node (lf 14832377997) (lf 12483338298) (lf 14832377997) (lf 14832377997)) (node (lf 16980091067) (lf 1130488178395004942) (lf 16980091067) (lf 16980091067)) (node (lf 103972048106303450790821912) (lf 8191345238716696985614) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712130777) (lf 7969849227131725791292) (lf 16712130777) (lf 16712130777))) (node (node (lf 10846928731713944436742) (lf 9297969755648862617644) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1026932878448541828) (lf 1130500274231050272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 7231817313704694988822) (lf 1859683) (lf 1859683)) (lf 3326229))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 90119) (lf 90119)) (node (lf 15503515811) (lf 8412553061706957799468) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 1022424878290599968) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 6051252714582900473878) (lf 1876195) (lf 1876195))) (node (node (lf 9597722763) (lf 3211601) (lf 9597722763) (lf 9597722763)) (node (lf 12819243151) (lf 139650191573046) (lf 12819243151) (lf 12819243151)) (node (lf 114912724082829) (lf 1130525564877914172) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 8117306067439661121562) (lf 1859787) (lf 1859787))) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 846776247694688404) (lf 125358687682646) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8855378520966094717072) (lf 5534689832924518449166) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111830139851395718072385586) (lf 747687701855387684) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832607373) (lf 1080966174076698682) (lf 14832607373) (lf 14832607373)) (node (lf 12685058221) (lf 1022424877082640398) (lf 12685058221) (lf 12685058221)) (node (lf 119311374549144) (lf 6493929535256949604372) (lf 119311374549144) (lf 119311374549144)) (node (lf 1040507) (lf 8191237177614407335996) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 1450153) (lf 138550008840236) (lf 1450153) (lf 1450153)) (node (lf 1646665) (lf 1022438072698765348) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 6494001593950499291158) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11611021453) (lf 3277145) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672337) (lf 125356808634426) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854107422429315212) (lf 1130524466708447312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 7674737332057157451802) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026202252887867526) (lf 810742499852582956) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 126459138850916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076883) (lf 7305586271203111387150) (lf 51133264076883) (lf 51133264076883)) (node (lf 9224480056518695862450) (lf 8117423166527531106340) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375858209) (lf 1144027564110495822) (lf 6375858209) (lf 6375858209)) (node (lf 1564859) (lf 1130507970007253012) (lf 1564859) (lf 1564859)) (node (lf 122610379350227) (lf 6936696429023057936404) (lf 122610379350227) (lf 122610379350227)) (node (lf 1139548161054572732) (lf 8191291225207982391364) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1171591) (lf 3277113) (lf 1171591) (lf 1171591)) (node (lf 24741897609229) (lf 9371873829932193398836) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712329) (lf 1022424879364341808) (lf 1712329) (lf 1712329)) (node (lf 16175112361) (lf 7010609507207108591638) (lf 16175112361) (lf 16175112361))) (node (node (lf 5435957261) (lf 3457381) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 126457528238156) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 8191020978444014092300) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735143) (lf 6936723457217891975200) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563877015) (lf 1135001673158066220) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 9298240002412830916708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106488855) (lf 720654009463209998) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 8191291208715307974694) (lf 16980549813) (lf 16980549813))) (node (node (lf 1319057) (lf 1135026961925505114) (lf 1319057) (lf 1319057)) (node (lf 104466222547104) (lf 1130506870629826582) (lf 104466222547104) (lf 104466222547104)) (node (lf 1567303803656110156) (lf 7674593213570546450452) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 211114689265784))) (node (node (node (lf 1646727) (lf 3293509) (lf 1646727) (lf 1646727)) (node (lf 130304007577741) (lf 9298239976024551850036) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504331) (lf 138003473989688) (lf 14698504331) (lf 14698504331)) (node (lf 1007727) (lf 8191246163922941165590) (lf 1007727) (lf 1007727))) (node (node (lf 1543675923) (lf 3375473) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 139651802185806) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 7674566187574735667212) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 7010609512704666730528) (lf 7583965233) (lf 7583965233))) (node (node (lf 14832378011) (lf 1135006071204577332) (lf 14832378011) (lf 14832378011)) (node (lf 9224227824150619963546) (lf 1022413881831981068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976533143) (lf 999877188910514190) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 990895278289027128) (lf 16712130743) (lf 16712130743))) (node (node (lf 125905692565667) (lf 1080989263820882020) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 1130511268944838682) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523604055) (lf 7674701299961603538964) (lf 8523604055) (lf 8523604055)) (lf 3326217)))) (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 9371864818334892130348) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1022435873407041568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 6936696430122569564182) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 3375445) (lf 10403045515) (lf 10403045515)) (node (lf 11476983951) (lf 8855355991966666555450) (lf 11476983951) (lf 11476983951)) (node (lf 130306155323589) (lf 1022435875420307518) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 7674638252865355120666) (lf 1663147) (lf 1663147))) (node (node (lf 10182981059645284720644) (lf 3441021) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857884217955877012) (lf 138552827412566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 6936642382528994508814) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 846766893926121508) (lf 2007251) (lf 2007251))) (node (node (lf 990895282853200012) (lf 13691297868) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 16980091053) (lf 1130524462279262222) (lf 16980091053) (lf 16980091053)) (node (lf 136354006106264) (lf 7231799298206673846292) (lf 136354006106264) (lf 136354006106264)) (node (lf 2089211) (lf 8117540273311982485564) (lf 2089211) (lf 2089211)))) (node (node (node (lf 106501) (lf 3211569) (lf 106501) (lf 106501)) (node (lf 3959775267) (lf 9372080991117006307372) (lf 3959775267) (lf 3959775267)) (node (lf 5436416069) (lf 124805710282790) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 8117315072439892623382) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 1450157) (lf 138550948364346) (lf 1450157) (lf 1450157)) (node (lf 44535523106831) (lf 1022439175700070488) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177901) (lf 8191327230915257237530) (lf 16175177901) (lf 16175177901))) (node (node (lf 1677910037) (lf 918828890909671468) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 139653278580836) (lf 100617327796375) (lf 100617327796375)) (node (lf 46734814781461) (lf 5903651735997144842254) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131093) (lf 8191345250811324891172) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228079631) (lf 126452763508820) (lf 4228079631) (lf 4228079631)) (node (lf 2089151) (lf 1022435872601735188) (lf 2089151) (lf 2089151)) (node (lf 122610245066907) (lf 7969714097152671875092) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523604031) (lf 8191345279398627213400) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 598023) (lf 3391803) (lf 598023) (lf 598023)) (node (lf 33538393350157) (lf 1144013269855010868) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 1130524464560963632) (lf 6107537483) (lf 6107537483)) (node (lf 16712081577) (lf 7969840199041750106134) (lf 16712081577) (lf 16712081577))) (node (node (lf 9731956877) (lf 3408231) (lf 9731956877) (lf 9731956877)) (node (lf 3691405347) (lf 139651667968076) (lf 3691405347) (lf 3691405347)) (node (lf 131405666967695) (lf 7231799293808627335180) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114734831) (lf 792721499105919008) (lf 17114734831) (lf 17114734831))) (node (node (lf 972865490711134356) (lf 837768495663366196) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1531963) (lf 9298240003512342544486) (lf 1531963) (lf 1531963)) (node (lf 103367511432038389123694614) (lf 7305631307199385174030) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 8117423173124600873008) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476967587) (lf 15436144742) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 1130517865746268182) (lf 4765294659) (lf 4765294659)) (node (lf 16980353243) (lf 855765297222058004) (lf 16980353243) (lf 16980353243)) (lf 3227907))) (node (node (node (lf 1646725) (lf 3260743) (lf 1646725) (lf 1646725)) (node (lf 6936768500368374268044) (lf 9371783759039157452854) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458688525) (lf 882808887701962812) (lf 51132458688525) (lf 51132458688525)) (node (lf 811051) (lf 6493974574551758274586) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 14630469716) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716465226540220432) (lf 8191093036038052151308) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177905) (lf 8117414157129253093408) (lf 16175177905) (lf 16175177905))) (node (node (lf 12684845197) (lf 12214919222) (lf 12684845197) (lf 12684845197)) (node (lf 33539064504365) (lf 1022424876948422668) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076770979996205891734) (lf 8117414147233648443406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 990896377800671288) (lf 16577781975) (lf 16577781975))) (node (node (lf 125906229502117) (lf 1135039056419192944) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 1022438072027676698) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699612367) (lf 8191345242015231868948) (lf 140202699612367) (lf 140202699612367)) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 117659287601196) (lf 3288670245) (lf 3288670245)) (node (lf 127007486173379) (lf 1130525562998865952) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906676933) (lf 7674566193072293806102) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624369291) (lf 3359063) (lf 13624369291) (lf 13624369291)) (node (lf 855780697633505422) (lf 12482936890) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130306155323533) (lf 1022438074846249028) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 936833390257569818) (lf 8389533805) (lf 8389533805))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 125358956118106) (lf 31339772796951) (lf 31339772796951)) (node (lf 5704933395) (lf 5682272792713718054926) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 999889283538419748) (lf 2023635) (lf 2023635))) (node (node (lf 2214813711) (lf 1080976069681348684) (lf 2214813711) (lf 2214813711)) (node (lf 16980091061) (lf 1022405086275698708) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278171) (lf 5903651739295679725588) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389566557) (lf 8117450202418946539582) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1155205) (lf 3424565) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 9371765743541136310324) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 1022425978204897318) (lf 13490512069) (lf 13490512069)) (node (lf 16711999717) (lf 7674638250666331865110) (lf 16711999717) (lf 16711999717))) (node (node (lf 927820697673220230) (lf 3539291) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450129) (lf 9298239979323086733370) (lf 1450129) (lf 1450129)) (node (lf 100949364644900102929465414) (lf 6493893502061884063756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 738678303577374752) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797333) (lf 981879285692973100) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974220161190) (lf 139653412798566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51132995510293) (lf 7010456380421731205134) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 990883183661088806) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375530511) (lf 14362402902) (lf 6375530511) (lf 6375530511)) (node (lf 17114325175) (lf 1022401787874983958) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 7010501419716539875348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1148555360443678910))) (node (node (node (lf 598033) (lf 3522875) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 125356405981236) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 124807186710584) (lf 13893214411) (lf 13893214411)) (node (lf 1117019166727536808) (lf 7674701301061115166742) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10805715085) (lf 3539303) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 9298122896727891165262) (lf 12148170915) (lf 12148170915)) (node (lf 131405532684431) (lf 8117261023746805940236) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 8117360113933724549152) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698111123) (lf 981883683739484212) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 9372081028500401651824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110881991) (lf 738668407972724750) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 8117450194722365145136) (lf 8523800663) (lf 8523800663))) (node (node (lf 8338730055520019054755) (lf 16644087928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1022439171270885398) (lf 14161584323) (lf 14161584323)) (node (lf 52232909938767) (lf 7010609506107596963860) (lf 52232909938767) (lf 52232909938767)) (lf 3416479))) (node (node (node (lf 1384601) (lf 3440973) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 117659958689846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 1022431477239513148) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941731) (lf 7231844337501482516506) (lf 1941731) (lf 1941731))) (node (node (lf 14161191059) (lf 3539315) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 16107044948) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595533) (lf 999876089398886412) (lf 132505178595533) (lf 132505178595533)) (node (lf 958547) (lf 8191210140623480274976) (lf 958547) (lf 958547))) (node (node (lf 12684894357) (lf 102263507550266) (lf 12684894357) (lf 12684894357)) (node (lf 12685107381) (lf 1130525561656688652) (lf 12685107381) (lf 12685107381)) (node (lf 48934106603593) (lf 8191210130727875624974) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528305946681) (lf 999913472794427448) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 1022407286104293408) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139652943790294) (lf 693636809745448982) (lf 139652943790294) (lf 139652943790294)) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 125355869110316) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 1130506871569350692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 6936714444521079078934) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797105876965343236) (lf 3490135) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176731336846) (lf 8412679170193105797178) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8707854109071898132676) (lf 1022438074980466758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 8191201130125690634266) (lf 7315693645) (lf 7315693645))) (node (node (lf 118209782161559) (lf 3473791) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307680295) (lf 138553095848026) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134419) (lf 675618013189423118) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 7969840206738331500580) (lf 2056371) (lf 2056371))) (node (node (lf 4228128791) (lf 981897977524863054) (lf 4228128791) (lf 4228128791)) (node (lf 69823216705591) (lf 137998641856532) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357961242) (lf 8117261028144852451348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664395965) (lf 8191327250706466537534) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 122887) (lf 3522871) (lf 122887) (lf 122887)) (node (lf 1400971) (lf 112162266251316) (lf 1400971) (lf 1400971)) (node (lf 14027399365) (lf 1130525563401519142) (lf 14027399365) (lf 14027399365)) (node (lf 16711999689) (lf 855766396733685782) (lf 16711999689) (lf 16711999689))) (node (node (lf 3288473615) (lf 3514795) (lf 3288473615) (lf 3288473615)) (node (lf 16174686381) (lf 13690896460) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300615) (lf 5903624713299868942348) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 8117306070738196004896) (lf 1957999) (lf 1957999))) (node (node (lf 5972959257) (lf 1026915282100977708) (lf 5972959257) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 138555109113976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106587159) (lf 8117261024846317568014) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980582645) (lf 8117423167627042734118) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613441822734) (lf 1026940570734198874) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12685025441) (lf 1022413882503069718) (lf 12685025441) (lf 12685025441)) (node (lf 51133398294605) (lf 8191093040436098662420) (lf 51133398294605) (lf 51133398294605)) (lf 8523849849))) (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 139650057355316) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 124807857881144) (lf 13893198019) (lf 13893198019)) (node (lf 893027) (lf 7674728322658879438870) (lf 893027) (lf 893027))) (node (node (lf 14027071633) (lf 3457387) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 126457662455886) (lf 12282388627) (lf 12282388627)) (node (lf 8781587041621250719886) (lf 6493974566855176880140) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958095) (lf 936836688792453152) (lf 1958095) (lf 1958095))) (node (node (lf 981886983751221386) (lf 1026919680013271092) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 138003608264798) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441649815) (lf 7674638246268285353998) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 8191345257408394657840) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274378863047984037892) (lf 16912539772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1022413882771505178) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 8117414150532183326740) (lf 6376087631) (lf 6376087631)) (lf 3211529))) (node (node (node (lf 1138699) (lf 3408207) (lf 1138699) (lf 1138699)) (node (lf 11879669903) (lf 126456051843126) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939107644646129676) (lf 990895278759051324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958115) (lf 8191075029336124031002) (lf 1958115) (lf 1958115))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 1135039055815114836) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178579145) (lf 8117423153333391573004) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 8117504229121800667168) (lf 974899) (lf 974899))) (node (node (lf 14832607393) (lf 12482723847) (lf 14832607393) (lf 14832607393)) (node (lf 12685107381) (lf 1022405085873045518) (lf 12685107381) (lf 12685107381)) (node (lf 12691900403601495359512) (lf 5682272796012252938260) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114393) (lf 8117423179721670639676) (lf 16712114393) (lf 16712114393))) (node (node (lf 10847144904496058220550) (lf 9371756731943835041836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026932878649892996) (lf 124805307629600) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 7305604289999667413014) (lf 827491) (lf 827491)) (lf 3162391))))) (node (node (node (node (node (lf 155655) (lf 3178785) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 8855274919476792344620) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687948871) (lf 1130511269347491872) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 6125039690877872898070) (lf 1892579) (lf 1892579))) (node (node (lf 10403029131) (lf 3244369) (lf 10403029131) (lf 10403029131)) (node (lf 16040583345) (lf 9298276005921082507318) (lf 16040583345) (lf 16040583345)) (node (lf 121509793849541) (lf 1022424880303865918) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859755) (lf 8191093043734633545754) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 3375485) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098981675319574692) (lf 126458199326806) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1080978823360118928) (lf 5682263785514463297550) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023669) (lf 6936723459416915230756) (lf 2023669) (lf 2023669))) (node (node (lf 846764701211852940) (lf 112159112200268) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548469) (lf 1022425976594284558) (lf 1548469) (lf 1548469)) (node (lf 136354006220952) (lf 675621311724306452) (lf 136354006220952) (lf 136354006220952)) (node (lf 1007707) (lf 8117459208518689669180) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597587) (lf 3440941) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 139649520484396) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 1130524463755657252) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 6936723451720333836310) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758505101) (lf 3293529) (lf 13758505101) (lf 13758505101)) (node (lf 1369121227708629008) (lf 126456320278586) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8707854109071898083468) (lf 1130525566220091472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 8191246166121964421146) (lf 16175177957) (lf 16175177957))) (node (node (lf 963870386017198214) (lf 810742499986800684) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730988573316399126) (lf 131956697071716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972369477) (lf 7674521152677973508110) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 8191210142822503530532) (lf 2007157) (lf 2007157))) (node (node (lf 1812127759) (lf 119855693643860) (lf 1812127759) (lf 1812127759)) (node (lf 17114325179) (lf 1022424877485293588) (lf 17114325179) (lf 17114325179)) (node (lf 122610379350171) (lf 7010483405318030360596) (lf 122610379350171) (lf 122610379350171)) (node (lf 1139548160517701820) (lf 8191345268403510935620) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1237127) (lf 3309881) (lf 1237127) (lf 1237127)) (node (lf 33538124898317) (lf 12080283700) (lf 33538124898317) (lf 33538124898317)) (node (lf 1777865) (lf 1130512369932877872) (lf 1777865) (lf 1777865)) (node (lf 16711983305) (lf 7231970436092025864214) (lf 16711983305) (lf 16711983305))) (node (node (lf 3288604689) (lf 3506533) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 131955086458956) (lf 3691421747) (lf 3691421747)) (node (lf 114912858267791) (lf 5903633720499123699724) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 7010510433512864399392) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805780629) (lf 1144008872278605868) (lf 10805780629) (lf 10805780629)) (node (lf 94300641405253634983526424) (lf 9372026978707803340900) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232641372183) (lf 6936696425724523053070) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 8191345251910836518950) (lf 16443547829) (lf 16443547829))) (node (node (lf 1335331) (lf 1144034161180262490) (lf 1335331) (lf 1335331)) (node (lf 12752126112) (lf 855766399216762902) (lf 12752126112) (lf 12752126112)) (node (lf 1567320846287716428) (lf 6936768486617095995412) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 211114689233008))) (node (node (node (lf 1187973) (lf 3342661) (lf 1187973) (lf 1187973)) (node (lf 103915460010125) (lf 9372026952319524274228) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 138003608223800) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 8117504223624242528278) (lf 909387) (lf 909387))) (node (node (lf 1812111379) (lf 3408241) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579221) (lf 9372081009808703979598) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434573) (lf 8117288045344570212364) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 7231970441589584003104) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094669) (lf 918834388467810358) (lf 10403094669) (lf 10403094669)) (node (lf 9224218816401005428890) (lf 124803965452300) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076798002144061571270) (lf 7010609502809062080526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 999902477677985848) (lf 17114783975) (lf 17114783975))) (node (node (lf 125906229436579) (lf 1135032459349426276) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 1130512368456482842) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523604047) (lf 7969849205141493235732) (lf 8523604047) (lf 8523604047)) (lf 3178765)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 113261241024556) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 1022438072430329888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426180) (lf 7010483406417541988374) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 12819193999) (lf 9371864826031473524794) (lf 12819193999) (lf 12819193999)) (node (lf 114912724033677) (lf 1022425980218163268) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 8117360110635189665818) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147925139) (lf 3473789) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319459988) (lf 139652339056726) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5839167571) (lf 7231790287708884205582) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 855774093315080228) (lf 2007219) (lf 2007219))) (node (node (lf 990895282450497676) (lf 13690830855) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 2072765) (lf 1130525561790906382) (lf 2072765) (lf 2072765)) (node (lf 1794139) (lf 7674521155976508391444) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 8191327249606954909756) (lf 2056411) (lf 2056411)))) (node (node (node (lf 172037) (lf 3244337) (lf 172037) (lf 172037)) (node (lf 3959775243) (lf 7527091336166825705524) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 846767996055027750) (lf 5973286981) (lf 5973286981)) (node (lf 15503777959) (lf 792716001547780118) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301739535) (lf 3440987) (lf 5301739535) (lf 5301739535)) (node (lf 11879686289) (lf 139650460008506) (lf 11879686289) (lf 11879686289)) (node (lf 61029271347279) (lf 1022439175968505948) (lf 61029271347279) (lf 61029271347279)) (node (lf 16980484325) (lf 8191345245313766752282) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214797335) (lf 927836090164428844) (lf 2214797335) (lf 2214797335)) (node (lf 105015642742935) (lf 131956831289446) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133264076869) (lf 6493947546356924235790) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121131061) (lf 8191147093527231856678) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375563279) (lf 138547525812308) (lf 6375563279) (lf 6375563279)) (node (lf 12819325111) (lf 1022438071625023508) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 8117288049742616723476) (lf 122610245001371) (lf 122610245001371)) (lf 115457101795695841518534718))) (node (node (node (lf 598021) (lf 3440955) (lf 598021) (lf 598021)) (node (lf 33538124849165) (lf 117659824472116) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 1022439173015715888) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664420122824) (lf 8117414151631694954518) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10805715087) (lf 3424615) (lf 10805715087) (lf 10805715087)) (node (lf 3691405331) (lf 13825114190) (lf 3691405331) (lf 3691405331)) (node (lf 122609439695047) (lf 7674521151578461880332) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194319) (lf 7231916398394055458848) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269787) (lf 918833288956182580) (lf 1269787) (lf 1269787)) (node (lf 34638710399027) (lf 9372081023002843512934) (lf 34638710399027) (lf 34638710399027)) (node (lf 122610110882003) (lf 7674566188674247294990) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 8191210149419573297200) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013838499) (lf 16107217008) (lf 12013838499) (lf 12013838499)) (node (lf 97322144410151951708749891) (lf 972859989528608790) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16980353229) (lf 936830091722686484) (lf 16980353229) (lf 16980353229)) (lf 3260675))) (node (node (node (lf 1253521) (lf 3293511) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 112162400469046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140421) (lf 1022424880169648188) (lf 51132727140421) (lf 51132727140421)) (node (lf 614443) (lf 720660606532976666) (lf 614443) (lf 614443))) (node (node (lf 10134659219) (lf 3424627) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 1144034160575987796) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396716465226540187664) (lf 7231916387398939181068) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16174948529) (lf 8191201133424225517600) (lf 16174948529) (lf 16174948529))) (node (node (lf 14832328845) (lf 1080963975053443126) (lf 14832328845) (lf 14832328845)) (node (lf 68723570860085) (lf 1130511268005314572) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798002144061472918) (lf 8191201123528620867598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 999903577189630008) (lf 16577781943) (lf 16577781943))) (node (node (lf 6641602578041397330052) (lf 7527082324569524437036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 1130524463084568602) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140202699579599) (lf 5903651740395191353366) (lf 140202699579599) (lf 140202699579599)) (lf 3260687)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 9298122878036193493036) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 124805576065060) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676901) (lf 8117288050842128351254) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731369638) (lf 1080966172667183162) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306960629957) (lf 1130524465903140932) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 990876586591322138) (lf 7584194637) (lf 7584194637))) (node (node (lf 5838921751) (lf 3383707) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930791) (lf 126458467762266) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107619411) (lf 5903633721598635327502) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 7010609514903689986084) (lf 2023603) (lf 2023603))) (node (node (lf 4228128795) (lf 1135019265209892940) (lf 4228128795) (lf 4228128795)) (node (lf 16980091053) (lf 1130491477332590612) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905995) (lf 6493947549655459119124) (lf 52232909905995) (lf 52232909905995)) (node (lf 8389369917) (lf 8191237178713918963774) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1220741) (lf 3473717) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 7527109350565335220276) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 1022431475763118118) (lf 14027399367) (lf 14027399367)) (node (lf 15504023721) (lf 8117360108436166410262) (lf 15504023721) (lf 15504023721))) (node (node (lf 1187857) (lf 3195229) (lf 1187857) (lf 1187857)) (node (lf 1974449) (lf 9372026955618059157562) (lf 1974449) (lf 1974449)) (node (lf 100949364644900102929465358) (lf 6936615359831718608908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484269) (lf 6936714450018637217824) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410069) (lf 11543814188) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974220161174) (lf 136355548954736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762974726248130400632900) (lf 7231817309306648477710) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564565) (lf 7010609516003201613862) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375858199) (lf 1135024762768031830) (lf 6375858199) (lf 6375858199)) (node (lf 12819341489) (lf 720658410395402262) (lf 12819341489) (lf 12819341489)) (node (lf 9224362949183415074970) (lf 7231862348601457147924) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1148555360443547838))) (node (node (node (lf 598041) (lf 3350935) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 131953475846196) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 138001326243896) (lf 13758980291) (lf 13758980291)) (node (lf 1117024664419893416) (lf 8117423158830949711894) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 11879456909) (lf 3359083) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 119860592590926) (lf 12148170899) (lf 12148170899)) (node (lf 131406606491791) (lf 8191048000041778364428) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958119) (lf 8191147090228696973344) (lf 1958119) (lf 1958119))) (node (node (lf 12550627467) (lf 12080685108) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 138001326563388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804653084887) (lf 6936714440123032567822) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800631) (lf 8191237171017337569328) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 16643981319) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1130525562327777302) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 7231970434992514236436) (lf 69825364451415) (lf 69825364451415)) (lf 3514795))) (node (node (node (lf 1646745) (lf 3457357) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 9298122883533751631926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 972880880249536572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056429) (lf 7305631313796454940698) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 16643981396) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858316945) (lf 7010609501709550452748) (lf 114912858316945) (lf 114912858316945)) (node (lf 958515) (lf 7674728328156437577760) (lf 958515) (lf 958515))) (node (node (lf 14832378005) (lf 981886982274367546) (lf 14832378005) (lf 14832378005)) (node (lf 12685107373) (lf 1022399588314824718) (lf 12685107373) (lf 12685107373)) (node (lf 66526426882133) (lf 7969876223440722624526) (lf 66526426882133) (lf 66526426882133)) (node (lf 8120901689) (lf 999920069864292408) (lf 8120901689) (lf 8120901689))) (node (node (lf 8412526040113757855876) (lf 8412526040109193527340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412634141899923931268) (lf 1022408385615937568) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139652943790286) (lf 6936669408524805292054) (lf 139652943790286) (lf 139652943790286)) (lf 3277077)))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 1204363) (lf 1204363)) (node (lf 1384615) (lf 126455380754476) (lf 1384615) (lf 1384615)) (node (lf 8486466154191170060422) (lf 1022424878559035428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 7010501420816051503126) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887797121270329483268) (lf 3178841) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1071961176328683662) (lf 119859250413626) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8117504253868195217548) (lf 1130525565549002822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 7969849208440028119066) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782145171) (lf 3506559) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307680279) (lf 139652607492186) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698569923) (lf 6936651389728249266190) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 8117414159328276348964) (lf 1859795) (lf 1859795))) (node (node (lf 6375612439) (lf 13825515598) (lf 6375612439) (lf 6375612439)) (node (lf 8523341883) (lf 846758100450377748) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357895706) (lf 6051252713483388846100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104127525053) (lf 8191345265104976052286) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 188423) (lf 3178809) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 9298077846437966217268) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 124806381371440) (lf 14564270277) (lf 14564270277)) (node (lf 16711999657) (lf 936831191234314262) (lf 16711999657) (lf 16711999657))) (node (node (lf 5435957263) (lf 3375461) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833297) (lf 117661435084876) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609573945547) (lf 6051198665889813790732) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584211047) (lf 8191093047033168429088) (lf 7584211047) (lf 7584211047))) (node (node (lf 5973155865) (lf 1035922481221517356) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775721031) (lf 8191048001141289992206) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 8191210143922015158310) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 1026940570868416602) (lf 1318945) (lf 1318945)) (node (lf 104466222547104) (lf 1130500273559961622) (lf 104466222547104) (lf 104466222547104)) (node (lf 68725718605909) (lf 747678905762365460) (lf 68725718605909) (lf 68725718605909)) (lf 8523849841))) (node (node (node (lf 1187975) (lf 3195205) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 9298185932829023305780) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 124808529051704) (lf 14698537163) (lf 14698537163)) (node (lf 893003) (lf 7969876227838769135638) (lf 893003) (lf 893003))) (node (node (lf 14027202705) (lf 3506539) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 131955220676686) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297806) (lf 720652909951582220) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 972865486348288032) (lf 1974385) (lf 1974385))) (node (node (lf 10805797013) (lf 1026919680147488820) (lf 10805797013) (lf 10805797013)) (node (lf 102816351084699) (lf 1022405085738827788) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804250415255) (lf 8191147080333092323342) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114800375) (lf 855787287454646328) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274414891845003001860) (lf 17046741118) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734143692867) (lf 1130500273828397082) (lf 46734143692867) (lf 46734143692867)) (node (lf 8523604059) (lf 8191201126827155750932) (lf 8523604059) (lf 8523604059)) (lf 3227913))) (node (node (node (lf 1006739467) (lf 3457359) (lf 1006739467) (lf 1006739467)) (node (lf 12819243175) (lf 131953610063926) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939109294114897932) (lf 1022438074309378108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056431) (lf 6493992588950267789338) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995749) (lf 1144046255204073556) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178579089) (lf 8191237151226128269324) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 8191291205416773091360) (lf 811091) (lf 811091))) (node (node (lf 12684796045) (lf 12483354682) (lf 12684796045) (lf 12684796045)) (node (lf 139100906021045) (lf 1130491476929937422) (lf 139100906021045) (lf 139100906021045)) (node (lf 136903762043081) (lf 5903633724897170210836) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905708437720) (lf 8191210156016643063868) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88859811120682653817520134) (lf 819749695819005996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 137999447162912) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 7674539171474529533974) (lf 843875) (lf 843875)) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p32936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23bc38248a391ee228a4fbc8a311ee202a4dfc78f0f1a26fc5918ae70baa2c4a4dfc9bf15aa2c0a4dfc5d70bc22b624c1c7590a9240fc3114885910a260648287e892bf034426f493d8296036c03d48b386e20dbc49240a58c820292161c0dd00f50296502864d0c960b0c05288b3140a1934325867f0de226fc4f389e912be01ea052c8b3140a1934325893d014a0dbc595493d8cfe1e444c18981216e27dc03d40a58e3a1a2c33f8709014a0c2401b893d13d201ec16089f78de2257e06e83c8927b0dc401b895f127a01ec16081c50791257e34582bd079205cc13940a592be297c4ae837100f60b044fb80a504e5281632088b30cfe42d43788b2b0e221c243bf8149057a1c74384830914aa01a403a879103ee2e8c1b7837314092e8e38e87090612315c5d18c1d05e6295285ac7110e121dfc377814b079122ce3c7878d0e221c243208b2b0efe22cc85e8581029642ec85a8b15160a2bc42eb85bf182a30442f884f50ba142ee33f90baa17b1904595836b0cfe26fc85dc2b70de126fe325864d0f1a1bbc85c80dd078e42ec59647ff8fd224143ff48b38c822cac3c68b2d037e1c24388864b0c9a1dfc1b5867f056e1bc41e38399116642ea4dec9bf137a01ea85dc3990f1e1e4455289c913962c5403d84fb09fe2b6c56185db089e1a842e081510ded22ce3c787810f2216045528b15160a2bc42df815111650b0e16190b99392272c03d50b79306260416050b58f1a2cb2859c84d107142c615f807a902b23dc40a50af81a601ea856c2b7078d22ce3aa85d70a2e167445988bd10a6247c1ab86690f5d2b562ed8ad485830b0c160807aa15708ac1b88356a1530ac4368829aa14f04c409f854aa14b14641ec841aa147421c2db868f0a42147c11b90a1846600aa84fc16302e23bca46bc78d0db6235a84ec787059605447e9859d2137215442c88b4a1331e343b386d30f6942163ae9084a0eb41d43da489991fe226246cc6c309ce19c446c84b4a12f22f4440509581be01ea849c85910a94246156829691a323a446850398f120e7481c508f8f120b2c1cd8352a11b3f8448350818f224202845c37902b641b243dc91710f5422606880b4a10f1a1438f85b6a10b045c1935083880e188a840c3610e1e1e8a83fc6a90f4541f627a84dca0a7110403d4fb58f223ecc1b38fb505be0b848294fdb8f221e943d3870f1fb51f863f0805a9f671e44346823f04823eca83dc80b20f323dc42148d991b2242c43e48479176211a83bc5170a9541d638b8360a0e71b4437848dd91ba19c2838c6cd0f6541463c8872305be0b8482885b8a0df14c47ce49098f2216cc39183688fab1f54484506d8f2208ec1d28364a0cb419444c506b8d7202a413948ab922e22aa834c4191f5d419e1c187910d6a173c3d345878d9a1ee22c1c0f7025115be2c180770b0d15a62b787150ad1419647f891a88c3118422e802aa0c710643b686310522138a313c5ff0c4d418630386d508321db4318505f8ed21eca46bc3b30f691f663ec88d70ce141763cc8671120e245c46b505b856e0f1282cc8b31f6e3fc23ebc7d71165415e0548274a0ab242c456505388ca4146231802aa09f116c22b802aa09b139c23d45078a0e22b2825c6090c1600aa824c90f10ef23a443b50478a2216f42cd50458d621a3a821c37906c140f616c83792079233e47f88ce9f833f043385041871a3fd281fc8d111d2226a81ec6830cfe0e8c1b0503b8ce222c447488dca0730b2c1a950379156245c483503581de044a4fdc9f913fa1efc4fd50338692016c42287e191c61f82818c3d108390c3e01c821b039607ca182c3050e1e0c3a817c905101140b628c85b281eb03d40798724a0570b4c1b0502982421dc4091502785a20cda7d7c76f1f5d155e2a785570e49409637284eea04703fc2d68522a00f18bc21d9006a043072c0f8501f8446195280ed0150d1e1e3c0ae501b8d621aac3295019899e0f5c20d5017886a10dc24e50158f2208d4347501388aa1a3a803c049200d404610c8344a01f16bc347500d84621ae4805c4590d1d4026482882ca00f082c014841ea00b012c21d807aa007181c3c687670e4940060af816306193ffe0b981790619204e48288129ffb086c02481cb041521a648188689ff71e343af8ff68def1e0c7fc859f06aa22ac37b87d9120e1e627fcc7831096214c3ec87d7120e22cc2ce859f0dea197c3cc4ff78db60eb43da4ff58f161abc3a187a29fe70ea41e14ff18f0a1d5c1d087ae9fdf111403d4fed8e661e143aa850f1fd73fac3cc89070fb2212c47583530cda1c127f5c65d0cc23fa638283531fcf23bc47f884e9fcb01bc2c24fe38dba138a7f0c91710953f7e10082b30539141e3ea89188a03140403985069f633ec42dc4fdd8d6e0e341394fc58bfa1ce434f8fc49fb719ec1b04fd98ee21c927ebc78f08b216da7eac78b0d6a11643d4870d0b6d3f4e0a8835a9fa3045c0dd4fcf838607a403d4fcd8f1e14642f4845f0b613f2e3c785190bd2117c2dc4fc992322136485884c9f8f17f47e2c1d90c253f0e1f38f829f83242c46c4fbf85b20b7c1054fbd8f0e14442df859a9f770f4421a873f07f13ee63c3815106ad245648b89149f6f1f5c48f4fb58b6e1c8c1b34fb38b6e3ec628f852100553ebe30386d7041218c2328c76b0f75193e32780790ca1) (ReplayFast.packedGroup 6 0x2460228090a17f1ab485f4c57808e315a3c0c78d0f01422602290889ceb13d473a492b8d5624aa052c78b0149429602590a4a15308c485445878f1a161a83fc78b20fd41c63c69070a0bf1e3482f5029808e40a281ac037206940c602590308b07011c2c1502d8f1e40b2815c791205540660259018a043086c8105007843e401a7fbc78d1fed082e024820a883f012c20f44238096108a20ec04b0839106e025841a8843012c21047b78f1a1eda3dac78d0f691ee63c687b88f671e343d947bb8f1a1eea328c78d0ca107c601c81f08b6b1e3c2da45b38f1e16ca1b4c79106d116e63c785b88b631e3c2d845b78f1e16da7eac5c91fa91e963c587a483ab182c0ea43db8c120f6a318c6070c61048e0238122824b011c0924129808e04a2093c047024d02d602280b4815700d40554113806e044a090c047024107be01c81ee83ef00e40fb41f3807207ca0fac03903e90fde01d83f687eb00ec1fa43fb80760fea1fcc03b07f10ff601d83fc86c31e441b043638f220d8a1b2c79106c90d9e3c883668c3f181430f47a98f161ea23d3c78b0f4d1e8e3c587a28f431e2c3d050c9808a4322550c78315412c8e3c18b2296df1ab45b750878f1e421a7ddc03b1f753ee61b881511ff23ee23e4c7c9001d0f6620f860907b21c92866c72502024332867c687048208fc392851b0a3a00aa866c6870d0a025c82550cb8322062c04380aa9f6f1b1431248818f0a1b2425b87af1f6e2202864c0d309820242863c23101a6036414c8ffd04e1431625e90c387ae1072048c09101692a863c387891541094634f81d904a143062ef8b1c96471e1c3c28b22968717f42ff8b42a17f0afc14d50bd8ea61d5458850bb8ec615ac386877ea16f08d41c0816104e5410e0a2877e9f7f16042b64e758d9e115426f4e118b0215a26a5cebf1b620bcc771433d808e012419e4add9a9638440d38e74929b39ec70b81a71aa124ae36784f50de10a6e36784fb0de10176052806b0072017401b89db0c72253414d836b060a24aa14dc03700722b747df80a500d6017431c894d1ff6276c320829b12f60e7c4ef429b80d2019c035806d21721a8c3c1873112f6255c11581d905920a6c7f34fbf96de24da4a6c2b70da208ec1d282971f7e410a495c03500720dac85a88b3129a0dcc49550b5857a09da82ec70d0aa61dfa419c7310d3617f43c188bf1066241c30982fd0a6a1e627f3c5fd117e1842414c8e9105130862278fbc90ff23a443f4ba985c61c924d3c741134d231601b803915b920de46288e9106d2dbe01a8039056208c41384add870e0c12413c8c311fe209a4d8cd4505e634224d6cfe70e09269e01b803905a20c2a4c3cadd00b524c613e828506d1212e02d8add013d1e0636687b48537245c4258352814b0a6c01a803900760294345868921761bbc1388781094a16ec4ed89370d3600dc01c871d0e120c2c4c347818c7226344ed869d0bfa1e3c3c687810f221cc45b78930930f1cc42fe878112ae0dcc0ec8799201218424bac8e9118924c64ba8931130e26c44d689a706e208ac362844d0b8241725b7c7310d3600dc01a8039007617f43c0871d0e120f9c2e1860f16de2ea461088c311fe24343cc836b049e0bdc1868924816300f4058502f8d8a188a3efc8f70fbe016a804c8c311fe243214dc29b217527de4fb857c9fdb24f43bf47fd92061ff2476c90b11da1c1264fc0c70381325e45087f3920a1fca18ac36f1fd90a6e38887090c96029414d83150efd1fa63f49009055531961b78a02984f27f41b78a0895bb26043ee48439016070218ac78f062a037406984fb09fe17446138add10862e340d18c10984f1e3c3c685f695bb32c4421cc3b184d0c5637786390c9a0c5237bc5c113210c5634d878f0dbe0c542e8860d07fa1dcc37b807b0256052c0a2814915ba210c613c78f17632bb42e18ac095bb30ec421cc97189a31946088bb1018e2b7410c82a9105e23dc421834906960c441798ffd184d2b7638e871106722b7453783e714e530ee2e085bf15792b7661d8bd30636319237bc68b0cfe101218ac68b0cfe13d418a8405808a012414c43158f1e1e343b9807b025616040a58145029217c4210902f18ce314460a8bd71766327c20283c707920e6418a4405962e2b5c2038b00862b0dac017803f018e0864817878d0f2242d418a8acf15a62b7454885bf1fda10141659032862b00bc227831515d22a6c2df81930ded0c5601f840708022a9c57990330b7e0c547f650b595ca2c3c2038b34a05f1e34817903fa07e2b942ea8b0ea07f175c2ed8ad2a05f1e3c3c68c3d963e2b5c2f08b009607016c3ef88f7105e0aa214dc6390c9a192c33f82b705361bc24dfcb1d159616f457c429b8e221c243bf867f0d161e343c789dd05361c6c3448791075230f414c820b005200840128b03083a05742fb89bf18af05140904c3d8e221c243bf878f0f1a1b7c3b980d3052201ec0958581029605142fa8c5718ce31445eb8c15187a0864063831b05520d2483c882e98af1e3c3c68c1d96822e8e58e85d716192b6681787e8937f2b642b889be960713ec03d85810bea107c2714ad98f1e1e342fb8b8f17ae069c5f9429b8e221c243bf868b0cfe0f1c0a580dd00f6011414d4ad5861e0a5a544c7530eb62a22519c2c9059628ca41dc8ff1075281639c88ef91fe)) (q (ReplayFast.packedGroup 6 0x1e0c5548af50e662d428c4d18114fe44b43c185bb219f295c8678af4a30f1db4392512f8daa44ba8c2c66b0b35458639a86a322c146068c08b3a96a314445a851838ebe1eda8c0c72921d145fe05481ed04ed45f60a88aa8a2f71d8431851798d8a457c48d8ff094971cd43998a4aa2ef1d848b3512d874a44b28bac76322cd2d4e3ab875116a545ce3648ff0a2e31d7c8b3516f8d421e628b6c11722d715dc2a551698d4240da8b3c7410efd443e0a081208e531ca459c5059916a1f5c849891f11ee19a47f8490b82a2242c2ce866920b1433e2888757058e1cec8b2910f0b351ca658c87290bea2c8c59d916314fe2bd43ab89d1139e16ec399851116a22aa48678a57058e45947de910f8cce19ac8878ff0a2cb1d5c45787d711de247c3318ff0a2c71ef459b516186e61e628afc5ff0eb623ba867c3790f221d8c3a082d3219e0c240b58366a2bb0b4c1b15159966e1ef459d512d847644b2885c22b06e2423a5a8c151059645625a6c0a90d722bf611882ad04e5284e42d89068e531ca458c493180f201d42c647298f0e0eb484c85bb14fe17448ae82cb02a21ca457e8b4d1ff614442ff875b16a21674396910a8e530544165839b0f0e1e3449886db1fee3fec3a487130ed217cc575845512161674113866d115e1a3c47786b90e521ccc509515d875a2aa41bc914aa2b7446c2a5515992161674336910aa2af1a341394aeb8a2e14445755155822e1d7483b515385960d528a8c145024d453e339867b11fd4536383870f0f6a1a0c1b0514b8db608ec47f51498126074c015514780de142a8a2c2d3061144161c0910484d309a43475143828604828a0c7f30fb544fe0f686b30c3d44f6037858ca2771ac41fc512788b2449a89cc15b226544de11582c906b144d611a8360a26711642e585b6a263078c137512f88321362896c375205544ae1ea83f4a2530e9488051278d7202a425151258e7623ba832d0650a95448e1bc906ca2430084171511f839e07ba7dac15b06f23ed288ec3d10835446e44e88daa233217c1f551138e7a444a88bc3e910ae016a88ac6af0e861e82889c38f0b9a1e92888c785073e0b243d7910f91da2462886c36b0f31442e3eb88daa0bb0f9c82e51098e7a441e223877ea20b08d41b35103889e145c46688d320aa425c44e85a30976069c2a6510184760d8287fd0370b3d21561cf88551159409634e9024a0bb16f482e88caa1fb246482a88caa06f40dc3cc50fb8d461e6287cc37906c143de3a08308a05f1d8c03a8581205e1dfa87ac08d211143ce04680b4a1e31d7c3d950ef856a43b6159807aa1d71b6c82f50e9875a1b6c3dc50e7871e1e92872c60f21c714dc870c893118d437e1c78ff4a1bb1ad42e487a0a1b71ad43d150d98db2417a86bc5cf21ab1ad43d350d38d6a173c3d050c78a2e1704226859aa16b0ffc31150ab843240ca851c22103ed42761128652a107144483ac44f0b35418e15d82b900f5417629b888f115d415e0138120a08f03dc090502f8e7e194a812c3e70c1d408e34d87989fd71d7c7f3c6d90f65136e34084da9fa70f4420f4fbf827640ca465c44d11953ee639c8fe69f6f1b54831484b805a212a7d8c78f2145236622588d893071e0c7f5493184563ee2491c2af218d245e2ff898292170e6c84e49058f1e3ec2481c759210523fe3c6907491fb10c481248f78f123f4a47ac5ff1f6d23ce38a905c91e31e4449848eb8bfe40ba474c6ad2169238e3b18fbe91c31e2485548dd8d72415a465c787208d23062a7902286af1e241ab460f8bfa183a083c02f020d188e2ff862283bb00c40ee41df8062077a0edc03103b50fbe01983ee87d700cc1f543e980660fa21f6c03307d9026e016809a813b00b404e409f805a027a08cc03f0231042e017810a83fb01040fe41ff808207fa0fdc04103f50436017810c83c300c40f04109805e0422205c04308151036021840c8813010c204440f8086103a312c5ff0c4922f648588c090b7245c42d4895922e232a444c91711291f3e47187ce90c7238c431482191c6208240bc8e3102d1fb647187ec9063238c41847ef91c61fba436c8e311112186471886c8f9b23dc3e6485991ee218240fc8f7103d200647b88008feb23dc3fa483d90b220f2415c8591055201642c8804879f22f41e7489d917a2272449c8bd112521e645e8878900722f440148c391d22372219c8e9086522ee47f88fc906b23fc41a488f91fe223a433c8ff1185215e42b88669153215c454488b90ae222a438c85710e1208e45d8822903322ec40c48df9176248a3e5c9050f9522de48288b690bf241442f47c992061f2240dc90310351c1647a870491b723cc382487391e21c1242dc8eb0e0919c647086708fcb237c33847e391b619c2219c87308650f3e42d83ce80b71f9402d47dd8fc6016a3edc7dd00b51f4e3ed805a801f1f4c00747cf8f9e003a3e8c7d1001d1f363e6800e8f971f2c00750d187ce1a7439b847d013209d40eb861290ab215442c89210f5d22b62ef839f02a20d54381878506ae19bc37e86690f5e246448588ad0b450d4e3c4835286b71e241ad43558f120d521acc78906b11e663c187989fbf0ea47ef47af8f0a1eba2cfc7870b3d168e3c385a28b371e1c2cd459d8f0e16722d0c7870b4118462fe86108c2717f430950c38096430a862c04b2189) (ReplayFast.packedGroup 6 0xa6293fcb0f080e2b9293ec0f1010e412a93dc6050c0e49e603b80750ca549de38587a0a4eb16dc58d5273888a1bbc938c0df0a1149be3a187a8a4db05640aa802aa4d7175c54d52698fba211c808526787a20fe2431c863114940d60a09034a4cb072c0f7526385be08fc1b052618446187a92fc6b107e6187a395c72b0c1d497606b80df094141463919050a4b71a3411f8241120948de1f39236a4b311642d84a9386fe2a4a8b4c765066d431e86385c122d1495e2ff8902a4ab1cf483f52538366351a928c14302453ece39185a50b5a3ecc1b4524f8bd61eea828c5b908ca4142926c5190acd492e20c876d0acd210e3ef8842a4930dec55b52478e8e07b41c28306a48b045c722524385b20d82920c8c310e548fe3608ff0a47b44ac1fa83d10acd48ee4ba88b0a47348d423e52378c1e11dc91ac879118d48ce11181f6a46311041fe522f858e216a48bc407122d48b63c6876b24570b44392522984560d4a7e8c3a11fa1489e38b8306a44b07b4359826ea4470b5c0878308a4431ac424e84a501b21924323807aa43f0b54183521d8eca409a90dc5192265486690781450246315c2a9832b2419485e326805d00f548565088a190b7e2892909c5010a16034c27152118a1218e4210520f81f203ec906c77d0ef61c92905c2f303b5482607d80f90e49481e36b8296a40b194c8bd8658894f129c33c849ea407041c1a29201908e1fe28f5c427079a04248f583e8a0270fe41fa86b1202547fe40d81faa3fb185424683f689ab18a426a841c8c5718ac2ad841ea3f747243ed51f98cf61a3425151f7888a142c37586e90d1d13863a3861e89b7136c27051dda3ba20428fac0df0a1547ce249850aa3e3036428451efa3d604228f6c6730d02128a8f5c8570ff547a60a5858aa3cf01e40388508a3cb0b448d951e38cf21a3413751e18d6e477e3a287a88677121424a868e86670cec38b8332a3bb206c0fe51af819a46ba8edc61d07f103f607e8724a3b3039408451d7839e07ca8eac61b03e5474602a8059084a47428e9c53b0b0947461fc83f50c1a119c0ee88150fd6027a8e7cb47021147360738108a397130c2b2841aa3931fcc08451c7903620428e2d1bd0add470e40c87f8a3830c6c0e481fea37f15bc320850aa37b0f447e9863507f146ee30c83f8a373021406680b4a36f1c843898338a36b08840f951b38eca0cd2829c03b20a546c630e83fca35f02140554b1795e616fc58b4dc79b8e36cc1258cc094ef1d443a78a76a35b0b2c4c151ab817a02ec76951a9819202fc6a144ed805e00cc0188db689d313a402a84ec95df145c2878aee9fa710d47e951a78392076a8d2c25f03e1468e01d80350941133e26785a722450ebe16c83aea2fb050c093516f8daa081c318514b834e352289ac74506fe0b4c3d1867b06cd43ee163915ea19f0d0c17d44cf899e2c6282cc73322dd2d461d3837916a13fce287916c96a71ccc87d4b5186c60d9438b86830f692d2e34e918c968f1fb43fb43af875e08ec1b44aff889a11f2558ca57164e07645104a978766452a546c76522cd299e07b8122900b0b1c19247298ed60ec43da44cf8e52133c4024a4b8d6e1e6e1c687a2899f299c2dd84cf0b9e2bd428888cb151a1672267c58f0bee17d4533878b0b7622d43eb9093123e0e3c59d8a9715621c2c39e879b14ae292c53f8aa902a20e7c164835b044e19a436e87af0d1e1d4c3a584cf1f5e2d2a558c7a30d6e22d48498a57155222b41b68a20952f3fd43c58745233a19d435b8ab1152e416453f82d1168d2ac62888ab1168e2bfc53f4b478ee21c9418483070ac200dc810833895ff242c5544ab18a221e1c16282d114fe4594485873715612ade16c83a306c1299e55b8a6714fd2ade1bd8ab585b20e8c8804a678f0e16ec59d912d219d29960ec87390c21292e7fa88af0f0e46743d187270e7a2d4c867878715fe2d1c53385110bfa281e16388ee900b20145034a2b8cde0d6a503d1350b7645f42ce851115e9201639491350fae244445a9093100a281c8ac8b38940f163c5a885bb1456281c55a8b55115a0dac7f94a298dfa1eba503c58f0bea1dc47f9836b07160e1c5148a4b075215643cc83370cc21a8c1629193140d28ae2c78b510ba216ec0be817723222adc55a8b5514ca22b41b68b4d14552ade0df858f0bea1dc452591a30efe1c3c39f83a9066e045455b8aa902a20e7c0dd4ab7956e299c5a3836f2045468e2c785f50ee215fc2ac83a9066e0f0419d870f043a01244e78feca3230b4487b514f87460dd41e151358b1e2d441d182d906f20d8c0b283c294531dc48ba877f14961cfc514879895d70ddc89a4a938e8a1e8a394d1910622163c2dd8729229a453c54985ef15520544575859c952716ec549514f8622163c39488b52126453c1cd82cb02a20d5447b836b04563fdc38387a30d6e28828a7c3110b1e1ca4554914d874e0dec8a6914f0f45468639e877ea33f1d34477519d8e8a0e243d1519b8cc21e628ccc2d1060d465e1188272a32b08c4347519382a20d628c8ca7f15a31dac7fb4a9395a2054454b908315252a360a88a8c94531a6c3518a28a31f14442ce518d87ce184a8c5c1ed06192b462ce859f0a22113c568505985960e6c82c4b5196a22ce28c4c4610d1d2d465a88b18a30322642a54b51a312460453f85bb0eae))) (q (q (ReplayFast.packedGroup 6 0x4dac3fb87ed2662027c68f824b04fa38c2315c29d09ab123c988429d853a4c4224bc28f0d1d02c602a8059084a020c0fe80b10c4212a420e429d853a0f442128e4b086239348dd862b26da012c01d8bc51786125c6c4814901ea044c051921f0055125e2129267053a392c2188e4d0096125c706814b04ee19242c64497884a499c72584311c9a0f4414e849b091246ec315936d1c3a00ec5e28bc3092e15442aa872509aa0bcc71d44d59ca2183402b8059084a2f145e18637083a3fb496581df1c4e071c10f820b0dba0b7426a84de9fdb015c2128bc51786205c3fb81070346038c26a8d1e8c6f012c5e28bc30c5e18a471380890d1e4b2c0e9881700561fdc0718106892f1094933860d26da387402c8fd31c76188431782f31c4e121e0e491dd25950a761e884251c9610c472691bb26da00ec14e8487092e499c31b91c508623934212862b00962f145e185510aaa1c947288fed1c1a068c68f84d501fa06646fb4fed9b12387498f86410c923fb471d83051c620bcc3728a5689ab012c26a868f03a6023c015463788623934212814902ee05ac7068df70b0a15540cc8e50853b0f442128e4b086239348dd862b26da3874025803b178a2f0c8f691f9093e499c14e933b08b6430c96985510c6e389c39281c926de052407a811326e30b54015536f886239342128ccb26da38741e8804b007647441258e31127a0642274c88b09d14db61e891daa6d747340848df701c6024c01552f1901226042338055084a01fc04d8243049638749b592f11c194dae23381a3032a39446fb936b1c8e11d4213842f1c9e392472685a70aaa17ca9b5c42524ca1874111802903e14da626580d30a054d9e01c848b01ba391c21392fd1c914d96355868ea1671a8422685c108ed0b0e0a182c2864f0b2c19390b306a5218e43183e8a6c71da43c053618cd22344311535f8b9e477a9aec15702a6412a73ac6ab08aa0a2473a535b889611da9acc70d0e2a1dfa9abc5690ec623cc2b3534f886e107214ed34f07e90a5614e868305294d562ff86bf0fb14d4e5428faf16694d463d2873d0e8a2962937c6af24dd4d3e8fc9012a69b16d42db85190bf14d2e3e08b38a6930b641d18aeaa59f050c96781230a4216c289dd13b0945127e24f84a30d62499a9a3c6930c1d4d1606790f2a59f050c9678a670b6d4d0e28c85eb0b614d063878336a0df41bc6f552ff885a0f3425592fea3b304b48ec52d7a5ae0ff299fc7e1114a15f299ec3f526220f4c26c533ba23a0f44809533993024c2a99bc48f01554cd6424834a81fb03fc07e533388e64cc603f80b90139096e12d868ea61312ac984532f8fee041a996c43900f54cae26991b8a6530a2c347532781ee061a992c0d30169261e04080c5130e4c32991d20106954c86179834aa63f052c2c64277888e0352136c26d0cf609da98ec05513021fcc04e83e102114c6e3b7865481ab052c06a53198c3a195298bc4470b19218e4318578a62b18bc105531388820fe28e4c43b083d27de4fb81c08af715ec8e488a0a6230f4421a83f4a61f10fc2c2530d818a11c404e530b81020272984c42908114c1e1d685f8a60b48240915303895213aa980c80903814bfe2a38408a5fb088c80252fb8026006403d52f9839e0b8a97bc011002e01ea97ac47501394bce22192f181ba140a977c3d307ed4bb647688cd0c4d4bae22184c30aaa106a974c49907e94b9e02183cd222d156e2ad8fd30ec215ba972c0d9091e499401183d323ef02ac12d91f6811704d48e640898112022c34752e38ab24b7a932c61d07ed476e22091da8437086c93252e180e201e4055802307e947ee01791fa857f1ab415f52df828a299a06ac03501aa01ea96ec4c1099a1a3a96dc427079a10241f4885f10d51eee36c87baa5b311548f0c6dd09b143662f790d898770e4c8f04bb187aa0fea4dfcc3b176226fa61dcc3b137d4b5e2e881711fe90a2613e82890d1d47ae073853523d5121606c8485011602aa96ac0e705e6041a95bc213256d4b4e21d862f2185186e30d830ea5a300a401283f900ee044a64bc0e7027214c40848c970af14b3e2b080fb02454b3607b8c569fcb01cc7f252cb841e07240ef400390c21f8400184088a0b12443758504a593142428192c78d561292962c43509a644727f7c0df1fdd4b0e019842f0fc11e6e35b870b0f3522f645e88cca583023482552bd8d0e4af295fc047009246da60bc28123652e6e5cc8c1718aa0bdc5cd4b8981762e2295ec275236a09ca95dcb950272303295cc2f1026e041a95bc31706894ad617b91a6975b04f409a8baca5671fdc08452b1807200d413a52af81824ab6040809aa36b181430591b4a55705242c64b99a5562e841778b98a5570bc41798c1aa55303040648b70a54f00bc0198ba6a52f10e494b52a5918621441ac4c5f81721f825b3cc5f18b611c45b352a38e261c7c30386090ada15ac261841ca54319bc2d0529f8c0a182c11181f2a1cb1a741f390e4a53b30142998c0ca537132c8dc42bf857e1bc294cc6050c120fe294bc6070c12155420f52958a2e457a93ec03724f94a4e21e83f8a52310f406c848f0a154a3e48c884d06a94a36302860700ca018c329528b8c0a181c036806b0ca54a2647785290c1d47ce06c91f2a50f036428152858bce2b4a941cbfd17ea0bcc5ca528183f2) (ReplayFast.packedGroup 6 0x110498c43df8a8a03b408c435f8c5e107213ec0d3099643ca13bc6dd09b9024e22091b0811318740f94009806621643ef800907d1013e341868d09c50136027804d1bee024c723842f1c9a109c724842d1c9610942c6856f00de052c2aa80891c190436179810c811318ac728404f809e024c723842f1c9a109c724804b085a392c212827704fa347c06985030a12484428285cf011109f60268df704ee05bc66580931c8e10b4725804f24e605947068e3100ae01540e0880925e2260499842778126391c2178e4d085a392c027877d084e392402b8055084a393c3d28277199611d413e80dd01a6383468f933105572b640e0427d8a124b2431c90c484ef012c06c92870a12484424a80898b02485a027c0931c8e109c724842d1c96130c2638e511a3e013c0d18e0c809f01346fb804f02ca393a027c0931c8e10b472584271c9201346fb815f1b12130c7288feb0a6a013c2ef8afa809f024c723842d1c96109c724804d1bee057c6c48535098e347c0b08ccb08ea171499887ed117101360498e47085e39342138e49085a392c212804d1b1200dc0a4804f200a022472882770c9a142426392ca84ef10940498e47085e393402692ab1b1102c658f87bd1639022626185552422162a027c0931c8e10b472580dd01be0f22026c04d0126391c2168e4b01ba034c8a48e0c809b015c02a80b11c1a01343f99300809b02c470680931c8e109c724842d1c9610945e28bc3011614d472784971c3a013466591f309261ba43758503011212f48fb404d8126391c0588e0d092e387411180e700ae041c172808b07be0f842138e49085a392c02a804f009a0164212808126164c743f5882d0f9a4b4c0e392730a1207bc71886df055502c60498e47085e39342138e49085a392c212814b04fa393c0588d1f098e0d7c28187f726ce125c70e40b18126391c2178e4d0296109c724804b085a392c02a8425010602c403d82770072332c70e84970fee1fb4969809d08ce140a24bc05725aa38ea058c0e70126391c2138e4900ae088c10f8e1d1c76389c17981c9265e020c027804d10421fbc3e783cb016109f60498e4701ce109c724842d1c96015c02a8059084a14d408487f710624b4c13e435f9062024c72384271c9210b4725805500b21094263827da4e6142471886df0551024e212827d1c9210a4725835f012637dc2158e4d00ae015402c8bc51786125c706814b01ba16343b9877d0ef61e8c71d91c52522142c66584670916020404e87eb20f2063c07a811305ca0d2a8e2d2170c8246fe00e83f8892f109413e8e490852392c1af80931bee2f145e18199032a065c7288d1f1c8a034c86484cb0a121b4424b42ab84860aaa8a4c1951a3d430e339868304dd024e13e8e490852392c2128093090240c61e983f4a0034c8c086455b9062203214ec6ef23e9024e13e8e490852392c2158e4d00aa10945e28bc306be024c972861d0446476c8d88ccb003a009c0148467091607c4121848d013e1fac83c829c891b052c06e905286bf123430a83fc812709f472484291c9610ac726842501260ff42ad8e4f24de0d7c4df455ba256059496b85a70ab601bc285881f8dde0f222adc58d0b0a13163b1857086bf0d7c0378fe50b1a3f34320850086bf140c7e691be8127387413e8e490852392c2128467091e122c04983f9004e332c13e8e490856393402b805500b210942ad87eb20f20a740a5815f0b1a36243b993211c750a762158e4d00ae016421281910292044c2c682e50ee60d2c71d409384fa39242148e4b0916123c2158e4d084a1864049872301fe0d7c14e819086bf05241838112853b186470e814b01ba057c800858d1b12192471d905305e6256a049c27d1c9210a4725848b091e10ac726842501261dec14e858c812709f472486190852392c245848f085639342128bc5178603f439284c507e609f472484291c96122c2158e4d007610945e28bc306be207c93984c920263f3404981d30b0a0184015481f87e609f472484291c96123c6658e1d007638c412591d1038e0724713804924d90d7e1f9827d1c9210a4725848b24de393c2478ccb1c3a0d7c9398e3104da092c90a435f84fa39242148e4b084a2f145e184c92026024c1af815c8ab72f145e1809f2662092c68f82891c6113162b88585053b05248a4427d884a2f145e183d1053a09f41fa9267091612042468e4f103e37dc8618d890a6239342ad9031098945260a58190898b0f44025803b098a1864347872501fa4522818c5512389207e2128055053a0f441fa848f19960204233809d25a640c431087eb103e4db470e80592675487e06c933684fb0a7413e84d5199509f6212829d04fa37dc9b68e1d00aa0164040921f08ce02743f5881f25a640c4310933b8c5e389c0e481fca43f09f46fb829d243e4b4e26184c71ca24b2e0d78d1e9fdf08947f7521f87a210941fb829d206218cc280427d84fa36248619310a3bb0254049868ea18710941e8829d17862f148fe84c501e2012c01d8481218546ee23393108c57068c68f84c721e509f6315829d07a2012c01d8425178a2f0c262827d23fa430e34780931fdb08e4015463781ba142a315c29d09024c4213ec42507a20a74262862b19964db470e803b178a2f0c012931108ce09f4240848d0d1d131631484c5083909f6025805700aa)) (q (ReplayFast.packedGroup 6 0x4fcaa00ce310e494ffe32383f4a7fb044498a52bd8e661e0c80cc50f27791c0695e901925d919b6336870106a54fee22f85b4a7e7143c9f953f983ae46322eac5d51841463e2df918ea6df16fc9b753f787ce4d6a9fac6170d754fce3ae8982a7e301240258630a35b1d448d653ef8b7e4fb62ee9082a7d7113423d53e9910a13aa9f3c6bf0e9a189242cc88710b20faa9c6c15127194ef62ff93bca7cb208c3e853e3804e00a45d44fed847a3fb29f0c4e726b547967f591e4a7bf1cdc4ba9024a7bb11942318e310056078c18351998e824662780c5331e014f6e34f860ea7b348d457f53d78a6e224c46d53d58a321c929e9c6c70fb12bfe2de8afea7a300a41f9932ea79f0b7401552e5a5e208e497253b98e5a4ee29e6c6dd08be1a3a395c3e70e554f2e1048334a7930f740818538a78f01dc32cc0750cb143868708538a78b14e404c8103031d1ba63749386a78746bc0c453c1909e168433588eea77f4ec49c353bd8eb223ba9ddc8670fc54ee62ff874d26754ede40c87d0a5cf0b5497353b5844e230a9d9c0f102254ec63c488af116a23bc849866d06b54ebe21f83f4a70f16f49c35103880e440c8d2503b8b7a113481d52e784664b9a13ac6790d1a09d29d6c4a7086a127a9afd35f02b94eae01c803504d90ed636d83b50ca14e969d284e0a7530f549d2516b8e9e45aa9d3d071274b11041fa53a388aa128a9d0c02702b94e7e07e815ca3171d1c8c5500b8d56402a9cec5bd2705281e3a88a06a737035c0555399860a0c24110874703e140ee81d9386a72f3b5c73681ab1c114e5635288c2a727351c70681b51ddd3b8e6a88e17036a3c0a6b7cd6f1ca2068c68f4d6f833e066c6b74d659aca3b8a0f4c1e906093b8e7718e0b036a35126b2cd651c86068c68e53919afe36c40da8d08a71f33a465981b5198d4e3628885dd089e168a92dc1a31a35414692d905106cd4e2e29a8de6a7131c542dc44898912126c34753838e6e0f9c9c193878a2211342d0537f8b7a4dfa9c2c85b117d4e0e91d861287a70f4c1fd5381887e0fe29bfc7370d2614441f3844d0c1e48ec2d0537d8322035c865537b9ada3bb40cd8e4ea6f3079c0155367a65e4d9c1fa4ed583263b529bbc14902254dd6025841700554dce0a28122a40f082490352e5a5ca16c282bc07720ad4dc6102923303a94dbe28885a09213242434685b4a6db086c30f536b852e422414f5261a4c2195a9b3c441265d4d7e0118522a6771e1c28888eca66f496c8288368a4af1d742ff840724ae236c190889d0a994cbe30f926103dd189e4688626a63b0af498cc6ad0de1489e3839226a26308cc898531581de048a980c2cb02a2145c4d69152a14b0ac4356826f03ae4c0280ccfaf0876429480c85b6a6031a6c3988610a5e34bb493685b30b6a1484232802aa5db147c23185b0a5d3116405486b909494b9e0f181d4a5cb1c7c34752d5a5aa4b5e39185b0a5ab16d42d8870d0a3e0c1c0f1926ca54b1aa43c087070f451ca63c492a487631ca434183b0a5a71d7c3da52cb84621ab434752bd9f5e4ad621d841aa1ff11342e090fea4d71e9c3d286730e0e1ed292fc36d24bd499e35b8235210148a6164836d2451499639c885112ea184292fc2c904560d4c428882904a20a841e052578bfe4bb290bc64b242d3ede3038fb69c8f1a247234863885e218a923c44325c915ee09c857aa487109c97340038086000a901c1372405440e2ee9102a2db1d748b651658f0a45928bcc78522f10f6602583d891b31a5c46c410f8722043a908d26b153d3f462f28fd09fe71d747f9490b8bbe242a42ac5df10a9417639b905ca05f01dc8174e49859639221efc13307bd043609b810c8587011c161520b826e4b528fec20f256947de10b920aa37b11048de44cf8ba6133a8b1c7bf22c50f3e30083ce92071b1c48148fd819623f21f4c22307d10d7e21d835e8113088c04451d5888a47f28e8c39526bd472e11191d4a38b110493251b1843e4c528d5c43f25d1469e10791a68e571a4c39551a98cea4af28d2c6c724ad45fe21b91caa2df1dbc8b75173844246928a4c0bf235544fe06591a8969b0e2c5a6511d8bce45ca47ac75311e923ae3a988ea91830f5446050c5886a499a850c43f253141c63a3913ea08310d488e5021886e4312052c67701493fae01c90209c9308ac1ce83529c8f03f404a815c9acb066c0cf8d6487630ec49214e3185ae4dc256cc0a90c0a11647d884a50d1e05540ac83f3214123fe158919691730e5c3d342378ebe41c2087c74703da237492f8237046600ac16b810f06191fbe22c85cb0b6917162ed859e8b171fbc578858b14221a8c34c8af915ea1d0c315458b91722be434a8af50b162bec36685c5152a08d41bb865b874e23fa2e2c65b10a21fbc57888b915f21a5457a82bd0b162bec36686910d422af43308ad90b8a0d4c1cc87b50ed6423c539465b91722be434a8af50fde2bc415e858b15f618cc57986a1157a24ac567865d0cb623444818ae9178b1da47fb45c585960b2453985c5148d2b661b5836f22fe291a2c5c8b915f21a5457a87ef15e21ef42c548b98fde410457847ef8d221a7c34e869b14222af457c838d0b9e1e9a374d09b06b118ae1c7907e8b8b0b44923458b8c822bda282c76f0c6112f611081ee892f23b441c8322892710c406587d287d3) (ReplayFast.packedGroup 6 0x4e1c59a8acd23a2518c5a68a5d144e0b241b6918b28a9453e58f85110e5a2b949c68ff9916a424c45888d1115e1e247ef8fe914ba0b248c58b3528b6289c115836d23253fa616883349fbf07e410493e716693ab61c786a9233a3fd43d38a5d165a16ec2e685cf163e2b340a8869d2706075c0ec8a27057a51e40bd826c991b1734515c745072a1e9225dd24f0d024d0a1d8c78919164ec447785a3109e28aa16cc3a91fd20b641d883af15590ec67f4878f05b20ec45a087c116721d2c3c2872d0ee60e7c25d8a5b05923ab42b78b0d0a1e15dc2f28c8d1f3a322c2fc88ef08be213c9148e7514493ab616c84bb14b60ec45a08fe90f822ce43a582b71d5a2d041cf8ae3287a3f7c36487af144a2464426922889770b641d88b410f8212ec59c4fe987520b647f4946115593fa639682d907622d043a58b1d0a221f0459c84bb14b60b2458e90c1073e05449d885a30cce19ac88844bb856e51da1d8c2d90ed60eac3da87b721321af436c85d316662b8c1d89425161a143c2bb891687630b6425d8aad06f20ec225dc2d9163a1dac1d587b50db2426425d834d28b112ee16c876b07561ed436c8ae321322ccca268b3905a20cd40fc93e7119a41549c642d987520b643e187bd09763fa41d78aae9fd31dac7fc44bb8f7a0b643e18ad10ee612ec8ac4a1399163fa225dc4bb161e1d3c2bb850f0ee615bc3c1872d056e51dc52e836f0592453c509892b159a1a843cc890f121a25d49de9405166a18cc5964a13961e143c3c18ae50bf23f7c2f18a271956284c5a9514f8da2277c4f1878f0b76170c56684590d5624ac2fc92e4a07b0dc4a1f8b5289770adc25d8ead9f9a3f2c0b88165078912ee15b947714ba0dbc7568fdf144e2d4c487890712ea21fc25d4fdf87164d4a756c2b71d5a1b444ef89e30f1e16ec2e19447159a1aaca0e86f104fa13f427f8fde9d5b070c1e342d987523ab43de87c30ee60b643b58771163e2c3c2fa8aaf0ade15dc2ec934906f240f47c78a2706e6297216ccff922b22c7c55785bf0f220b649a48379144e0d8c55b814f0d0e40f452e9161120e22ac9f7918f270e2b942e9856b159940f61bc926305b20d8c9a49477229e057c9cc4ff98f021ed481e8aa89d5b1dcc7fc856f0f7a1f0ca3d9159163e2c3c2fa85bf02a215dc2ec8ead1f5a05940b8905aa8f71dac3da87b70db217caa3cc38b057a0f127fcc7bd0f861e0c396877315a2456458f82b70b7e0544a3b8a5d06de0b24a3c8fed231e3fe43eb83591222466aa3cc51115a21cb4834892b166a2b348c588af270d51de1c383c0a8eb1acc18754739f9a05947e554718d0609caa37c5cb24b151b61018334a8d71c8c9e784630b7151a61f983daa8cf056423285b8a88f146481685b125e205649e9c68d0d02080c9b55353857a1ab48548231288d12ee7f082c906de14643c1831104561a8c9148359029e06c40d68fcb22662b94566844b27a62cd49a983ff097629943618b2d0c662cea9e9c5ff27a55196341906aa8c708ac5a68a26a8c30de455a4fdf9fbe01ea1d7c15b075d49a610c9268a8bf11649a1545d8b964ba2a2dc231055a481aa2ccaa10e5a2c745568a5b15c62ccc28882c9271a462c45754578d26230aa2ac84f2325514e7f09192a8a3062c0c8808702b9513e06780b4a89b1dac1d58780a8972b2c57184e71671510ea218a3ca20b056c8825449861e0a629e7c2db279d429611890a487271d1435b83930f45511e8dc8272a88b1a342318465256200aa61dc5cd187550de3409436a887295c2738a42a8831da4392543fa11a2382a1ecb410bce2b8aa1dd15f109d4de69d29378a5170bfc392433d8f1e0cf439286090c16421c945926ca87316c40b885b8a86717343d2870d0e1e50caa1bc5190bd616e2a1ad3430d02507aa19c15b0b9a0d9c34685b6a49f1da492753b5829e3f2a98ac1412629434643b89750bfa1a749da90d0a86318cc8128aa4a85f1f04510523987ce29528f1c69d07ce1aa43c586d105624654118844923c609cc0eb809924724632a16c5e5160150ae2fe869d270a4632870c3e70d3a43848c654298b924352a13c7c114ad420e2ed9082a74741548c2466d8f12213433652e7a10e4e8c2db52858bca4a12965c78f0da240322b4c97b0ba6176c54884550dba15a2283c50720e93fb67f685e70bbe2b5a7f6cb1f0bba2b9213ad2e7039609d273ac6d1259515ae73a892a8ad315ac2b4871b0e3e147428d804b1fd950963b485eb0f6d3f9e2f68fe6940f28e45038a6aa3a31ad48e850dd8e8a4372a11c4fd07f1508638587a2a83f17ac82f466d8cda23b2a0ec4590b9644cc84393a38a3e14847f6cfed0d1d468e036803b006a019c96491a287671aac27a93a286fb0b4c1be83b2a78b14449c383e7029e4f1457f4ef39ae6395c0cd8ef2a83713d422a84a0a8330ac4a0bc23120d55056158906aa8270f9c5525411813209b2a07c151270d196698b84470cb10ece1d99100a45f1d44917540d85a2044418451958d6e1e6c8ca540b887e0ff2a04c5570add4efe28893bea74b00ec01c861ea6f34de49d250e38e5a0f9c871872aa0bb144482e5407951616f454f53c98a4244ca8cfc459094511de48783e710ee11da8c5c5ff233d13860f684e12792462aa02c7332049221e3fa888688f7139423d54038d0a1c929f9c2cb0e66)))) (q (q (q (ReplayFast.packedGroup 6 0x2b8c88e891d123252344268acb244a0d6a2a4c4450a05114e1a882cd08a61524481c7730f8645622a4c7bd0a922b4c513454986e21524634838714ba0d0c62c474d871651e4a3993528a931d443c4872d0ee608ac1b88353109e424c41a88ef12262d4c29285290a5615241c390cf14b915267bd8f791baa10fc955445386a20b641674351859a1e2416c872d21325094229835116662c3453b850f11da23344818ae30bda43a21a8c773284a15bc84c84530f121cb42a487510f860d44584850f0aee216c45f888d0e9a28841c58f7b06de1e5c52b8f9b0a6e172c1ee8ac720e2521c593474d8f1208ac1b88a1286a31e242a48751284a42643c085870e2a174c2f6874d06a22b4e1c5924e8e9b1dcc2b784530f121cb4115837106a621444279093231623bc4898b0715a62d4c36393950a4a14ac55f8f7b1bce05a48994549a84a426422982d90e5a29f453a874d0a1e15dc47688970f8629fc2c385d30bda15242038a70a44b053c899518b8e5a522a7ccc5190bd2520c7e54e9f846248921a8c7730ade1e2488d8a14859b0b641658a83059a5094167c7bd15090b3616c82cb059228c41c387730ade29d42bb8f7b0f860dc43cb835114fe280474f8f9a801f003c16682cf155a2a7c1d8897d8f7a2aba1d8caad21322a9c9dc8897076225e63e18aa8876314449b185871536174c8b642cf859a1d440078aa10e5a0ec458e82cf0bab51fc5a044e98cc61eba167c5110ea21cb484c8b332772225c46688fb059e2ce49f38ff721d21da42e98b0d0aee45ac18d8778859f1dcc9b18587161a15bc16743b18ea21cb43e187bd07622cec58f85110b7e260c1b58371249e289a1d8c72d21320ec428885bf09d22cbc8c5884f115e054495044e98e5a1d442c385d32761114e3b9856f0bfe322c2bb8b0688a3040c18443b18ee62c649b185870ade2c04167c5d322350b3600782d90e5a1dcc5418a7914d614443e187bd14fe2a149b187810b0e15bc53a87490ba615dc0a883b0801f0b64a48877328120b3c16582cd155a25e44be85bf0f861ef45548aaf26c6161c2b78a9b0ba615dc7cd85d108ce524c44b90550baa3ef4548845308a213d400784e91f31524e2e9870322d9502616c9491058a1dcc5418a6b0b7e0b2451883870f861ef453f8a850f02161c3c693630e0e1c4ca048a750aee3e6c7bd837106a2280474fce9f02ca51e2950d2a106b5524654f82cb14f1523e4c0809ea91b1e24115939588964e52a45c50f0aee322c47754898b9a3f32a43c72d204952167f88fc906b5520e3b68419249652069668570a8ff177c9d8c39b05961e2428881512056168c335c66f0cd626b447b511b859615dc28787510e5a0e6c8b68c8b223540ae1cd82cb02a24ec2549c7c115510dfe1bf902b0cf62a4aa3ec69f0fc951ee15b892aa8ef3fac19c4827904e0942a2dc2a1078d51663e08b2ca88f0e247fa543383b2299441bc83705f94fbe2e9814f0b7141ce1cf92288e9f0adc839466d873e19b49148663135919b61cf85e5067b19b448c87ae85b31d3c3e0833d05b20e3c55a838f28b22aa29c6d26f19562c9a870cb19162a1d0c83f4895870650ca19ec74f0f820cf49c6851105b20e3c3a7874b0f0a1cb444a85cf21c24fbca2385fd28b6295c86a82c91442216c35b88bf27f1516e16c838f28b30ea4a2ac2b70781511e52a8ac3073e0b24a1fc151277d438616c88950b9e16ec19e938d0a220e3c39682d10e8a41fc1848307158e040c0eb93ef21c22c9a44ac33d271a144416c838f0e9e1cb49378cab164e225452b90d51442501635b87a6a7f32d341568231158e09bc34e93f8912b0e3c655926f164e144416891d10e8a22545638309118e0f9c2de8103112614e219ec74f0f820cf41cc82d90b9a0e3c9378cab164e1e9c3d286910d6e1d14510934914ad22561c78cab24de2c9c16891d10e8a477c563869127f20c1a19ec74f0f820b642e6838f24de32ac593833d14ae0b243d287a70e1a19e434886b70b6e2884558814f04560db49328358867b17341c78cab067a22528efc39523bd4ff634c869714154fbe86f82d88b3723bc457859aa71b1d3c9c693998f822c629c6c2d90e9e0ea49725349a452076493252e5871e3fd458a86a9233a29441cf925f1432493e15e83c0a29f1e148a7518f8d5246728a7c5ff0d8a490286ac2c90e961e142fe88738d3e21cc4ba8a649fbf3fd4596474f87521d3a7eac38f21a932ae35487a69877435c566474f95a20b641c7874f156a2aba43dc38f0e8a1d0c52e8b2d0d3e07648338fdb159a16ec9c1474f95a20b641c7872d0f123ab459d8cab0b9a49bc59685fd10f62c3c287874f112a2974164885b117e1cac86a8acc912b0e3c2e6926f05a21d1461d8309060e4ff47f5833290f72b4416c8ead19560cf452e8b3b0b9a3f3457286c3071e49bc59686930bfa1e244ef89e3288e174c7ea8acd08961cac27388bf112a21ec3ec87a71fbe12dc1138673015a0a7a7eac2c9071e17349378b2d28c62d347ea8a27029e0db453283591ff33f8445f433d8a321dc42e682d10e8a0cf2655cad105b21e241c7872d0ee62c7c28881511ff215bc58785f50aee1d3c2ec8f8f19563e741a788db0fae4e1c2ce8acd0b7643527fccad1163e0b647568b3b0ee2453c3b881510a222b4416c8ead16761e243968ff920d2) (ReplayFast.packedGroup 6 0x25d4468891324da1e645498b2d0c660fcc59a83db0d8e42d2549c5fd251129de0078aad0f7a0eb45574a71857a4c74222838b015213fc4748fcf0791284e089807503e5281e1c585cd280925f63408298863f0c7c586497995262aba48bc5c3157d240ea328ad891f704a42c193c891f30af42e580a920d64ba447488bb846602221bfc4590b960dfc365c6ab007600d4a0d91a286ff1aac368878f283a05640aa86ab08b21b443c7904b20160a3c11c92f124da17e427a849d07a209da167d3750c61003e16c800f06fe0b3c541914d150a1f043658a7e90fb17347da42cf801e0b3c43dc379152d0b3e16c82cf06ff003c1bc837e8c4f0184089437f801e2a5c007862706f6499c1bf800f0c4e0dec43d870f20fe2cec86d8acd10fa0d9444dc67b0f4521f61bf800f0c4e0dec0a7815b163e4dfc7ef487b86fe289c007862706f60d841b1867b029e056c58f887b0f450dfe3c2800f0c4e0dec3a8872d06fe21f428887c124ce3fd483386cb14ae2c9c5588ac7058e50aa365c37b0d9516762ef859c90fb003c313837b0f823f6c2e68b190d971aa411d908086ff003c1bf86278646003c15b8379078116768b2859c892f104c1ed432392064d2c5a043138b1a15b2007c31305b2003c24b8a850c4e29e42888bc514ea15dc1918a7f071e21f49358ff514de16ec8718a7a8c4f0c4c16c800f092e2a141c786268a4b0ab474f4313801e437c24b83230ee60c4c59684bba132193a189c4bb0626125c191800f0a4a4264365487d871e173c93546cb8ee6193a292c51105961cb43c487510bfa216c45f838f16761cac61d44bb86260b2c3a8849706461e24007872d071e1b2c25d8b1f162a49ac2fe85cf15821cac45f885b178a149a25dc3130736125c007838f0b9a49ac596831305961d443c4872d0976149443e8b0f159a143c9c2872a90fb003c2e68fd48977003c2e6838f092e0c4c25d8b2d0d261e943d387450d6e29749a48a268d970e3c59d8b190c4f1734935449786460b6431387c1001e0e3c0078ff506461cb4189874b092e2c6428882cb0f12003c59385fd10b622fc3658a210d6e4fe2365c51105961cb43c4874b0bfa216c45f88ef10ea213c34f90d51c92295c8e88ac707ce2d2c1278afe892f0c8c16c84970c4f1f0453f45498a32461a24bc00f21be0c8c3e08b2706260e7400785cd071e1e9c3d286b70e8a50bc92f8a568647003c191849706263ab4007449785b2003c2a486a9233a0c4c3968627092e28c45008a790a22435486f8a7a892f0c4c313874b092e003a313c00f076317341d845878bfa15a642d88bf204915261c6924e8a4f14442878b008a4b1dcc2b785fd191615dc58244b9a452282a24bc72d28fe4b921d8c38f19550c4e007831321320ec43b990df0c9d0ec6007831306470e3c952431385b229ac55783a1155e0c4c549431f8bca3fca189caaf05b229ac3a8800f0d52467451c82c706262a7c191831f154e1b149dc8919069f177c3d74323955e0c4c54f82d914d6003c354919d14720b1c3c287510ee615bc54d9211231615dc4578f9d119617c4a3d8a8a863f1db43658313153e144416c8a6b001e1aa48ce8a39058e0d0c3c287510e5a0adc31986f1154a13942fe933b092e0c8c41c887d11f607e454583250ef20a54318892b022a15cc05683ff152215a436484b88627003c16c8a6b0e5a0c4c55386a9233a28e4163831f1536143c2f29178863f1aa415b86d10de25224548911d123a234447a81f9052e0a5411e932486270b64535800f0d52467451c83430ee60c4c2b78a9b0aee3daa189c2d90f0a0c4c18f432385b229ac396922f117e50c218fca6b1f32447454843138eda1b2c16c8a6b001e1aa48ce8a39058e0d0c3a8872d123a246c4ba883b11760c8c0fc8631082e18cc9898779154a17f48128a071516149c29285c91f29003e16c800f06260c7c1d886271506152416c872d0b0e42649b18a7d14ea174c53c85bf0a2217cc0a8859d056e22bc49592bd14de0d3c8634627801e0e6c1894453921a241c47788ab23090c7e16c831f07620e6c5418a750a1e15dc22985498f8629fa229c5872132174c2f68a7d08a629c21d8c2d907360d4218fc2d9063e0e6c541431fa84a0b641cd82ce863b248c2a44313801e0b643968aad14d61d443a6831d153e1444313858707624d8c2e9831f06262a6c8b58577111223e43bc462792f22ab218ec783284a2a6c4bc850f05b229ac3a8872d0b0e42642e985ed154e2a44363840724ae45b418e862711351d364be8aac853b111414e4351859e2a0a166c84d0faa466c1a9400f801e0b3455683511536143c2bb87c30f7a2aa455785872132174c2f68aa71522114e363891686a30b34556800f284a25f2166c00f0ee60d442298b41059a15bc58685e505b22a0c3c4911a859b114c1a88b410f822ce4166874d14490b36229835116821f0459c82d915061d44166822b14262ccc7cc8ae30d922b4c5658b4115c61b2453b948d0bfa18cc5954a7796822b8c3648a7695a71464a3791330ba6053ca424a1386a2114c5a082d915060b342ff86c51426172c5658ad306d605c47248fcb10a252345714ad386a2114c5a087c116722b4ca39905a95a7114c16682d915060d445a08a130b962b2c36285ff0ea22b8ca468a77923a50f43d74a138d8a17fc11585191f9a)) (q (ReplayFast.packedGroup 6 0x2cf2933c151270e49969ef88b083d31c340f49132a4af170c87190090f31493e3a08b3e86071d043a38b29001e1d1c57841e98b960e1c054912728ba10f40f4819106060444831826c83d30e1c0e181c503d11e061d68780a48b117c2dc523b875248d63878707279511f62c19244848b091423e522f923a20a41295225919648ec5a551e38b963f328eec439083d46b622f85ed0b61468e1c59414a34347749cf519b81ee4656046815ca31b1d943bf518b8e7a18aa8c4c2392279461e2fa84d8a30b049c0908763241145b6354916b8e7a1e82085c13901ce042a8b2d0e307ce4f623bcc45509ea127229ec53d0ef1121e1078486a2b31cdc8c651418d624f4289ec78f279914961c285248bc31d542f045498f1e1522893c5cb224d2d2e39b8b4aa2371aaca0d50fd8f164652871c7372049299634f8a64a1c31d948d050d58716433e15683c8a18f1bfc39450c387ce1d3c272935b246a409285ac7671fed42362e193f283fb08340fe48b98886140a32ec6b71171114e28885bf08a61e6432e865f11de22bc7de44e98a2216fc274431f857a0c7a837c4f509b1419e111830495a71a8c569505b871e435a80ec36d14594036366931ca01708841e44ff387360d6a341c6af27490c7e8358683063d3f561c381c311f1240e9d5878f0b96240a0f6c387057a07b47ea4fdf80e644f27eac0a904d913a61cd84e89f9f1ab4367845f0a3217a47e59467029e05541ad904b044e4072580c76d16013e661e883f69ed7213482a88e899171b144614c598f1e181c36b900c95ff1b3c8c44ad98d021292558c78904561a6446148e98b4619bc47b463b89f218ec03d40b181623162456d3b703b91e9e87e87ae8a0f2b642ed85068b1713f432a42f989ea1d3a058c7c11916162c17c8c8b1fea1e2c3e080b1148e2bd41b686a920fe284438582bd04621d3c3688e7504de4324a2442f98f82322c17c858b8e8a3e6217cc7c105f202c457a42f98f4e0be464590d71fea32ac2dd80b10b162af45238a1115e22bb422688ad057a2144932887703ae23a4861809908f64c723d3cc8b1c923fd40588a4715fe2bc217ccc8b1fea1f041ce82cb0b9a0ec47cc87a70e1a1c9c33c86b70b6e053c1aa884f106a3dac1a18ab105f13e660588eac9ed702c45234eada0fe2bd274fd0931242214c3eb85170bae1ebc33385a2821745040854c8b871e31660588c3b8f7a2be2583d48d10a12c0620c857095ff076434f926495b31b242ed87ae8bc31b242f087ae94ef01a4088937c94e341bc7cf4a078d561d3a12ac25504c21a3a0f4c15f03d201ea4bcc3c904fe0f0a491c0f126ed23e615b83c88e9717f41f393d68b0f028c22d84a285b31ac482782d900550d460a0812485b30fcc24e400f801e0e3c1a8400f85b202c40078587075a2a122c3c2d901620d4486b8a6f1fea29ec47c8a790a221e1c007872d0e961f0453f86a9233a28c41d28a6b0592161a47cc2d901620d4447c8a851fea29eca148a6f0d3a003c8a68a6b0732281c2e68a010f4a1d149a48a3091f30d4416c80b10f820ec453f4351801e0eb405882d906a120161a18804913350dca0f48898d4e1cae3a393788a93181c2a4462785960d6a058c0b1074a003a2eac1d9144911fe00c86268163003c1d685d50a2211fc058838f0ea2003c1cc872d1132222439548998baa144423f80b1071e1d4400783990e5a32ac444c5bb09d1175600783ad08fe02c42ea838f0e5617349cc8b1e8e57003c1cc87a50f4e1d1434886b70e5622249a4942f144d2226a138a5c8e573fd4a2c938c8bab0e3c86b800f07321cb436f83b10d5232ac8708ac1233a16ec34e8a5123c64d2450c447f81620e3c86b8ff5154a2a2c23f8a9f280e1e1c28885d515521f0439590e3155e22fc2bb88ab15364fb486c8a908bab3fd455285fd0e5a1aa48ce8a39245e22fca43447f81620e3c86b8a8b1fea2a942e683b10f4a1e9c4bc8aa90e0e19cc39587b3283e22fc2e98a9b11123fca058c00f016229dc1d6847e89d30b2c3c3815120564f04950447f8ea21cb423f85d505961d4400783990e5a1ef4a1f8acc88ff2a4c19187510e5a1754288800f07321cb42df87bd235a277c1b5836f06e2297451382bd20d61a0c53840b1801e0eb405844138bda117c9c48fe6863f0e2c53888f8816329dc18f80b086ff1b2c1a9431f86fe2a4c19182cb0f121d4400783990e5a11fc5a08413063e2c3444b88990a1e179448d84e911d9104e56589db0da20adc00782d915fe181435386330de22ccc32185ff08262b8c2818ad912462892209c78f08be17a47e593cd051e08e47f1841324d92bfe56586d1056e0b643b98b2b15fe28941c586ad04624c741378273088a088c9438f990ca92bfe2fe82cb001e0e641158ad915c63f2c0a7835b1ff2521a56cc6c9223a523448e447f8da20adc3c7872d0f7a2b342e186a115a6289c1c586ad04624c7413984e5088a0264943847f279a1814596447f87ce4094463887908fd2b4e1b8910b0d9742343cc437f8646003c15b892b152611642e5934d0d960dfa549c9e30f7a2772365c323056e24ac5a682cb0ea2003c1cc85190d962d045128ae304561b2456946cb82b205540a785cb08b21b2c3c782b712562d343688789001e0e6439687bd13c6518c5138ae520960d6c35183712016214442790930472) (ReplayFast.packedGroup 6 0xdc43228cf715c224ac56447bb84e22c6c48888c702a62aac3dd8ac90fca288c7728b3d06e233da772d18f14ca296267bc69d0e6217043cc47e58f762b2434e827116361b4448888c721fa2cf485287310b8244323ddc27116360adc0a98aab12562b84227864509f22d3451144f98bfa1e24115947c84e30adc3688911118e054c55589d913aa1e3c1388a2309f21eec56486ab08b21d3c27e84ff0fca2ca434f8a6514b2463c59e8fcf06e21cc43cc93db0b760f74973816125911f9627c8ae10c8a1b4448f88d302a62aac3198b31234a2c2ca0f8b3f0ea64aaa3ddc4f915c219140a98aab04e2288c11587890d4a112c3dd87e518b32ca42ff86518c662cc2322c6c90d8e2cfc85a8b3089f3054c555827114460adc488892b15921a9427c86a70d522ca459e873106e241ba27cc2b704e2288c42989d913aa1d3c14d84f90ca229647ea807b0c8a3162328c153155608ac164922906da0d640a784130ca1316646382b712562ac65648b2921c62bda138c8c70d5a08c4138913d0c0a1e6c5948b3d11af0e2c85242718da24c7422282310d5a0adc46b92cb18b2181432a8223043e09c48dc829891af4a1c1c58272869f1bf41a747bb8bfa1a7422587e489773f9c57043d78c620f5c95a4327864e11f60a9924f15550c9e1938b3d254a3fd425d432788fa054c5558a5906de1eec511822b15a23fdc54087490ed20c9c08b8b0a8f770ab41e0447d83f211f451186cd8462424223eca590d9a054c555836d15a22a047fb876908fa2c2a366d10514b23fdc3669455166d1b363b38b310e2a054c55592292126244c427885106da31a416487890d7e2ac4224925f16523fd459e873522c242042dd927482a7054c8914597844607c211fc2df047e0da21f9c5ff22be165c46143a7832a35820a9c15302b62c6a1c0cd89033634321becd671dca066c72241579ac2066c71d4153a1f22b241c08a2311ae2cfc8a68b3d0d460e9c4ec89d502a6055c1bc92630056413c9b186cd01322bdc399837d14b242dc1b986b122820fcc17c87070e1a128457083db09861eea366c379229a2cf41d386cd0702288c86b8f7d02de33da880c161077d43e646b8b3f074e453459e85c106f21b3488090f91ef9440646b8b3f0b1e453423385d0a1f30e0451190d786e60df452c48d78bbe0de41d283811446235c59e86a302ae054c0a789d913aa498c01591010e1e0b4c52c90b706e61cd48a090ff159142de59492630d9a0e045118a5903ea0dcc0ec8f1691af0e04511838311ae49bc59490b721ae2bdc9128ac8a16f49bc59481d926a1235e1c185cf15922bdc7fa926516511b363668b3f0742518454046cd8d9a1c5c46b46cd873208ec87c45c5889e171232dc6cd0cb5424636d9090a1031da43b38b0b252a2cc21c0c381074a08d485b8b3d0d6e420285bc23506ca2a5c59f91630d5a0af485b83c4a72b14442ce538d810e00aa9c4c78f27a94dfe2878b0b0a222c6c7e68ae10e06143433784490b6e4dfc0a7839f06b54dfe37d909312424aae1cf85e70f5d4a262e9839f0f5e1b1415b83a916623ebc10484d30529233e16587830e0a26b48498b3f249e0d4a3f1c6c70bfe1f8c46791a4a49f0e6c882cad1150112d639a836f15921a8425a906f8f3221fe2e18af6896b12d4328c39f167d12d6487887f0732509458586db07362a04a268651166e174c2f68ae108961b0c27384b507fe101c7d78b309f6f07a401c803706153e0622a8fb68e57119422c872a8f030eac81347459bb614d47c0458b88aa41ba0f4c1e9001e162a1f2c3e50c1d162e3a2858b0e0e1e0457a4745a20a1d1291dc51702a2168a3a2c74515f144163e181e8a04b10ec20e4fe982ca0f227e7c387079123fe35688fe8e8f12740c284a08b17162c0f48741801e2bea393ca95016229ca2eec6cf09b1162e0f4800f0e8a2be43de81e8860705bc24e41e9a5561d040f48b3e85f3177461041e9a49e1d0418186ab03d20be457041e98e8207a4181924f0d561d1c38386c90e4e3f3c54083a924763fa4100858b0e9d3f3e3ab87af073a4e22393c74106061c342e985db28de2c6a181c74115ee2b2418187271636177c93247278e824dfc38791051556493c15e838715922bdc0f4830325121e0c2fe8727204a22fc7e792e515013f3e7f0839f13aa27643ab911d05962b8442d8fcf0a1e2c2a9bfd2890e822bdc56485c306061a6c3938a2326fe1e641b89389a25a2aaa9bfc74115ee0c0c564916fa7be243a122c66f0489223e1cf835683d31d044ea89d915ee24643ea884d06064a2434d87270e1a223c3cc85bb26c6170c58d8ac91f6a44cc0f48aab029e288c1cf88e0911f1d041c38af71232415418192890d36493c3a287270f2e45bc58d908315c251ec58d8af71232415448d888f123a21dc2e893c5159145be3a08af7123a25d4181916f21c62b228b7c74113aa2764944870d227207a45558371144544be5808419225e45bc08f8460a6eb14cc6ea53638b7e2bda610cc210b7e40da9a9c7570f5d4d2e28883e70b7a14e2514c7850d92112c4618851123a28a41a95265a4ca232a992c3e727b22d2a974c817108926b63c282cb135a40e2972c3a90781493e927874122c64a227f3cfe71635493e92792ab8e0e3fda950c5cb0be5456e3c482cb022e1d748ad51038eb2440a944c7450e82))) (q (q (ReplayFast.packedGroup 6 0x1b4c7d8427588f62c6c57b851f0a422d341c893a7159209d45d885c31cc1114625d8a2308f62c6c2db8af70e661484391850d0e1a09c4449854914b22d341c88ac904ea170c22885388a9312ec51184c115a20af615e8b3e897711ec58d85b715ee1ccc28c850d0e1a16d4260824303da12ec52c8549150113060a98aab073e13022a4cb0b02a62aac164847b16361e24914884f21264ef44908b310a92104c59f87552512458a2a4c47b0e022c6a25ac15315560b243518371045611ec58d8ac9096a170c1bf44bb9616054c55581ed14b20b243288a2306e208ac23d8b1b0736423c08b8ad30eba213c41d832506820cfc25d91330df912ee0a98aab04560dc4847884f1616045c1cd831108f62c6c3c489d713a6143429086f5277a2bdc2b781290bfa2f045e38bcf16622ca41db83b90aea18cc5dd8bb710860a9459b41ed8ca2288c351815315560dc4115847b163609c444e89d909762c2c2f7850d0e2a2bdc0f685490d8616d496785d30e562a0408b8ad30eba1bd42a58bc10a6205d45c8472b8752409a2a4c1ed1446054c555837104561a8c25d85ef0e2a1c8c2868b0b0ca211ec58d8b290a9217f422c92cf0dea2a041c39477060d1bd60a98aab06e208ac39541ed9446054c555837104561a8c25d85ef0a1a2c2c32881ed165217f437a8a810e571d7446746f59446054c555837104561a8c25d85ef03da1c54391838703160c1c98a94768a932ca457b815315560dc45648bb107ce170c1c38f82897711ec58d8153155627644ea85191f9a40b489985b715c2174c2f58ac908c6119459f8e31073e152451485ff166107b632881531556288c1b88af703da2b242e183870316063498a91af26f507b60a98aab06e217bc0f680a3070e06320f6c47b163614842868b0b02a62aac1b8822b097607b45688a810252045c3ae88cf070e2f0225dc9d913aa11ec58d85210a3e00ac0f38af70e2a1c8c351815315560dc4115878915924de444485c30cf62cdc5698b5303aa16545408907040e12ec9aa8b308d87147c29086790e5517be23d8b1b210e054c555822b13b2275489985b30b6e2b2422f846308ca2b842fc8e31245a400c5408b31211e17fc3638b068b4348a47e485e088f72bdc23d8b3d04e21f5c0a98aab281e16822e2c5112249170682d8b3c8b4717f4a2b45a1a0b62b2223ec0a3094911ee23d8153155605440a98aab0b822a04511847d166e16843518371045643a40a98aab05960d64427883b04e2227440187d713ae274c2e985a315c217bc585839b0a2e1d748aa8117210a0c942a681bb037a084c853842b0176210a2d1c44f0d86431c2d145c194462b442d0447d82a62aac11583710b42513454082cb08fa0d4c84989130b822d4c57b45c18b42054c555944d15020b2c23e822b06e20d4c42787890f2a42047fb447d88fa16869b18595166e2cfc0a98aab04e21f5c2e085c515c21684226947b159116863518371045616842cf86f50e061eb41bf45c182a60544555447b969a2b2413887d702a62aaca078af6863f181c3028654857b170458d9163057a1ab439a815315560dbc164827110f227644ea838b063e2b2435087e506fe089c3378273013211ec3a747e5871627544ec85c11636458c18f86fd90fe2b222e0d1630d5a09c443c838b283223fc3a78ac90132139435085c127d509d64ec89d507ba41c459483e715921ae405484a504ea413a292c3dd07ce41c459443e9a0f607021a7c34f191a2cf21a7cae105a22a0459f911d1232213416b82d50e421e3c0a98aab13b219148b18a230d5a0e14a228e7483db2cfc2ca8b3706ae0fa40f68525069e19463998af68a4b054c1cf8aaa83db165459b815315560dc40f68a2287d3054c555822b0a4a288a1abc6c50ca10d3e59f8595166e054c55581ed14461a8c1f4879906fe241c37e89151fc21ebc1ab834f0ba6053c3f78b1a87d3165459b8633167e0e1c2dd936316362bdc2ca8b3703da288c35186ab13b22754598875307d22cfc3a985ff0d4607a40a98aab0f12234c428884f11864dfc3f288ee91a707a40a98aab06a61f96162830687d311640eb81e707d24bc425285d3013248bc3d747bb921e1abe4ba8a648c8b0dc472445958f7e2cfa138c153155609c43228b3d22c62cfc2ca837114460dac15683ad078116563228b3d04e2458c59f86af144608c41d6909103f21654469885302a62aac9278ff721320d4c3a48b310cd21892357c8530b2a054c555822b06a61abc5408e4909811abe1388645167a2b448b18b3e8c8b231c1c7905b1fea2ac22cac15315560b2c540859515a22cfa25dc44d089612ea2cac15315560b2452c81e9058a09c44639163167a46748e883890d5e2b241838b2903ae2d2c57b44c1a49e2cfa138c91102a62aac1388b1b09822ca486f8b3d0b2a288c118852514b20b241b787350c8a19843cc85c123462b22322c85302a6464c555459590a609c458d84c11652437c59e82b70c662cc40a98aab04560dc42ca8a59070e05440a98aab06ae0e641e0459582a62aac1b8822b0bfe214c48887890592458439a922906b2493c2ca8b3f0ea6236a260c2b70da2231c3dd86790d1a1d3c2228645167a463c7728a230cba0e345258fdd090609bc30d928709820a62322c8c70c8a235c51146458f7611241388b1b056e24440a98aab09f2) (ReplayFast.packedGroup 6 0xdcc0b98c1b1886092c5b54a818e261c8452cc337066a050c32ac67d0c0a19d430386f1088a037410f92170ca91abe6258c2504962dca326c741070b0ea485642bf8e82181430582bf04420ac40f842bf857e1d0433e867504461aba15fc3850e8200e495f87130cfa181433a860b0e16192c3268597057e1bc403d904313b10e1601c92bf0e8228b41c280dd02961652516c7130e161dfa1c2c7410c0a182c94f86ef0b2e0e141e443f7891e0fda514c6050c1600e411090b103e1288e30386090aba107a4ecc7130e420cdc13f91b693a7274c516836d1835275e1c38a6893ab19d4a1049d396920764516491185e6480a3a0c7210e261d041d4833491eb00c410b884288fb1a1433a847c91b7111c902487f8c16182443f48d782f61272469c6050c0e01ce03980710ca5233e1a392e9234d227630386092049222632787130fcb1c2c3f2487fa4da421a43cc7130e420a14140833484bb1814305825d100708840f840a1a446028482547e58efe111c84e47d581ee4b023a0c7130c0a181c385864f043e1d023cac4470ca51d0688386528a0b1b5420c85048e033f7c37ec4430a111bd63a080ae8d5f1bc4328c445063d190e1918b3e8c770c8c0574633801e30ea2f7c443215d170600780ae8b734f3c7ec45958c96193403d45759f5635ec2568fa88a9b146492c454b8d9e012c022845520f91526369876727e1149621c844309b1138601c92fc89832c242eb8b188977011c0258570896f44643ed447ba62a46420a9c5190ec6054a210c31b03fd104e077910e8803012c99643e388aa123c1e884dc86af1464a41434f9f0637742998f8c86831abc48e4327873a4fca18ac1951ae909d62eb85171d3e3dac1ad89190cd21eba138cfc911c107b6164873506fd06f63aa85e50f5d06ee0f4878f0d0a1194a0041538f1e500c2dc40af88f62c6c0a98aab098202bc59e85cd0cba44545118b290d3e06ec56481bd24520764428897522b22bda0dec47b163602bc59e85cd14b20e549a841bb8b8202be23d8b1b03da2c2c057845f1f9643640dd40af837a11ec58d80af15ee172c2dd8ae104ea2cfc2ca8b3704e217f462c427195921a8439984c102a62aac1388b2921861ab4511822b06e228a2138c6d1056e1b24564844b02a62aac3c48271212e1a9c319874f166213943a984b7255602b448e88d1118623d4113928084eb11ec58d81ed161617ac87541ed88f62c6c05785cb15922bdc2dd84c102a62aac0f68ae104ea0c9c1b7831514b10c9e0a98aab27e6441218ac6a104e221e40a98aab06e2288c292935b27c213948068b3684eb2b84225850f0d421ccc23d8b1b02a62aac3c4827111262cfc2ca85e10d922cdc48e89190faa1e641b5836f06e22964511834f0d5a43442708b2883db02bc57b850f0b7613040a98aab03da2cfc13a8a5905920c5213ac595166e1b3c59f81bd015e2bdc39985bb02a62aac4ec89d504ea2a047ea82cb15a645e45118b31263a42fc31d4275870e07a42ca8b3708f62c6c0578af70e66172c56485bb04e2224c4ec89d5281a0b44184810302ee14e41e483e70582190c59441bb8b2a2cdc23d8b1b015e2bdc2dd84c10f1e054c55589d913aa053c0aa8159037507b623d8b1b015e2bdc2dd84c102a609d455541bd88f62c6c0578af70b7613040a98aab037a2cfc0f68b0b0bc62b8413ac4131fce05c40b587070e2e1dac54093f306de0c2452c41ed8ba606f48758b3e837b174c23d8b1b015e2bdc2dd84c10f1e054c55589d913aa1eac2f285e70b2a2c2c5708b370a32117c7e59467029e05540ddd04b207a39d451140af88f62c6c0f68155029e1304138880302a62aac4eb89d304ea288c470884f107602bc52c82c906ae2b4436d83271502507c5708b0b0252178c08b875d064a06ec0de8341067e02ec4218ff7075a109420087670842394a1abc1ed029e054c55584c104ea288c4709093015e296439a82c91242213c41d885112ea1a8c23d8b1b04e2200c4eb89d3167e458c15b84bb150244743ab8ae11f9a24ac5858ac9022e17947e88325037a1ebc05d813b067e0d5c4218b2907c63f1a25dc2b7075212d61e0845182c60f1a15ec7530f5d02be0f6814f02a62aac2608275144623848498921109e20ec1b8847b163605540578595166e0e1c15b92e5070e2cfc260847b163609c440181531556275c4e98a811faa0b2c88e875702422b847e68b0b022e42142f28fd1064a01340de80bb0276084c42140af83da053c0a98aab098209d451188e1109e20ec1b8847b16360554138880313ae274c56886db1502507c1658b0b0252045c3ae9085064a084c1938ae10bc606f40dd80af0276210c1c3804c84eb27544ec847b163607b40aa815920961e3c15e8a5908a209d473a8b370b2a0c9e8d687151fcd09d657089d513b211ec58d81ed02aa0564825878f169a0e4456484511cea2cdc280859509ce4d0c5688b0b0b062a0408b8e4b0f2e399a0f6c47b163627644ea8275064e29640f481ed08a30e440f4846508c619e41569131244600aa193c47b163609d422c8735057a288c25a8af6857b130415e82e507160eb41934275898211ec58d8271113a054c55589d913aa16d42db85d30a1a148428c8af7161612ec5118451150204a408b875d0a9a09d452c836f057a4fcc20985c315c22b2420386b91662)) (q (ReplayFast.packedGroup 6 0x32645e48b850996034c05a801f0552048436f927a944703ac5f180e718b604dc46b81070ff2211c1f28b7c93e303ac5f180e718b604dc46b81070ff2211c1f28b7d253e307c0758be301ce316c09b88d7020e1fdc3f68c4513e22db44f9c24b12bd27c6622929f183e03ac5f180e718b604dc46b81070ff2211c3fb881713e2092452649f198b604dc8d38c3320220c444ea495f8102030c04d48d798b61cb6179929f183d03ae62d80eb180a1cb4178816318dd1cb60758c0502061a1439086750c161824385872d16da257c60f830b11ae31bc8d4824f124e24940b2926d192a12944f989f10b7a27ba4afc0eb180a1cb408186870c0a19d43058b7712be07d40b1827292bf1c84081870b0612235e07588d68e5b03ac0b08c0481d703ac06080bb16da2e1401a804504fa1f5464c819f17910f963028607041a086462286ef088a194a075cc5b026e070462d8137020600bc5ac85fb0c0a181c404880b101a1fcc83c883101d2307c5bb8c45043203ac17281070696001c3b987df084a407a075cc5b02062ddc62282190c0a182c0fa8243054d03a640590791012204c3f98137005e085c179810d020e0d2c1a28007001a03ac07487510e5a1f7c0ed81df10b61a7c45f83e491af058c602489d88e6027a41fc2f7020d098e342867504c6061424e91ae886f2ac41efc171192907ee64886050c16032c05f80c5019231145c28b6d180a05e48b988d718de307c12191fc80af03240e04001842607e402086050c16298c01b805712be2cf45118aab180a036c0a38a99150e22741a38bc9107e21143fe881b03f600040e487e1183e08848b98b6d01722e140228b3f0bde01ec5f18c93086e0f7c6474aab83f2298c4af8a23167a015c10980410c0a182c1a4883f108a206c0fd800103921f8460f80c122e62db2543ca630282011c0fc895f14462cf401b80db1fde2272511cb3d006e1c4c39086750e1604ec0988c051792036c0238177192a1e841de83bb18de0cd43cb8a870fca183a4afca6306220c6c2098bc8913b324439086050c161c2c5a482e5161603240628c0516da45cc7ff405794c6288c5e4831b167a015c02a84250e2619f434286050c0e1c2c570909d0efe1bbc0a48c91169210a41728c8f1616227494b895e9447109401b87130e16011c0a08ae11fde288c3bf4a638e261814303870b16ee2d8c18d8bc914c61094570909d0efe1bbc511ca23192210a46474a6396ee2d8c18b8c87155630145318ba7183e0bcc09b92a7042601043f0884516fb2cf41a54a638176298a5bcca23191d2aae5bb8b63174e307c179813704262aac0718b3d2646041a5bbc7210e16097418491b496c72e9c09b8213183e072417981fb103620fc1a24b49842646d460f81c903f6206c41f8b49180a2a645b18ba7026e0d125b1d1b5183e2d246028a99042607240fd881b107e07e45b18bc902622cf41a34b638e261c8420983bb06692d2609d8c1f0392084c0fd881b107e2cf41a44a9985ca46d460f82f315312cf63b98ae1088e1ddc6494b0b9922084c0208347107e211440d81fb000207243f08c1f085200e41109005191d2aae188831b22862f2254cc2ef174e05d46374a63850a2e12526c17918dd235e342867511ae46ba4fec213063607ea4ebc0bb018e2e02444c21f0ca1193615b89d507520f1c1e0838f0c990afe5858193032a2dda050c0a107320afc33e86870c0a181c4ea8297056e22223f2c7130e161dfc0a485948e8319f433a86f101ba485a050c7410c0a181c05087e5056e193a3f2c0a1056e183e38986050c0e1f921bfc6070c16087410540a1857e2cf40508a9913ae1e0c1b586050c0e0e945558387147627f45318a6105961a8c115873122160dfc428884f12ea457c307852914992aae1c580a093af2a6455589d701412c2e5dc81a716f92a6658582c7155602841b585fb0c0a181c1bc838b15722a9c5598a090f061cd43ad869b03b23ee4532943310b6219c48687990a562a6259fc0370c16182404680f100552cf633e868713aa0a5a585c60501420e2c5858b2c966f0b2c598c22b06fd2aae1c780a093ab181c3058aaa8143028415f87210e162cc45e189d508260c224eac9d514b92cc662a82bf0c0e182c18d8b3093ab0afc303860b13aa2cc66188aab843e082a4eacc5505ca0afc302860b06362f0c4ea812100ea05040f98b9893ab0b9462a80ef253e2e62050c0a10d0e19d44ea8aab055a4a7c1374aab8e4244a4534caab1572407453440a18e421c2c1838b310c1618143858721060e165c3438675055a09cc3908fb70e160282598c2bf0c0e3ff433e86870c0a182c031804503e22ca615682989097092c4254b1ba53a2e5252cc73714b1195634387210ca92c2e4a48a268e830afc542462b8cea1d3a15fc741057e1c2c3154b079056094a4a4ca651ff248a24a3c9471292165257bc44715c3089418f48038c0a182c4014ac998462d8c2388c1e95632db42398c909557309c1b9837114752a065b58c6f08e231d252cc69b24ad274e5da8b7903362f6232ad35d06cd193695f8a80857f4afc3a087130e42193415b82bf0772296215fc741056e195415f86870e42181433a870b060e2adc1378a6913a62ae232ac64d257e1d04389872103862aac32a83349557193415f86870cea0ee41378a270e161c841838a5d1736) (q (ReplayFast.packedGroup 6 0x1a6c351893a96631a8c598499b933626e25b2c73721c92d6620e857096931a740ec939c933f0824199499b8bb6267a413ca6506da209a3a1cb49133601ec3a18b588d970b2439d85c30d421b2a5a3c77103d20b449c449b387ce3f123a1c0350076174c1da8743168e17942e089b3134e3f2c7e689570e7617344ed8b65131a446c5b6c7bf139d2d964ed85bb029e1a840ad897b073e0b24365c36f0d960d525b1c2ad27552d664cd89a900f51d0e4ef85e7133d1a0e3a186828d6f0e5c35b4b49933601ec4dc899b00f6177c5a346b784621adc9584b478ba60ed44ef499b8ba60ed44cd89e2967f0124022868d0d020a7a4cdcb3f168e17942f3899a968f012c02385d30ee215c428c899d8bbe179c4ce4b3f809601142e98fe308be2cf62ef89ba962f4cc425693e888130f3402d887123a61022543c21f087618bc3294435886a3e624f8c02d007a317a43cd1f7107f470c90548118d3a48da181c4c313e1099e454800c80a3110c2c24007800e01443ea92a884c7110c0a4858480a3001c06480b700020f7458b887904c60114042828118ea30dc028826717d20a140cb8c8884cf182c3029173184600041ee86850cea49f45d591fd04860c0c055405181922c5c000860b000e18148b98c2310f20a0461b81c9008a00d4042904b01c60f7413180511022205c3fb826717962cf4543426798ea00d4133883f17552cf6029832123fd2c5e3ea80069617131c4f84ab18eae0b2c13a49f18c0e18249a747d5888a1f524ebc3cd0811001e06389d713e203246248007033e46e42658c4e800f2ef4003929b17ba06646274aab968e4c2a54cc4290fc12a1e1428c8894c74ce43ed4a4d81ce47ea511c4ff11a5099e023826685570aac04f455b8382156c15349f1818e03045b249d98086010461a495995ea1f0c57c48d78276318243cc0c9171120860078a468ffb3fdc2fb44378f7e2a0a000c43700011fe65cd895a8fab181430386ef213910de302860926250fde378864e87cb1ddc05743df8cfa181433a86070c9e2b8437841db8c0a182421e83f681d7050c5334007808e03dc3ea400180022e9c00381db0a760f7c64983e50aca323c215843702d6060c0bb818117c631bc6028b6d027a03ac95787eb1146003221bc001174e0f94077814103b60f7c3fe8037192a21fc3fc43e583b60f7c3fe87130d0a1c7c33a870b179215b41f28437192a20843d489bf093a405c951482187be0f9464a8001174e076c3fe843706fe30140b4819317c51ff6389871f008e012c2b643df87be012461981db000e15645e487130e42316c19c831b12d90f7e0ed80070ab22f2421b83e5192a00045d383df06ff1a1433a870b06fd1fe601b86752096044c23e91df137d1e6e58b8b3283b700045d3931517920f940ed908702be0f7a396d28d0dde10120edc001174e4c545e483e5192a1a1433a870b03b630141bfc17302ea0dfa0edc001174e4c540ed8bc887cb00041f28ba6886f00045d3803710fe0f960bb83df83b630121bfc4a50f5226fa0edc001174e064c0cd8be303b62e12133c0ef2095093e098831b13fa0d24410884483f719d493b40079932001c64a81fb17c6164c342871f0b62181433a860b049e1e6c8ef8266849f1a1433a8007049e129464a871f0b6226fa133c1f5183e2c5452881d91431093e64c8007192a07ec5f185930d0a1c7c2d88001174e19d4385817f18de1ea43cb8b1c83f700045d381db170a32640af81a31809076e0228b3e800f00045d3800702ee3012003cc99000e06645f140eb8486093c1268c1f10063112006c579001e15f2003c00102d62e9a000c00118b6040c10c8217188a2ddc60f400181d6324462d813700022f24072800d16da076c08387f7000e205c06581fb188a30cc4ec837e83b7316c302860b05ca0bcc1788c1f18de099c0fa400d80022f2407280eb1922316c09b80c5000e041c172872c800f039401f8c9118b604dc01786070c121fc43fb87fd0fc210942148c8f083e14ec08c831106362754619400181d6324462d8137005e011c1f287f90fee00040038b85007a1f6c4c08813086e307c179920b020e2f8c071800d03b61f545b69331049e2ac41ef8c6e8fab182c3048035271910de0758c91000200bc1f28c5b026e001c5c2803d0fb626043fc87f7008e040c390860b0c121c2c01c929f05ca0c2408380e301ce00ac5f1808716da10dc99840078ff21fdc0238c5b026e001c60f80390faa2f8c073810705ca4a7a003c7f90fee21e462280eb192200041f2804718b604dc01782f32416041c5f18007001a1f543ed803510262db412581da90f3011c62d813702062ddc60f82f32416041c5f180e30faa01a443c81208003316c06580bf188a2e1400088d68ff303ac64888170ff2032c05f81fb188a2e1446bc28118651fe601780eb19220f9462d81370fc20104619800718b618143fc830f183e0bcc4ac47f982061c84303870b05ca0c2c90183111ff90f96212843108522de464940eb81d62f8c0738c5b026e235c17281070ff2211c08187210e160c2c18483e50c0e480c1888ffd18664adc64389f1077230124f8c0eb17c6039c62d88d705ca040c390870b061604dc08387f310122ddc64f8c4491af03ac5f180e718b60f9409b88d7020e1fdc41889f1180a288c62280c724060c440cc8193032a) (ReplayFast.packedGroup 6 0x35622bac04b008a15d235ac32b0e491a0e0e488788ce3135c268868e861707a418546298ab245422cec24d12bd166686480b50a12140c04786d126c9161e06880b508aa0a221adc5110eae1b041ce933b0e0a490448c90930f5e16641ad452d805a298a1a2c13705e60d1226fc3cd084e0fb2236c4c7016911ae017802d197911a69198f18883f139c54841f384da09cc0e681f28837004487643f380223fba1bbc41b083e18a426f42538e6616fc81b936e82a7008c22d858725261292036c1e9060a0c2411081cf03e101ae0198471085a445a033c7c3015d01761798eb2807311cc7a940378e7a292a01ac3730d4217f40ec80371f8a00e48b0890f105200d4461403988d211d45838670806f0dcc35088bf1192219c3ec882b121a094c2369160806b11ac129401586f22ada009c7330bb63082008c0350022004c4e74011802226a44ef83f3002a1efc01b806906d624cc01c837300ba258201cc9a900220fcc00a803700d20dac4998b63119622bc4ef80670eae1efc2888785007224941638a0480bb26a400883f3002a00dc034836b12662d8c5be864100b900de4ef801113520fcc00a80670eae1efc2df87330f0a00dc4ca869b16de24b459b8973225a253c163837308a5019e00a83f3002226a44ef87bf118a019c4b3896f129601a45b783731251019e00a83f3002226a4033898d00d316fc39986a1206e232a033c3a900220dac5b18ab5078222cc15b8984802b005400889a916fa277c034806700d601b44c485c306ee25a44d389550f7e27045b78641126a054c4de4377802200544ef831106ee1efc4e043f38022277c3df89cf00d601a4033806d0e86277c2ef837780222dbc5be864116f200544d4873313be01a4033806b00da26244b48935137a170c59b83e712ee2db48968954802700443c9801316f900564628b7d171200543208bcf00bb017400889a9126e255c4c689c902a70f9c5b6405d802226a42e1898c802b00443c9801480770f9c2e18b6c80732df45ee873f177900de5be803713ca265439f8c1e806f00443c98b7d0c8201743558992806b00443df89de80271aac02e40118022422c00989c31352144400883770026250c8968963006a279c0ec873b074a277c01b803900760de48918ab52252053c4b882c50b3a0e846da85351e4500d64d48011225a004c4b1873b16fa277c31a89eb006a270c2888379156a44a44b882c50bbe45e201ad08b0021004e34189c900220dec89482c516fa1cf43d186b5074a3f6c2dd906d029e08ec92489a913be1cdc44a801312ce4e544c4401380220dec44a8b7d0e7a1e8c34883a51fb616ec836814f225a004c01a81d912ad00d64d493831371004e1bb8936802325ec009801112e22df44d38963002a2e244a18b7d13be1b7c5f1839f129100564ed89de8023004c00a86df16fa1cf43418069002201ac036838f0f4619cc33d896b21c20ea42c2865320d208249b54015871e1adc5be873d002a41fc01a894080272df45c483f30026054c4a192551281054e4d480150e6e17f449989df0eae00dc01c822b006a258c1b681d9135a309c2968db2806b24cc4d48b7d007200ec39e87a320fe1ad44b0899506da07641f38f18802b2df45f186830e7a41fc4f2401387e62df41b58013002a0e3c5f1401586d6277c724885112ea26a45be838f13da017435590e3132d004e1f989df073a2e243ab831113522df401a8013002a00ec4a1893b12821cf45e1863917d20b8c49f85bb0d8a054c45f90e3125a446c5e4892f126a144428343f3971225741f986930d3224ea4aecb890622004c00a893305c624dc49989df0d821b7c1ce875713522df44db86830e7a1e8c35a899b0f5e247448c884d245225749ef894e93372df439e87a30d6a19e433a86730d061e2c035806d133630c43b0865298632df439e806900da16143bf499b8ba62df44ef806700da1d8c9c487250efe154428584d9133526de49989df05960e744d48b7d0f0a00dc01c803b12c61cec9148b9b109e25244f3873f0c3e18d433b89eb22be143428787250ec626da499c03700720c121f9c9df0dbe0fcc1c489da87e70dac4ef86c1073a2e24165875713522df43c28039007624cc49d822b1c922144427909312421ebc2e9838f13ce258c39f861f0c6a1cec33c89eb22be0fcc2869439138524ee4a18683127524ce1b589df126630c449b89a90e6e17f44ef839d0eae08ac4d685111292258c5e4895498630e744a78949125924ce1b589df13520f9c1c78c2682a726a439b85fd0596277c1ce875716fa1e1448a8fe110b61ebc72491530a1e14442e9814f1266054c49a4c279286258c7248ff91f89307e01c803b180b1ac430f4be996fa2dbc8b68942966f0e741b88b3696db45848048fc489f31f5c27c49db96da276a5e1c03700722f0a5f1c9e70c8227b25eecb7d007200ec5de86410c3e1acc4a04bcf806a00ec22c85cb258d2ef65de893a97971d5c4d64bc98d6a00d401d84590b9212925e3c5331f4d2e165c284a497870e241824a058bfa28125decb6f13c90dde1bb8b6297771a8487f4bb9835e069c70c4bb79aa606ac68b4bb59d6a0bdc76c4bab9ce6452c70749df96fa3fec4ef4ba982e23f2a5d3c52317512e6677d8f011b5d2e4639e90e697130e2c5b14b8588aa14225c0c13b1ba12df62e089a896f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22b455246118e6e1842363caf3159e2ba43638aec984f0b542cb4c219f0a377c2998f8e883f2aa420f8a8a983f3d147ba8f2b0a2639a217dc73d0f4a0e641e1816522460bec3d1867325a6277e4ef8a8507362aba4efc3a1073e29aa17dcff523161d9488489df008e0bea43ec033006200b467544b9a67221021bdc03710fa246442684b9006e282c43e891d12ea2994545837b1fea2b0a5f4c1cf0c3d21f660f8be910fa2524610489b8e7a0dec44d487da3161cf45638a8b0d820dec3d1867b249229bc3ab87af10fa177c560487d932221f2610d0df1585307e7fd8acc97d300dc5054be3a07e30f25eecedb1d720bcc6d34bcf804e00a41714a6d9e2a04dc6de48ad82a239f441ace03033634fa03cc07900ea161228aca6d058e28ea289c1c9049d0bf614790c90d1d0bee199899f043e194a117cf171ebe0bcc6ea41f185aa07c2116c2c70eae1e1448d8919106a23bc42682fb05fa144c28a9039067e08b411788ac9793086442141bb88c606ea515c2d306f643dc89a816b145522568a688950de92f0e80581f0977b33240cd8cb4912b0dec3b9889526a2453452e82d3226a05ac5be489586f63fd444a4b919bbe0bcc79049999baa372c18b8dc0912b22548a68999163d277e4ef83c09333453457d8bbd06f62e4439e90db0f4a00dc8a683a5225241b438b814f02ca0f1451381d9129e26644ef4bbda29a2cb25c8d14d0de9226e44d9248971301dc8a342ed84460c2a175c37922510ba617582e905da377a175cdbd05d63c825bec38721ed28161648a0496f311041ea83f89223039c48848d9891e0fd2099c1330856151400646678dca032c27843578bfe101c46c42078a323f2c2f4820706ad166e33386630b3527960ad89e496df181439f872496c70b441834b37805e04d406387d2960f05249874aff8782088418349df8e7a1dfc00583c2857b1b1415e46138bfa0bdc17593850c2510d621a8bb12816159a3b7c4d9088a484a282c4450a15081e282821f040e10643b786d527e2277c2b38b01023e051423085ef09c518b63168ffc956f3f4c26e4ab5804a07ba54cc02d006200cc0178dbb197e12646db4a63838a070c2ca49ed8ebe1dfa475c90d0f3122f6824879889cf22f4475447988961a5c273847893d7179408b906513cd03d607a937693cf17947f84837906e3f123f2c5d30a99004600887e48bdf00442f746558022195243fc01110fd16560088594837700440dd4401802210022dcc0110b712796008933693bf004489742cf80220b3a16cc01105b1276e008905090fb004443e49d780224f3a4e7c01128d52726008941c938700449ee49c180224df24dec01125e126e600892d485870044161410f8022043a4dbc0111c6126b60088fb49353004493649a780223eca4cec0112441266e00890ee932f00448654995802243324c9c01120c50b0600882c088c30044230498d8022413a4c4c011209524160088904930b0044802402b802200aa03dc01100f500e64c280391eb611c47aa403988ea00e24c2ccf319e211bc677497b88e233424bbc7170efd25ce10882191e651026213840892e31cc481142df8f1a510211ac0110e3a0b8416f823515fd25be0088443212907ae03c848f25c207ac1fe44538f06114a3d0c0430f4117163c385c492d71a8c59b40358f0600d24acc00f12b1093e109824e83db0dbc0f642758eaa09d24b4c69d27ed259e09d81c085f31ccc17c42458cc20912393c00f0e4d258e3998c2089d31ccc27448278456209a4b0c7ab06450f5e34083d686af17a41ab495f8d924aaa4aec73726951b1e363910292af1a748b249558d3a4c924a7c69d27390026096800888db034c236494b884e275a3c0c76b0f01125e28d84968d9b0eb4366494383d245124a0c1e924450c1e0f48306861b07a4186430983d20c2249fc1e9239508061d482b304020a5249ec78926011d2e39b874a92071ac4481493b8ea6453a49bc23926e124d63c3903a92674a64809492f83d23ffa496c679288924a63428e4683b7076c923462f8066490a035c69727c1002e0088447044a24f2004c0e5020d001623880090fd60274002800b00d50f6631783d88c3707a430d49258022097c8b98087273605bc16c47a181922a62256c4ad0f42012c02284db0bea117c13b48c98f7e2772462c73d0f5121e60ca8d288f4312b44f1804500961e844e886cf09ba1a3415b84048f430114025887900c2011c03287bf0f422772461c7c1015d22ce22a827686271cf4030804b008e019418947a1a2d61e84189c7070e1a0c4a43cc6730cf21372256c4ad13c520ae368874f056e19ec2024743834206cc70a465d8e0e1c342b6457599ce3bf42388efa895b19744d085750bf212b44d547058ec615b2256c51909591bde66684731cb912b62e08b9113ba1bdc38289dd0b820074032899107ea12b41f389cb0c821efc4e844ad809601147d18d79095a3e82382d12722723f5c49c897f029e0e7c81e45758bce15d44d585c11722277437bc7bf0b8627445038990898b012c023851909891ade73284ad1cd119762fb89e3133a278c030805f0036018c03289bb134215d437b89dd0cba28ac88a86b7127207c44ad90b903b23caa37bc7bf0dee281c4e846b780c2017c025801b008a018c032865d1456445449c81f112b642e40ec8f29095a) (ReplayFast.packedGroup 6 0x353a65cc0c1019202ec65c4cd18e863bc2666c19b033e357a65ec13b025e361a65ac045019a01ea64cd149227e357264acd431c1206d476b4c93818202ec65a4c9188ce4cc249ec75d127902360468186991f3fdc3214b85970a142a646c6770d12128a644cdab1b1e066c6884c878166038263ac3c90296071403d4c6f826e4002630cd071b2a066c6be40bd817a353a62fc48f2389316e69d819b1bfd027e125809e98b300f46924c4f817a030c6594c4981ca0462622c1a30336364a61ec19b19a530ee07b8124986b159409448c3815e1f0c54146438dbe230c3214c33928204823bcc6ab0ef1149e2938a5c930f10b44c34c318f1a1e3c2fa4c278cea1a142504c1f84963afa5f4c1e906021c925e1c25f27352ee610b82191e112ede17882f71e1d0cee19d80aa974f1a3c2d791a091eb04ec47a4b49842e4c824f5c75513d52c862e08af495631db42b64aa3a8b6209a526cd471ce2069c7064a379bf239cc0cd8d34946b28d40d681970352345a51acbab032a064c69046b58aa61ad2439ca2f10e6064c0cc8d2a945f28bc4398bb6945f34b46f781b51cf9233e66d8cbd198e337c66c812d0636084c17988ce945719cc4ffc67b053126ce9d487248f4b05dc0ba87a4800b10b400249798c8e192403d4955817635a236dc6db0f6924d60a88ab0923f08c430286b30d1d232e1c58a0a916b07a494545ef808a17ba0e6c1cd03dd22c609c813d027e368a42cc42d10b213aa12ac1cb05060124220861d1fd609544c692ee91374824928489182961612439c1951771214e6978e6d033637ca3f1c5fd05921e243ac88728faf3c947b682f31bd11e9e9b087e285d30084174476f83a2082a39ec115129a064c0cd8d3c8dd33bdc23a8ce48db338d47318e5d1b1e031c021842714991b1e16482cb1469189e7e48e488a7314e450c45a384961a0a2cfca2f059628da167c2c9059d1546068807a89bb17d42f986d925a5107e20f8b0f0bb22c7a234c61d24650dee6628cf505e633b201bc38f006d0d6e22a86d509b90bee023804906650ba600f82e2859f0b1c53542478ea61712122c049043e01ea081cbcf26ce0fd45f44037a226040c7fa8b15006e040c167824505f625248368a9e806f040c01b8a18820709148368ff5048e2a9417482fb059e48a442987d7048e040c313873d0f4619cc3d285bb1fea2cb422690f10ba605442cf424785d20b3c17d873d0f461a449a48a9505d20b3c0ec81030c4e1cf43d18673244a174c8788aae82070ba4313844d0f0e0b3c081873d0f461a447fa90db231600dc1ad837b0bfa076455486c1152a0f9c5a58955117e1f64123923108d10dee174835b1fea2a921adc2fb059e48a442987d710a208ac16486270e7a1e8c34886790ce61e942dd8ff521b6462c4ba844d0f0e0d6c39d85111196420c49d85d71366174c5828adb164a10643b7435b95e22bd436085a285d3189c7fa803705d2177c1ad90e10ae625e21adc2cf0c4e0ba41ad85df059200dc7fa8a1d0bfa0dec3ab8551119628422a8c8af0b8a28421bdd26513fd0d6e01b8a0285d300dc7fd8a26859f040c01b89f502062944122906d0206462c52b862702063fd41678a550206291c2fe822b0f0e040c39e87a30d2219cc3d285bb0a221cdc1f393df112222c429b88cb0ae6174c87090f114622974165835a859f040c51c424585d2053c081873d0f461a443d285bb1fea436c8c5803706f627d451e8a5714aa091444a82cf14b909162fe86c1148e4e1c1f3894f126a22c443b8244859f0b3c081873d0f4619d4339878b0dd10dee36382e98e7a1e94167816b1fea436ca05814f02060bec3d18673006e0ba42e990f10f4e0dec2a885df15da226c50c42e98e7a1e94167816b1fea436ca058573029e040c17d803706f61e9c4bc82e915da226e58a81d907ce3c646db82f11e210ba617d873d21b60dec3d285bb231611342cf88b50fae424c48f922905d2417454a889b14550ba617d8ff523162a9444a889b05d128ae57a8a73152a48fc44a4979943a286482e8a10915b073c0fa47a783ee08847f446e98ebe4b4c1d590f10f4e03f42f9815d2242155a2a8c89505f61cf486d837b1fea2bec2a888ad06da08ac914885112ea0b2437489b3164122b65598b4915451e9e3af90d901fa05740118021174d1b1e0818a5085d329ec57882e9164d189e08182fb0e7a436c1bd8a3c8c2308ac3134551806e289a29cc5d71429149e52885d7149d148e39b873b14c1107e2ef942c85d31b043ab87a6859f43840a7810305f61cf43d186790ce63fd486d87a5231600dc3b9877f0e921d7c3b18761246605ac0b2923107860f2413f909d087611141d291870b0617d45f18c1f083e1b1ca218c2106f60ba439d836d277e2862081c73d0f4619ec33c86731fea1e948c5894102060c1c913830505aa459c884816b022205dc0c08585079225e4112909d240a0b3c4c280d1012d040e7fa80370e7a1e94613830902ee2f0c01483c904423fac4a091130f4619d4339918b0f16040c90684470a46154490241038e7a1e9401b8ff5184e0c240bb83c902222f0c00d83f300520f0c0b5810303ae444c515894105f61e8c34886790ce616ec86d917121c245d48bb83512392461c1428be30bea1b1c29388ad0e6e184445f88c7122a224c29c83e7159a0af456248ad962a)) (q (ReplayFast.packedGroup 6 0x864134809d12ce307c9c7409d9012202c4c09079013a0dec1a54b598bee2d6269ec199034634f2772cb41159a170c57d4ed7933a006c9974ed58b02011c8c285530b710d7e1af85709d9f3f342a68500994b031c0648f5a989b31346524ec3870e03d2760c67f0d12138a75cc6770d121292759d0a11c353aae9c090c50a3615c2754c9ab13ba16fc4dd4ea7815e1c9c37a4ea595961efc5664c4d8dca313274fc63522821072716c0d30df9331e663824b1c09358e18c83171c593406720819b1ac533fe223877b0b112aae0628aaa99c7091419948c99192278a29cc539144d1ba66718fab1a0611c47d34215842a3acc10b8ecc89130f740008293051e12222bac6e90ae9338e6718cff08de3402671c47308ea3e9233dc6730cf60a5a374cce30dd13a5618b89109b4336840738e6c9d173d647a48e911eba37247ab813723d539c66bd8f03033639aa65bc15b0be92ade05d80c1196d0d6e1ad8ab69c2f088470b4dd3826a374a71cc6930d32287271bcf4d1b6e38da70bc1f103ed2ade22a91ed156e129a700ce171ce206640cf8e009c2f39ec70b81ab1e0535fe22392610c9d333606e86fc992b079430f4c93999a32525d5cbab19253336666925b1c710fa61f48348930f261c6bf4e898dca36824c3c6e51d823b3466e89871d9d35e66bc93969d07110c2534ce388e611bc6714e4b9ad2066c7254e3f8602088c8eb4d9f839a1a3a30cc4a70d6218648cf91a0821b47640868e3e84b324a41118d9f11a6468412c86171fd6236a73fd2b9042e084c7834e2f809a0d240cd831b1ab5389616a82d903e10ba61c382e89b5716b49af4d4195862524545475f8ebe1b6a02ec05d0dca35026cdca35076e21e26cbc0e90381114e39984529aff1b947364d4b955a4d245954c4f83120ee40c749d38e161c8438f8994857f0afc4e94bab818e313a56cc67315b102f65d580bc9a873fec2b741d383a20b8c0e982989a6f1b940974d27a1321d9c14886309a4713441444d1b9c2e3b2c1278ee08a5b096488f412f8a5a04bc09d8e2e99cf1b9401c4c5b98961b946514add95ba34dc0ca81931a4521e64298d2710f2346c62d4cc9806e1742296cd2f0a5a3a247458e7f042e3572296cd2f1972064c6648d7f1c4a38bc67382130a59349e3728852930f084c4c349b3a462040c4d946d984d21b944b986d91b363a5469d8e828db3064c36c4ab59a96088c55a4d1b832a064c3728d2690f31b9443c485390a6350c0ca81931a35350e6a181a71c11353e71b8ed51d1d25366cb8ce490f338546a781a71cf11cf66d5873d10f22532746c63f00f539c675781931cd539a60ce81a11a3d399617f911e9cc73824766824f1d81396e70b81b31aa1395675481931ccd394e22f84550ba1365e6cb8e4784963aea71acea7033e37f2719c087015538c68508e2088b7129c011845b227538ae2d385d09c53091414880e08edf3ff43b7830a9c4319d4342849c9c3719d434284a483e30c240f8830482031c8438f81009c0f26dc184435181de0d426fdc06500c2161212dc309060a1c8412d4c59807e31626ecc43f20613706021803f1c2536ae39e8e009b474bb46e84c3b828a30ea6bccd79033e064c7484cef9b82129a2a8c2250aa1099610e876e84af095c132868e8cf319e48ab4cbd8ce651c2134ccbd19dd096612c82688e5308ac3944d9fa5f64bdc0ae4d4b915a4be45b7426b9c763d7c1908f3084b709ac12d4bb5976a367c6d182ef1b492f765ee8dfb1bb20bcc78d4d419c0e36aa02ecda100ba3b325eecdfb05e20bbc6dc49b197ba352c0dc89b11a81381e76e82f31d75365e6cb8daa9bff1ce49a34dfb9e26373c17b8f60931300844c44cc3805e00cc0168cc2997332e46fd4d71833a066c6b84c59808631626bfc429085a396a677ccef1afe04c46d1410da3b204347104cb9818e32e26fdccb90196030c6724cbf805e00c40168cbe9be706746f54dd180464e820e8c1d106520b8a6e2ce791dfe06ac70a4dc188862e126ddcdbb1ed2395418d8f3a9b7736ec71f83171c5536ee18c83211e6536de18c83211e6928de18c83211d8528d651b8a34931300940ae4101820226226d3c60927c536566ca8193033239a269bcd37033637ea6cbcec91dba39e43418eba9a2b068c68a47439a4e1d0c72a4d959d56067c6ff4d5d806603246ae4d2f807e34ba6c2c9fd1b89326673181931d492eae0638c9892ab03244aa4a35975628d469681b31bdd35f618b8e06817b02f464c4d799be6066471c4d5f832606740cf8ea08ab7031c2ad4cbd826a32f210ac21504323ad205ec0cb017922b645681f50c161c926aec42d108534ee10b82f318dd0ba6174815c9a5f010c0208e289a2f204c0ef4d118092087403d4d099a12386c17b8e3a976b2ed417882f31d6d342617882f31c39341e6d08d970326361267bced31d1a064c71a4cc999ba064c6644cf396fa1c5c8b34ce79c6611c471a4c6199ce31825c0c8b1170133c686c864284c309849fa4cef826e04d40968e0a977b2ef466e4ceb885a0fb22a8c0450aa1339e673819503263412673cd7f034e34224fec1c913f928de51a8a370342067468a4cd98886142a669c221060932e665c80c1019233c265cccdd018a3b4a649cc931a8602e466e4cb3997232cc6694cd199a2353a659c0c5017e32ca669cce50172) (ReplayFast.packedGroup 6 0x2742c087630afe0e1c1bc817902c607141228ce301d204344df817f1ff6100a0bfcdbb0dca38da086d4251f9a4d342568ea5080625e41e98ce71b7503a63be91ed094e32343da84ad00f619245bc8da72701038601b809d0ec61dcc1dc838707160de43be80e10f1e1464a1a938924323b0c13480e902da055465c81d102fe0ea455a82e31b4e071c9d781c9021a08546738ea4842b399c7b9824f1e85072602e8575147e1efc520410d83823a943be8ab50806369c9d78ce710121fcc403881b0b8e04346dc8dcf1b0a363a086c535021905fe3c791ed094e18649c083a9179d03f66728e471da503a61c58fd72786366a070c77d06f20ee401b809d0b021d8c2bf877302fe03a40b68215137e313490c80fd04d246540ae80e10652005c03d8223039103a62bf8763013a00dc1dc877d02fe0de4550838b070e06241528559243215742d186770cfe1a2462684d9137e46e47f6849d017a2fcc5ae8c1508d203a2152c37907160e1c1dc809d054a366a0bfc38702fe03d410a89bf18990a9601b85810afe062413491b9196a43641068223043e0ea4201835f054a353c3728e54854b0a9490a435f80ba0d7c76e8ec9063638521afc6e506be28e40a88e6c854b46e425491af0a760a9430885550c4735e43728d94854b0a940648cf68c2334bc23381c1100e2034434886d0c221b946ae84eb08523d4462384888c2332644a585c7091217565e6819317d5171e7b88f410636397219bc9d7066d168e3b4878d028a164e90486b5024108d63908234800b031400241538146054a036c3b700d910de21484368b2335bc9c9458f818a22722c5c1351701027e061809e8ab7053c4394515873a24d225cc137169109863768260896b1b1c28a4345842e0d12258c20f238104b60968c48892f10f446c445788ae51a222ec6cf0b15116e22e8496821700bc0854391872226e221bc0c5162d0d763c789c885d307a44e1421586f2323422d8ec3273e062204ec7630afe1b7c04e82151f9a4364174863702f23aca174c0a10e3e1c64302870b006e0e1c1bc838b115a0ba461287bf1656175452d42e98c0a38e401b9215078e0e643df82a39a96296a10ac50123e23aca04ec0370b0215fc36f836b013a3f3486c82a30ab215741ae80d30bde33641c38379071640d48cd821502f20ee4174824504460dec7478f4d03623d721bdc37b086e06c46ce8cd51d2e3a1412582f313f510de67e87d71e4a10ce12589fa86f73abc6f68f771a063d1c2d18f2c85d315fc06985810bde192471c8fcd233640d436f8cd908ce083426685530ab200dc86c8b2309ca485412282230c7e1e6c2ff86bf05d21b9c473837b06be16442ef8fc104562aba1bdce911b923d247978f4f1d2a3c2a174c77d242a1dcc15282970d1648348c282c506220ba41af85910b26177c3948aae86bf2c7c3df8b1c85d30d7c1748cd704963a1a1afcdbd04963312174c2e90496244467a42e994da3c5467684b90691085623384cd1f9a00dc86c8b23095214ec1e382e903124a447c08223042a1e6c2ff837b06be03a40cc80c71d150d7e5c98be706be2f921bdcc07172e30241afc53525b503a60cc8c2918ce2ecc074896686bb0a8c2ae8559013a15fc36f835f06ba18da1afc09d054615742ac8ec124320f1a1aec4551fc50a8e04e8fcd0ec616042bf86df070e0de415190c901a613342f784cb098e33643248eab0ae21c3438d851d01ea465412282e902f20ee433d84a485d30f1c0c4849505f90a8e2c0857f054603741dc824505290a8e04e837905461cf40b6877d0e7a05a47e687630b0215fc3b986df078e09a417483290aaa132412c81c886533b8c1af8e7085d32e345e9819b182107265d5873d05d2155c188832903920d745dc8d0083933b2c68d81c91d790d761f48d0086ab202c4b342a3806e02747e690d90dbe26fc27b82a3252205fc0b68add18c214d457d82a78f7e2be2151c57f1f9a1d8c2c0877d006e3aa403d8649137e0de436f8245054637449c08ad913fe33ba151c1891d8619fc3458298842b32c4608819917dd0276272857f0dbe140471691f123ce333404e858f0f1e1464a2f8ecf1fae053c0b4835d070e0e2c0aa877d0ab215542e9857306d6155c88f8bab08ce00dc3b983c704d208545de83a903a20e64171840303a6071c35e8e6305561a6437388e711ca213448a86111fe22aba10acc59075207441cc8269197e0b145d5846705c6074c0e38ad90dae0f7420182a3042a0a9c663835506363ac41258cda86ab3ad41258cde854f0a9c467948f10590a8e37086e3054634045dc855b06f60d54557903d15f50d565a78ae7157217fc3ad83550e52214446886250c46093c2588d2886f71efc7f8884315c62ccc1bd891c880710dc54242a38382202445b85c70f7e2abc5138b3515ca0d54151885110860dee201843286bb0d7425a409d9ff602721afc19f034634a2174c55701fa0ba204ec6df0a0238b42bf91f1199a17dc04e87090f2219fc345871b1d720e1c1c582990ec615fc1e383a906be062481a85711d3e3aaa1afcdd1259a0d7a04ec763013a1df4761409d8dbe3334716857f23e2479c1e385f70ec60de41c5818913120e1c0f7877d243203f40ae809d1fda39c204ec07d0dbe33341e392190bee15fc8f88e2d1756140423380370ee648546498fed1aca))) (q (q (ReplayFast.packedGroup 6 0x454c554428b851613dc4e8905285172cec3a98adf15522c6452b8af51672176c1648452842b1df460283990072071a0f0c77d06f20e2c1c385810afe00e4248848b02e205f42e583c70732071c32491410c3e4cbc2f781cd0036008403d84f704361df414c867f1daa17dc15241c79552295c5108949164d0246048828880730e3c01c417f850e09fc31841359f96174207ec519287100e65e280390c8623242bf80fc825f1a04339816d02e2128a08ccae50f7e2b8a081c27b050e1a3a07ec581133503a60d78d48809f1d1c2e84039807205c436f8039009e428438586750c0e35fc01b80e90ba205f41c3838b06f222641e380a1073203f2074c039030600e402790a10dbe4a3433a817d078e0e6408181190d0a1d1c223928d0e261c648f980e913a5046638986850e3e1c6433a8571030606143a38b0b13a5040e36f8039009e428438586750c0e35fc01b927b088e234c33e928d00f61c842ac818320be0bb41c58379014203f63028e390f7e0a8c512404f807205f401c817100720614027409d815e003c55e404f809e111c98b81451fbe00e407e8103023202741fa8fcb004602d46cd4119888e00e402786df0206196430a80fd262e0f1c03a8657028a1db4647878b0b9221e417f87fd20c20a2c338410381fa013c98b86df088e01d432b876d028a19647ef80390206027444c86430a321e743cf838d06f6187a081c6b1094207846cd40fd809e4c5c36f844700ea195c32c8fdf00721c0466c90d920c21ac424586430f3a0e341c4936c813b0e3c2e8409781a63362047c3cd084e1032027c03902e21df404780390ab2154c02785811992011c3b1878f271205fc8c2408f809e00e436f81c700720614027877d0b02111c36f808f10f20bfc022855500f6025c3c5879f0b9a0e0c1cb83950aae321c2fb833f15a2040a04bc2ff0aaa153c0478039030a060c027877d0b021d8c3b984470ba21e3c2f58ea5070e0e2c1bc83c706f638a4697809d012e03f40978cf6813b1df4223809d281503f6372894d12e634bc65f8cb904d20d7c36c83e11085027630a83a91365023e01c804f0efa1d8c0388879006e023a04bccbf04d2261c1e9408f8ba24e247e580b50042007c1c38379078e0ea4171405d90d21032027c03900ba16040b8804f0bde023c2ac83c705be4862047c05d0b02013c2f780fd0dbe111c32980390b96173c0b884830922046451a82a50aaa17dc3c686d32652236a027c03900ba122c36f844723e6060c661817109061244233877d0b02083411191e709520a5c2ac855d009e023c5fd8b9718122d846038bff018604dc10a408f9986023c09a813b1739023e047819917be2f945f380c70429023e5ba8c511852030412582aa809f15742ac809d011e013c04b408fa5ba023c04e42978dbe01748f384a9041a00e4245844723e6060c661817109221604134829717562b7410a82a50aaa10246a68e13034e39da204c4091a72066c6fe4409832a064c69242a58ab628bc41a819f1a290a5e8f3876301d2133426385710e360a5a0f0c4550121017607e877d0ec6111c01c86df0b96017432984090ab2157415281e10aba16047d79184881303f436f844700ba00e42e58171030a160443c82ff008a155403d833f190e17da19fc6530da6349a02ec0390b961df42c0876300ba15642ae82a503c2164c1e3405d843e088c01c8171030a060c233833f00ba0f4c3728e891c1233747368aab00110f4e4a68cf6867f00e40b8833f0baa1b945df819317bd0cfe01c87630b76060c1118a99043e18fc10685cb01fa1df42c08447007205c417f85550a9e060c134818519720e1c1bc83c7067e4e041e984a91a6e326410a835e87a73fdc5ac435f9d46064c72e433f8752369a17fc623093903f6324877d0b021d8c01c81710b9603f42ac855d054a0f1c90c81e10bde0b7e16f8c1517b606bc5bf42df85be2fcc0d18b7a85bf06540cc8b8e83c31a2433f84d91fda329c3728c5081fb00e42e585cf02e206140c186b10c921df42c08763088e03f4241848b0bde187c6618bab10a628d456e811905be078451742df8a9e17dc3d8878d06be0b7a0f0c2690c1a119c3be84470ab6359410c81e1070e0e2c74f41e198b238d421383cd096d046686c84f7119201ea07ec03902e221e401c81851972060c13485cb02e2119c3be853b07a61024235849d0a9e15542fb82df08ae370407e8cf71a0e36847048e6d19ba3b34768930b08521fac3fa88010fbe002419f811881fb32e430684670efa1b946728e791dba4c2c17f82190fd6017475d80fd102a078224ecd790dca3712204c3d3007205c43b186230b961ff217fc6b123b6073c17f838b265d0f4e01c8185088e16043248045190e01ea1bdc78f271222d488f435f916a14b2152c5590b461eda14bc2fd078d093e4068c9e842b010c20441c9975217420e3c5011f9633220bfd467139d02762a9855d07b63b5201cc6df007200040fd83dd013a38849468c5b02c721fc4df409d807207ec36f8443013a33c400083dd23e2386c280410d991a47b430c403980720e3c5e2864281d3132c71640e18a323f5a01cc6df0afe1d8c2c0809d006e03841e380e9008e15643db8387071605e40ba8163038a40b4122807b0c92088c08689bf24623a941bd8038821b09148f691f9052d03a607083c7006e) (ReplayFast.packedGroup 6 0x2d04360850f0eaa17f488842578bf216bc3c7947b0d9e095c1e4404f8b82013c54a83711421096605785c104b1114e3a68a251656252452d433b8bea0364043878f08f6207c948845309ca08e419d44f9a7163e4a272c81f01b202a428244cd95f60a9c57a44bb8a5e14c46878da90336363225bcdad0a6a3be2256ce5f033635da251ca5b0b8628f224ecaf9152a0dbc523425781ae095c719448d84be385a242c225130a22ca0d4ce7d03523862241cd591c46066c75f4329a62a0ca223dc4c90bf111de36e891e87af1d841eb446b94ee25e222bc1e92455114e4de85f906f7117c4de89a90b5a0dea227c0d91c65106e39987310e6a2922204d1670e2e43da1edc307244e1c8c0dd85b68533081414c42df85be26fa1e9c78914090e5e23d82d123321d94a3b43958b6e16cc22f85f8871b4c542c843898f7a02ba1bdc4c307b50d7e9088aae867f37ac7b782f31e4d0bfe179824b13dd0be6000847508de2dc216fc00107ba02a470d42ab81a61662151cdf51a62066c737429b82a22c7214bc2471cb6427a12cc63315f5091e123819d033635ca123ce57034234a211bcdf31b25085636784e283c3110c9b441c9887e3a0a027c5c115f1006e4d589cb07ce2642009c03703c215fc009929900021a1438f86050cea1d8c1b5801b13ba26ac25d89cb0ba61a6c1f389910e8e13d44d08963137607242e582368037004c027887f03c215fc94c85810ec6091c4df80010e3e1c6430286750c0e1824385838b070e0b043268c63115a165461c87410036309405b8041181e107447a84271939013e0f080130cfa1a1438f87210e3219d438585810ec615fc0c18171030a013c07e82150ab226549b485510de1091e3428675048e497420d42478cfa19d43788a23242d08de843887f02da017c2568e1b0a05013e0f0857f00264a6434286750b02174402784ff0b2907860f080130002181401c8af513a22c9c1f38ac7042b172c43f41e1802600e457a8b390e660dac58c85bf0c0a2c9c34d8799121e25d43028b2707160e1c5108a6514ad07262f582368027072415b8012839300e400985810afe27444cd41c79af60654757410d9f920af2034c735148d00d6a098a8a80370a6c2ca40139ff60de41c58387006e15cc00d80130c82281c03483c7073200d40e3810d148e284454a894915e104361bc838b070e0dac15581c9021a232a0e4c6a304560b7c2e18a5903da29520e3cacb14b628943528d4a806b0dac57d8b4104b20a8c01a8a0d021b296450e406982fa12b453140358a461a8c1158b3103da1c0c5208b6514c1004e1bc838b070e00dc01c836b00260a5c5548a5715ea2ce45108ac70e6a0b242e180348027006c1bc838b070e00dc01c836b052e2aa452b8af51672288439a82c90026478c58c85bf006b0e7c5984013807228843518af515521d8c1b58adf00262c642e5921b02da0e7c08681c680370de41c58387006e0dac272801b00d2078410a82f90c72072432089bf048e291c5088abd152a2bc4579822b0d8a00d2123c2ab048e27d450e8a1f14320b242fe89710ea6171448642478f0a1a8c1158b53121e243443b824705fe2c54592844d0bfe322a17fc03b07ce42cc5284247947a2b0c5608ac5059217f412342f989ca0de41c5838725e6190417c8a4714222af45678a9515e208ac364803485f30de41c5838706d60aac17c8a0f119628742e18969209225c217cc2df0b862d4c487887705f2290c4b48a5485f31ccc2e1896b00760e1453d42df947a2b0c16481d910663f84322838514dd0aae5458a39140600ec552421583c2006c034837907160e1c01b8215117218e40e48a25006e296c58e8acb15f22ab459982c90e76113428886a5045624ea10ac1e1003601a41c5803709f61904512878506f20e1c01b8ae314b62b2c57c8aad16561b2422586a507ce08ac2fe93bb1f89078600d806909ca0e2c01b821503924bcc3208afb16820a8c0f08a268547170c56641e1870e2bec1b58b53121e21dc0f08a41148a25a453041e187160e1c1bc8afb03c209665478a3b141200ec55941c983923f3210ac4e506f20e2c01b836b137e0964557864115f608545068a1b143a1a84226847712e108561c38afb006e26fc1b5822b16a6243c48388771fc20854164835902a22c7a10aca4114a629841f390b283c308ac351821503d901a61bc838b070e00dc01c836b0a0207247e689bf052e07845548b1914ae2bd45108ac70e6a0b2403487ad16610a5e01c8b3a803716042bf801b0d5613fc14b85190b961164899816d094a19048df8594852f24ac1bc838b06d60a5c15186410b2a272c4d089ab137624e434f8012854700dc32085951d52268c4f48945135e27144bf90830d92113c27c429792560e2c1b582590b2a251c57d89a5138e1a8c17c4259806e2d0210ac399078d078601b8b3880370de41c583870b021d8c2bf877d03c208541118469246639940f786b10c6a4e2400d80251dae01ec9bb86890d02121481080dd04b2062210ac1e106f20e2c1c385810afe00e410a81c502f20ee4666824508aa19ec25282970c9227442464297838e0a2e59d839f155108560f0877d06f20e2c1c380370b0215fc01c836b078e0e6410a81c70c9218d48a08b2f05161e3c28c8fcd1d9e44cc0ac85090ba6053c02f85b914fe2cec15e8919109a)) (q (ReplayFast.packedGroup 6 0x3114689400380e6000c32a870b0cea1ea4000841f0bea320c6578cad05be0cf490a852f06e22be2039c87f00070c8c00183a50785013e6748c3d197500d66ba8e5903363bd2001c003006a013c20f93fb06f5013e001804f1dde00d474e818b262a064c728404f806a062c001810d000600d40c680bd08ee013c0a98073242a0cf41b88b41163a2c3414d8515073e2a0c1d48ea080e716d42d993fb0fde0f6c23286c301563fac1eb8072817b000c01a80bd031a02a40c589bf021b4c5470040bd831a062c2da85b327f61484174903523720a9201ac10d006a000c05e8941232a0e34a2840bd821a043c119804f128200d40018dd11312514405e898d0222485419e8371161a2d0458e851515060e5c8cc91db133908ce0868035000608ca0a9ccf30792044432582c0821b043c01a814f000611dc0a9810d06be149c29c82c904560d64849891305b20ca45a08b1f22c216fc57d432989821efc5d142d997c61de422e8fd303cb18e412c410d821e11dc0018eef1f1e3e4401a814f1ba20b6490a8259067a08ac0868639099a14c40f28dde821b1e6c2118f8924fe0e7c086888e85b3043c23b8003190a3bbc7c78f9102a600d40f28ddf0a6215ac26641e581e24c548ca8d6e82a7043c23b8035029e000c0a9835f0a4e14e4164822b06b2424c48981e522c230720f2c035137d054e23b89bf1f21043e01a80031ba226240f2823301521ae4087819102a603c40154233937e250405ec0bd28a1079601a841f00062d344df8f911f5a12740f280bd28a237b407b85331cd63e9c2a293111f5102f60789195065100d60018259006a11ac1bd4035817a00d400188f904b24bb40ac89bd136e381c183816703ce0ecc97683fb0d76113c8c485010dd22b2c5058371151502f647c803500061334119837b08ee05644de80bd05b21ac48c442d9937a117c2d892ed05b20cec1a7c4fb069d0cee290872308be044c0b3807700ea129449b901a85b343141fc84f325b102f616c8aaf1682289c7728afb0e662b4c05e8a8485b311dc0a7833a8467096423b84cd1f223e3c777844f0a6204f46ef8167262a33ec72880c10382202c45191bd02663e2201ac003006a05541748390806b000c0a7803506f6117c2d8870d137a08cc24f82d907c62ec419d8ee5159a2cb47e18afa86770cec77685e5034a2c3454d8ae9149e1b2c55f433b8bca2c3448b8ae885b307942f282d9168107965868a9b06de293a01ac8f90946000c31d92ed137a08cc01a873f03ca0d6c46e93fe806b4bb41f183fb089e127401a833b1dc900d62808fa71f560efc01a433b893a0f2c19d850f1619128e00188f908d618ea24fc1e506b623749d4446b88be4d642d8444f9f0a13347c8852f1f1d0f8e054945d25a206421e5c49d0676128c5868b2b16722ab439d87550bfa1b0488843bfa8860dbca2543b3a6b251ba1bdd285161e178c572400380060c8e01b8cab04b702bc37a87c11641091e1238e5b1de5000e00185f484af289c500839d1405000e00182570646096c4d6818b072a4c5438a872b03164c5423b8e9b1dda064c72743238006127c12dc9ad0795000e4d682570bf2433c191858300063a9c1df83b30dba05640aa816707c62df412d82d506f50efe12b83230b0626b42fc90cf00063a9c47c8159077e064408883c90b5e1e3c15a844f051211ac35d444f933616bc1f9843b04ed0efe9cd83c88007277c25484771f1a3bb47278f7d26f604f413e84d3050a0a446528f8b1f0e3d2c79c81c108621514108800310190c8e86785f902b216b447c89ad04ae0c8c23b80bd1f1a13341df81671bba1b741f185331f050efe0aa8191262a0efc08943238f1e115c26687650b8102f623b8f8d06463bb409e83111eca02f467c80c10382202c83c83490426085c79c821b1e3d02f67768167089e46bc9cd8ddd017a3e2c6b68f4b005e10c401e82191f7d127e156847a890b1dfc39f923088f70ea41e240b1816229e21adc6b31929095e12b835b0be90f2e753935907290d6e1ca935904b1095e12b85f4867b2a7c55685bf1529095e12b878f0b5e0cf447c84cd06b60ece1e18191022217e41e4828507e60ad4242435b878617040f483c90efe040c1309226867b095c65b90cf0ba60cf41e1819101e2044c2fc83b300ea01dc2d7878f0dba0f24142827f02060d6c35884c324090efe2fc807500ee0ea41df833304f2082480d913c86b7127c1ad433d88ee23e426684ff09462c345568b4116721cec287875505921b041cf833c8677127427284a285b32abc1b78a5c84af095c2fa425b96fa419c71242578676059c04381550bf212a412b825b08f613342e0919116fa419c18281f11c0e160c16a860d07960b64492861d235e02f425d84b7095a14d4644846f10b111ee12d833b04ae17e42d78167196e11ec23b84cd09f61b741f1450594b629743df8a5688ef141423b837318c90f8e3c78087093646244d483e30b0e12241df450594b628e41b889f488f746bc23d84cd09f64c4413b447b893a128c2728477944a0db4556425b8bf216bc3c7816708ee1b7412d44778152095c2d7878f02ce11ec23b44ff899a170c7528ac688ef133423b84fb8e8a14bc2988dd688ef17e423b923089cb170c1b78a8a88f702a412b8cb7093a128c39d85d30bf216bc3c784770f2e2ce45868b2b155a) (q (ReplayFast.packedGroup 6 0x4302860707be193c21d86df0c9a190c0858c0b16be18c43258004821700041ee800700362b2447a8b6682031c8418592830215028e0008033000e210a00dc01b0c960704406886d09e2184200dc0010066016c421888b09e2302a008c685014600041ee867502020044252801a80230044080867522d6028c022804702c2421c7548bed17a2069c5c54101814619f4343872d020107d61b88b30820319d438581010f4604043438721002205941b382c1014625fc0bd833b02ee00041ee830916ee46a45cd895112ca249c1b88a80814707d41318655002228b40a582bf01ba110c03d8675118a1a1c39083f304460c1c137847704c607d40088a2d02960afc1f980dd088601ec10f822300020f7433a88c50e822e140b9816104922e6c106877318aa028c5d0424998fe312c6318c39184a2ebc5f682490d0507d600882bf145a052c1f9801102ee098c3058721061218140bd91a903ea2e6c32a8a2d02960afc06e86750e161e8c3a086fd0d32436423b86750e161e8c3058605235207d46218c1b08662daa15fc011145a002c17f887f04c61954516800107ba388433a88c500221a1c3908605057e0c1c13783c107320cf40b9847d05f228f46a08a0a88fb1a1c33a826f0e420c1c33e86f118fe318c62d8c250d5e0bbc4fc433d8d0e19d41378721060e19f4378800107ba38845cd89bf18fe312c62d8c25049227e217fc2630caa0044516800b058300440bb817b0c161a1c33a82730c0a1c8418481f505821c2c3d1847685831c8418491a9067600041ee8c431742306c5b58a8105fe3152131ca2d002600440f0c447112104060be8010814714d46374011867a078439086050c161f5400880a3060e45cc19d847c81470044516801926ee0cf48da801103c21fe2008c33d0faa28b4223860f03c2028c8da801102020524160410180020f74710826281471c841848307029228a2008c33d0e161f5430781e10cea1e8c516800107ba1a14293925d0942004490b8145014605bc0804527867a46d40f08a2d0a4e0524131cb9b04c5149e19e8a2d088e0b04307447d8002006e302801a826b04d445c433d83c20f2215fc67d0c0a19d430386f10c45098e0008605148e48e451e41e1945a004c0f08149088e16120f0c26303c228b415f87d51c610afe0f08a2d002637ec33a916b04c6097443f89bf16b60afa131c33d145a004c131867e867b28b40f0867f0886004c6fd8585028a0cf400083dd1c3605b423e8100867b28b400981e11bf619d48b5816303c2312c5168013181e0004303860923ba32742138043000e1dcc0198c63027642ac18889d51872454418d8bd0857f17ec6078c63175e309429380071b2d07860c18a2d0c56004c33e833d21e205c434c81e1289a454415f41e183c2132c950433d945a18ac0098699006e06140b8844300020f74342871f0b0a1a2c0a285f12872174488d8be3067a304a2f8c1e10996172c2f846998c0a181c03c87948c5719fc315860e8d171c4c38c85851bf605144e9467f945a111c33e86750de249ec00985848c87190c14089d88ce7084c1088c3e821730345ca8bd90c62254c0854667a40212e232cc00717f2030c5af4653855a11da2dac5b50001192e5fa820f17ed04f6601813d18f1186630c88d71819190e021803d170d18f6000842d085e3282319cbad257518c600083dd1635188e11187948c3f088c1834619827e04f45fe4611986e083c61145eb80ca017c28545e380ca018c18f45db8ee2115c2b090268bab1dac81345cf918629fa2e6c84510620aa22e4c78f201d0a8e15185c91a8a069c70545c9832a064c68e45c79db60c6c763415782ae3b622dccdf7033634ca2dac427085e326a2d6cd671c8a069c74c435fa8460d7a2d1c3a91d4d167613688bb04e5166680b841c8b27073482281f68b170a3c33845879116199a2c0c0130efd15c63bb857c8a7326142ad426b8a7209ac722831b1e6d15b646489d08ad726149ab455b8ec64d642b6454f952602ba29cc26b06320c5c713452d9b6e358c72045278a4e04ec6e945279dc204dc6d745239b0e36fc1908dcc8a2b37b45e38fac8a03092c0ee44fb8b1622c427d44ff805e00c46d944fb9dbe04dc09d8dac89e716042bf807a89cb00fc01e8d1e899b18f474644c1808200f46ad44bb9afa382a25bcbb71b6a0bbc6e6449f893e3d8a0f7c22303dd12b641080ae894710c42be449f9bb60bcc78e41f38d7207ca24ed23304461ac46cf444f889e2522235c21b06651196022804b0429117620387a6889f0e64551429984720a62211ca89217a2d3a1f1c8a30af90f6e22586972099019e0338aa887af246c48c93a30b890f2e2328463167e00aa1dfc03704b509d6164827480d31ccc03443b38eba0b2c47743978da24c721c8c7bf15510e365c88f6686bf116496341a99ede396418d8f3e817b06a405e8ef486b7043473981b71bdd0cf65f8819317a90cde17d8336867700041ee8c268653269c2db40ff81fe36aa191c02f005a3302037c07700de142218ac91f04622b5216cc43d2061093612687e90b390a6e0428203005506a605e81a884670b6c8b441a1888209120a9c2d10611043e08781970629043e75081a11a7d02f605e8d5f1c0606946fc410d835606c470740219786097c01084bc817b065c0c98e58815706540c98d1e80e7) (ReplayFast.packedGroup 6 0x7a45088a4b12b1043e08781e506d9043e1da8005148e1e341d5878106fe4c5408741e583f22bec5e281f915f6513411e81e5000a291c14a831d06e20b54508431d83f22beca268a7315d2045c1cd823d075a391211ec005070e291a0fcc1f9000a291c4d58387056e298c1e441f98f5607943c9825883cb2be4002918f148d0016002836d000a2bec0fc8ae90bca0e7c11e82590c822bc40f28af3057a0d0c1a08aed063a28420f2c00503ca08f61d8823d15e50ec61a183b115d908f6002834d047907e6002834d03f22bcc1df8af507be2be411ec0370d5208f475343df83f22bcc1df8af5000a1e4c0f243bf800a0a9a0fcc00503f20db61538af483f30d0c576800515f61d4c310839f063a28449149093122624844af8acf1f9a16ec8b081f8863b1b443c786ad072e0afc1fb82df08be0ea418e4343800a2bec3a986c5069a21541b7836d15f228443c580370b460fda002cbc5000a2bd4a268a7315d20e6c0028af5289a29cc08b82d5142248a4427883b1ff60f7c05742d58f1a0d0a0fcc3b115f100167fd800515a20e6c5394005815e1cbc16487891fee2f148748ad10e921d9c5748a7315e617fc35f82d50c4a46940fc8acf0d9a17b45088aed06da0012153cafb0dbe0efc15342f98ec60be2116c0af229a1b7c4ac4007800e08b21a1c3ad07ed0a5609480f9083908f615b874f07523ebc9038209047a11b414a42d591a2240446a883d119a1cbc1a183df0a7a23b20f1c2d503c50cd65eb8c1503262fca087c38702a5042e3878334817b02f4087810a883b104c18442498d5a0922203cf9d1f2e14cc6f543f7872e0afc86490a883c7078c18343df8ea22012129c1510e660b241b7879904a6241c337945285fb189c15e429385260bf21eed02f208d0f5e06990f2800300042e443cd8002162a1bfc0010bb50dd6000859286cf000424e435b80022fa219ec00123110cee000845682070004081432980024c1218fc0011a450c360008ba685fb000417e430b8002226a12ac00104a903d600080f48607000433842ab80020aaa17fc001168d0be6000938885db00048c242df80024b2a16cc00122790afe0008e748537000496e428980020a2214cc001241109be000920e84bb0004906424d8002155a124c001202908de000868e846b0004392422d87ae3fc20fdc0230052118c48241b988be47820d8c3751285060e168833882fb1d6422e407380e64e42048c00101a20242085c0bd02160d6c6af8df882f308dc6d8410f834a0d6a074c0e9021e06c40d281b91a59043e074810f1cfa06b46a940e982f205f40748e7282fb06640d18d3482f3043c77a41758e1e25da0b1c04505350436194890882170664086410185963fca061c6ad0469028e36b82988143120416c409d8e7608b200dc7390c25004639c87e2800f19942cd4005873624f2000c01b0022001443f809d000e00041ee837e802300140fd809d000a21fc003801100020f7439086050c1626fc16f8e1b0b2e05e4497825c813b0284003800500020f7404e8e211c3605cc0b0817902c502760028ca9000e004400086050c0e193c36f809d02ea057c0b98bed16e6020406180a31945030e0028c7f0022181c302864f0dbe1f543288c4b041a030c12640a3885e040204ec00519522ebc09c810b16e6004430386050c9e1b7c0008005195210bc051809c8217004430386050c9e001c0b081790216058e00280110faa194444482230491042e00381790cfa19d415f86f0814711c465187d50ca22224625820d0186028a080c471018a4c3444284f0800f00442f1800680bb01743e940a3800a30e40208c4b000200cc5814007800e02860088100800f0014008800107ba181430386090c9e02842338e2109fa1de43ea8889083a186413780af001e2bcc56780a3079a18bc203800710c63032051cc9b0eee3172050c005002207ec0578163000a32a43bb8c62800b001400dc0110bc5001633a870b000a060c3d182ed000a05dc002818302150016002801b0145001633a870b02fa1e8c0be87210d0e19d417c82730c1618142cb830d00220014389867d0f660bfc05042f982f6028a0bec17d014719d438582f90f46028a17fcb9b015e1ef452d42f9871e028e05182ed800a0044389867d0f660b02051c00501460bb400886050c0e207c32742ed800a028c33e87130f66028400887210c0a194417683c707320de41c5838f05f21ef422942f9802202ba051c67d0cea1c2c37880a30f460e3c051c0110cfa1c4c3d9863a800b028c3ea800485830adc31d4005814600140bb801b82fa0afa002c6750e1600143d180a3000a1954008867d0e4218143038af70c9e2b8436f931d0c9a10ec15f88030c860604183847700350afe008872116ee0c2412ecb9b0959006e6018007003500160c280a304ba060c0088af7000909be3398c2b043230b2051c0a302ee09bc1e4410b80221814303864f103e042a137c1830145098e2659306827b111c98f40a38022028c080c44712620c7a051c0a30cea004433e87210c0a181c32786f10ca20c241118b9b002212b2051c0110cfa181433a86070c9e1bc4181818502e205f432c80110c0e181432786330cfa19d437886510446083444485b513b2028c080401b8c7a00041ee8a81027a006a085c0110cfa181433a860707ed0016319863d0022))))) (q (q (q (ReplayFast.packedGroup 6 0x15f445388df0f89006e1f3869300761f0c52c92ad00361fac2a083e281372bec04d8acc820b1eec8b0409b8a22297439c85fd0f0e11341f385bd0d3a255c93290e316ca204445f88c7086222ac449938712ba04e4040810513c2026c45285d90019026e062802d10da1fb4277809b095e12ac3ec83cf04521f3a09cc5110b7a0f9c4ae81390a6d001e2ef800688cb115480d823688c31c1c9a04449888a4c7220cc771067502ce20c80b2880b05141744017802e11f20f9c01703e50a9e00b82a683f7005c0fd43f3802e13321d7c01709e5043600b810c8007005c001435f802e381a1aec01712f10c4e00b8c7485f7005c53142eb802e2792174c01712dd035600b80d48017005c00542d3802e16520ddc01703750ac600b89da8537005c4964271802e0d72124c01705d1060e00b89bc80f7005c4d64065802e26a2031c01707e5018600b905280bf005c4cd404b802e264a024c017131900ae00b802a808f005c03d401d803a28dc2e3401d8976383a00cc6cf08be138a00bc019002e0a6c3d58047136a26ec2eb801d12da01244bf85f5022e0e841d28e58809300744b68017136a0a6c00c89bb0bae018c1168405139a00dc4ee839d05960af448d8045a57a001200cc01912da00761d482fa8033012c14d8017136a1794031822d080a273400e801902b625fc1cf82bd123221340a78037049201240228101044e1b74594404b8536005c4da85e500c6007400c814f045a00dc202815b12fe0e7c124805f00ca0ac4284401d80be019422f84590a05006614d8017136a1794031822d080a273401b89dd000a37ec2878733003200744b69179058e0b144ad8b7d02ee4d642db401d845a00dc4ee8733002e26d4287829b0bca018c20289cd0d8a17fc3aa83af030625fc888895a8033001414d8017136a1794031822d080a273401b89dd009201140238a3507320af448d92bd058a00644b6876506710066031822d080a27340028017136a00dc4ee829b0bca0af448d92bd058a0b2c175897e802f09c400b829b0f561e4c00c84c50a9d006600b829b0f261eac2b6800513763aa42888b3d0032246482a8fbd20ea112423289a080330a6c3d580630f26153c20289cd0d8a018402f804700ca3fc415e896d0732338a00bc04b0ae6006400b831305361eac031805f003a01942a7800505a617a424e85a70a060584320835e85a7174c2fb89bb0a96264482e86411395012e189829b0f56012c023865d0a9e1d8c3bf42718626277200bc01700330a6c3d583130ad9005e00b8481029e174c14d87ab00c60c4c2a784050032056c4bf8b4d073e09264ee89cd127209c415e401985361eac031801709ea17da00bc06308c2017c0328503097e17ac2408017003217a40ae824906f21e44189829b0f5638ac4cb847f03d20b4c12691750a9d120624e848105361eac030804b008e01942c6865d0942434c2a744a1808a011c18982988903120424ec06300be01942f4921b0a05120614d8037008a011c3d582990bee152c2b6438f8a0e1444002431380c6416c189838f20fe17aa202c05f00ca18e420286d50a11118602f80650a061b3c2f54405809601248bd42b184620ac4368840483071d940c1429b845a3fec4f1406380c620ac034856c80c720ac2a4806300ca3fec32b41838092011c0c142958b860012146c6b1233d08562fb90610be9081628c878f0ec62dba0c6c18d1246064206fc38716c502ce0598b01028a4c5c36a9061043e02cc580814520d21df406f85ef1d820a5206fc4d90d120bb2059c44720c2087c3b686d527e2081498b807b0c72004c06f80b309b5037e06f84f70c6e0f22102c5530a3a41843b686d527e2085426c820508c10856708851d0e3641843b686d527e2120437586ef051a08540518460851b0a3414d44818e36418436a93c71712115435884e3051a08da23ec1e9136e08d222ec73b2031115e30d823488a7104c0c741f3a24e517421e80a923ce49c448181f28867031c5e4441d99a235c43a140078e7614443ab82c7000d0a5614a855f22a10fde07b914287bf18745bc835a877f0b5c18443b5886204fc3ee43b182924c5420980ef206a40a42a9833a8757132c15543838ec61dfc7dd9356862b09b465e867906290dfe222824486db11cc275888702110d5e8e793328687130c82043258d6e34aa18ec5c320b10b5620d8798854f111c833807a853317444df873c852b0a6462b423d80022622116c0af03f3003c00241e5a0860ca2087ca8d0c464662061c5c30d421ccc164836f0b8a23aa034c005001e005601b80ae800b079457d8005152a005457c8383006e44a4057870f0f823ab200ac005152a08ec034801514e501a63c981e515f6043c5238005152a08ec4d583a1074a0de4891908b06c2053c57685df00d20dcc5088b4d137e17443df8f9f15ea030c2fb406983ca2bec57685df000a2a5408783a5074201a43df8f7f17762bd42fb947b157907960028a951ff608ec1bc865b045a2bd2087c005225a2a52002c1e515ea0a9c0878a731ff602bc3a8839b05961e240fc822b178a3fdc8748ae90ece174c08b8af3000a17b457681510a2e23dc7b5884f1072225c8af83250eea41da002c5d315d208ac0878a7303ca2bd40028a470f122b3c2f991a506ae233455e884d21ba442c57c41f99ff602bc0f28005148e) (ReplayFast.packedGroup 6 0x10460c8c2f039646c202ec05100ba31dc0388c0107ee10f462b8413004e125c1fa848b031d01c602e8c7700a206fc9668c570826009c24b818680bb10f40298c4101de02ec60080710142314c02e808d09aa31c2046c0c7008610ac5e4405d80a6310421e80bb00e2028462982191802031c0778b5701822e0c0468c710086017429f83ab190102360608b8301760144209808d08d903065b48053188210f405d80710142314c10c8c0100a2104c06380ef007a09bc094853b00ba31c41e8917f05b9017630085ff08560172050c02f005a2e7c5b4814101b2011a03ac21918a501c603a807100a2028205dc43d00a2050c16180dd0143104c6298b9f0bfe17f4111837f183203ec6174055834230ba029c0bb00a630040a1806280a702ec629805100a60d445cf805518ee101461d820d04422f8410f8c1880ab02ec028805306a22e7c02a8c7d0a62001202ac48b0539014e05d8c5300aa014c63b4055828a018a029c0bb0a76014c006806302360152006c0ef0019015605d805116ae10ac6388c3507a232048ea81a301420a245c140538ae602ec064853b01de229c44f88a3103221a4405805300aa0702029cb9f037e02ec30085ff0662103402980c118e2077c5b483d118be3062064c14100c502ee62980bb024a0c2c29d8c0118e631dc21880c9066331dc60080ef001a228c1aa430b817630041858b83066203dc0ca8be086630144094430b80a202ec600828518d204a407b819717c109be04c9326824b02ec600805116ae051421f855117060c2c092826f0b110c2e2ac82dd8346320210fc83f03bd03ee17984868177036c0a1806080a302ec617805118ee0c4430185ff18a6084c0ff881d10be03ec5cf821f18da0abe21780ea843f314c05d8c2f04260c4430185ff03fe207440980fb173e077c60c815308821874044802907f1077e30185fd05e6077a07dcc530622180c2ff80bb185e084c0ff881b100e20744c0814101f631b4220821f1802057c0b98be116d200b41578225044631044f98c18855f0c4430185ff017630bc10981ff104601040288c77008e0b0c05b83b518e5087e0778c9f0382310405b8061844a01820b1c44116c60f7c111861d0eca4c6a07dc3110c0617fc05d8c2f03fe207442f881b0082014463b80ef0c0217f4019842f0fa60fb42978c7d02ee060460080c116d103ae30085fd0a660fb205dcc5306620cb41888b570c0617f4075833b06620cb45ab870d01f60c2c05d8c4101d6087c629805118ee0c4407780430856058c63980cb055e31b41ea91db16c6306481a8031173e0bcc934416380a231dc215804301de11141618c01018e0abc63693a907aa476c233848f1832212c5b440fb81763104075821f18a6014463b831101de18042ff853b0ac631c4021842b081a21bc434884720220b9481a8b9f005e2cdc2498c0118e6111416140bb8176047c08e806318e603ec2b1851b18e20b7405f80c51706058c5b440fb817603ac6298331065a0c445ab86030bfa106407d8234817703ac6298331065a0c445ab86030bfa02ec19dc235067603ee30d903518322e7c17981df102621041a240bb86620cb45ab870d01f602ec16e830b98e210ec1ec40bb86622d5c05d8c7301920c2c60040bb843e11141618c0101760a045c142dd80a231dc215804301d6314c0778b570c0617f41578c6d04aa2d8c60c903500622e7c3ed82f31a2d0abe0288c770856010c18880ef0c0217fc2fe80332586016c422887110ae10341f685770a660d1c5cf82e5206903ae1168c5308ae1c34198877f00a305141d8805101d630bc6298153042e086460c8c41088e0914157821a81d701441098c5280a30b7407583110c0617fc24e8c2f03fe206c40e804107622e7c017860125be2f8407387cb01022da496f8c01173e00bc0a280ef26e6009c0c591ab18da014463980c9085a1f4a16ec0eb0622180c2ff849d185e07fc41288710762180429d85590aba32046389309081e31cc25484b3170646e41eb818681d70c4430185ff093a30bc0ff882510e22d5c30080eb0a7615642ae8c8118e24c24207844718e612a425982ab170503ae18886030bfe127461781ff103a1fcc02083b1173e00bc0a28b570c0203ac5f080e70f96020c0408b8316d205ec9b98c7d0902009c16e853518da10fc9d78589091246ca24ec32d0662127460084a116ae1294386830a894b2d5c12e856e89430cb42a9814516ae097498b449d828a0cbc634849d032e299c5f0449d8ab20694640445796ae084c10b8c2f18320cb41988456890303bc8e643ef828a18042fe83ed07de33ac26f842508ce31cc63880dd0c6e157416991e887632d5c1d840ef81de300409d8c5281df03bc629813702622e7c2098bc081df03bc63b813f18a503be0778bc10262314a23fc17316d111f60af8be081df04ac5ab80ef24a240a42a9833b18a640d409b8b9e81df03bc5cf813718a5113626e85b70d02117c96985f887c700dc8c185b3083e26fc7cf43cfa6ea3de2129c53123b104166ab82f31a19003e52e800f15f601a45a08a270b7e0412007cb4d001d08a62df825282731f3c959409b85920dbc419400f801e2b3200dc5d92475003e57d92650bb2297404d8afb001e1e1c288895724ca16f45b28739089a2044062843121c622fc4559387118e224c4ae81390036)) (q (ReplayFast.packedGroup 6 0x34639803300822f0437c86630de61bfc0ce819f18d20a1462080530dca08b400280830ee614dc407888d11be24543d787c68107010c60080ef193d014e02d8053008630040208bc1033a31a41428c41001a31dc0198c6d033e3204460808316d231cc0778473011a2e7c0789377193e07a40068c7702922d5c4048981013e3064180835b049a33fa046c04318022da46398473006631b40208bc101de015c40489810fe6163c04f80090486306417284688107014c02d80431802003463b803318da01045e08b57019a06740cf91b918d2320424483cd1c661acca05405b80822f04021808f1801014e5f0804300a63002021c03318da003463b843f18e601045e0803f01de180c300814b00862f84076805b16d200b406280810f961f243f380831706033c023820d0fb610a498591bb18e1020e02081a7178100be0208bc1007e03bc30180ed005e180409c8083170604243f8886900fa17fc0d58c81289e4cac02ec4a9081e31c202dc03318da003463b817b18fa10fc021805b1bb2502c895926f0b6e26fa02dc03318da003463b817b18fa10fc06a8043029617fc24d88910b1a0384462863f0f35010e0198c6d001a31dc21f80430a762242021c16518fa010c0198c6d001a31dc21f804117822d5c64081b5036e2e0c6349345051e1b74499933d07a24b62021c03318da003463b843f18e618042ff889102c215545b48c71018a11cc2148437081a2e0c434934511064c0a006c0411782016c600800d01ca03b423e8b9e801b016c60080b718e610c40208bc1007e180c300808d00ba2f840218b83001a227c3e4807f0141010e639805b1802023402e8be100862e7c0778161268a2da425480bb02ca31f205dc0c5086214c41b6405d80862e7c05b843100ba325c63e405d886201045e0803f01de180c3008c530ae2227c02e87c8808702dc21880ef0086227c2b88c52816f00bc016847f173d023602d8c0118e601045e0808d1706069c5f0816518fa03bc0af8b9f0a620d5c050c16116d102360208bc10a860234640405b98e610c40208bc101422e7c02d819f1901016e0208bc1005e016c0cd8b83011a03bc13340a198e610c40208bc10326066c0ce8be1170631a40b5828518fa31040b38b69005a11cc2c3805a811b00cc6368041178214ec2a292c518e1014630085ff0a8a1032019c6010bfa01440198c77085e0abc1f58b9f017600cc63b85fd0c02014421783ed0a5e31f41578b9f02ee01c60448c008067014430085fd00662e7c0468c7308860284600814b01ba01c41f583ed08ce14d431b858d0b0a31f492a8165026901c60468c7308860284600814b01ba011c1068033173e109c0388c71103a13844098c5303be3062050c08d011231ca046c033173e014430085fd085a33ac1f5853508e231f45b4817b180201045e0819302de2f82019c14900a200cc30085fd088e02341f58467016e31cc0318c4118a602fc60080dd014218da05fc041178200fc0778432816f17f43008051011a02dc1f540bb98e602de238846f16d2060463e40a185a61632046c1490c0617f402c842d084e31cc638806318820224600807101ba2074270881318320774125847e811301045e081930336067c5f08b8304fa3202028c03300822f04432885d104601446008089084a0164217842d084e31dc6398c71011a2e7c04580d3011f066c5c1408d80822f0401f86030c0203943e4819b00fa11b45c1408b80822f0430185ff029209146298421185d02260288c0110ae00cc02dc041178200fc077819b033a2e0c63482851882031c02d8211052230ba029c04103262f02028c85d006601440298c770a66010c5cf405390ca208c0388857006601045e0803f01de014c05b80db00b601d603a8c4080a7014c639814b10ca208c038885d10d200cc0208bc10c0217fc0448c7125fe023c2058c810a7612a46a185f88113215c0208bc1007e03bc21c8401041a016c05f80cb17061544620405382962194411885d10d201045e085ff01ba110c448853b011e31c4122805280e301045e085ff085e10b42138c7718e631c40a580dd06fe014e2708c2f18a612c460c405190ae1fec0208bc100a247645cf405190ba00cc021c041178200fc301860102e6057c5b48be1010203b43e4404180a201042098b9e8083014402983f717c2039c0208c6d01de17fc8be853b008621ac0478c710aba31dc29991ef055d010e028805307ee2f84073804118da00cc301860110be0abc63b855d07de31c429a804318fa1f2c02ec08102f62da2029cc0100a2014c63b92cd0c522f840cc8c8080a701442098b9f008231b4077842f0a6603ac42f885711421fec2bc808b0a76160c5f0404180a2104c0298c4100ba450c0208817003e00940138b9f18a60d7c10c81df01123062020c05100ba450c00f8025004e01045f08413173e1fdc629835f0112482c60c405d80a631040778c01049e017463980510c02218403891510c5214ec2ae8c81261231c2038c05108262e7c600802f00a631040778c7700e231c40468c5280e301746398c77086221b402080510826014c62080710a76410425488fc80e331dc5cf8be1192e31f49888499030d01060288413173e00bc0298c4100ba31cc06580ef07ee4b342c18c0118a631dc29d82190862003445388a510321e843f081df18e2) (ReplayFast.packedGroup 6 0x29fa00ac1e900160ef4017805114fe015400a88c280ab002c01b805b0805014617d822c80672a0c1c48a84805f00bc0f483bd077617540a9921d0f4a0b02017c3bd1282070c0f480db07760484928815305a21e9457f8ad1056e00bc31d40158f4a0052017c3af23190056669802e801700cc00a8147077a0eec0af800b22ba0d8c0798112801701a41dd80150622104c00583bd00a2194c135405180160eec00a815f0622104c1de82ad050211dc4ef85ac801700540a3817302be05dc18889df04b2018c00580db07764d648ba8061089a129c1f14033806607a402d822c80670eec00a81770622104c0af8b5100660ef4135926b0ca500ce1dd9099077a49ac1888015082609947fe82b7055a3fec140830708ee16b41cd8067155900be7fa839303e1005601783bd0776005411d8365056e2a5c31d81651fb500be03e83bb077a005401b83110066498c0d8805506c60d845758279097a09ac0218165005e1e5c52d403387ee014200ac05500660c441de80db07760acc15681c303f20054057807108ee31ac7af805d22fa450c176853b075e009c071873f1ef64c4c1e7807480bb00cc1de83bb1ebe04dc1358e4500ba03940218f170cce041a040cb350f7e2cca03acd3b0af63c5c2128221008d01c61de800b0811016e00589ec80ab015418883bd077601c403a805b1c7501d608a81b304d60a046b0407186220ef41dd80710612250c38b86db13bd01c602a8033074201c417b82ad06220ef40408ff5112a01d48be90a31a120c840d98f0505023552040c2ad056e0ef4040863b152e11da040c2ad077a3fec534912900fb002c0ba407187420ef452e839b152e28e202ac033077a0154178807103622a5c1d08a5c80e30ef4019805505e201c47fb871706120e6c51c40718622277a02ac311077a015402dc3f722fa41b403a4055877a00cc09b831906220eec135804d0502016c68f805d1c3a085c02a8161199627c442284b90eee002c7264055835a37da019c3bb062201541fb83bd228603e41b1917d00ea0eec6e6807d1b86084c03883bd1332015418880af07760fdc1de914301f20d8c012917d0a7600cc6e68071174a050c17680811bce04fc49f80631bca128c45480432669020601b80db075e0ae423b407d862201540a180db0776087403e8dcd00e202bc8a1802507e6082a03ec31100aa0fdc1de83bb04f20d948be8075978a277a02ac05500ea002c6c8407586220eec029807d00e901562b983110776014c02d805d00ea0ef402a8279073601f46c38d8107ca0bbc0ba8361147101f618c81b30502342a03ac21d077a036c1dd8dcd1b1604c402d805d008636d410b807106962124454800b1bce04cc0e189851bc501c63bb800b1bcd0176156821a80b708741de83bb060a1dbc15b82ad1fd64264a2386350c7501566e58dd506323622029c52300a6370c18d8d8a80a70c6418b8d82805f14b4017405186c60b848a14043896e08ba020c707021500ce20983bf228500c651387bf144900be79e852d1cae0c6c7b6402d8ec61602014c01322e9008e98a8413083240d2006c5c3144900260068029173e002463b8031011230040118c7d0a6200b45b48161005e2f82016c00918ee00a45cf802318fa14c4006808918020374018804117820394016803f01de180c30085ff04a604e43f8807d00fe21a45c1846d00ba02d2011c00d006631b421e80891802122c06e85030952002463b803100822f040148b9f01ca00b401f86030c0217fc0bd8b69004631c4207886b0f9602040b28be0804700342618043190100260118009170600cc636800d087a2d5c1554023801a00245c180d3004631c40208bc1006631b421e86030c0217fc25484cb1902151c207886f1046067c0db8c0118d2052c148804703fa30ba004c02318e200245b48041178200a45cf80e5005a00340198c6d007e180c30085ff00fe1f443e5882310d60144254840f0816022408b8059180207fc0a580dd00a901460068041178200b40148b9f01ca00245b4803f0c02180c03f87cd0fd602246008c9125e5008e0208bc1001a00cc63683d125d63204011803318da0f4400692eb1902010c0208bc103560f5c5f0404380822f0400684c7004706d45c14009806631b40068497004600340198c6d243e090c0148b9f00822f045ab81db1832010c40b87f700120bcc629404380522e7c30191f718a500a60198c6d001a10f430185fd00520524021805116d2123c06c8053008e3064970824303ba471c045405180520524006805100c63102028c043005205240198c6d001a10f430185fd00a2011c0458223103a3064409850080a3003406e8070808700a40a4800d041a0ba403a402998ee010c0148b68808701045e0817302ce010c600402980b63064041803318da01045e08b570c0617fc629808d23b6187401483d507a238fc509893f18e208d40b1842b00a218b44378c2f10461082046c03318da009c8ed4083806631b45ab8c530432084c6208c2f23b6009c12a405b805a00340198c6d00822f0401f86030c0217fc629805b180203740a3815f03422f8461780ed01024f94258405b81120032018c53b001a00cc63680411782150c2a28c81068631c2016c03318da00340188c19005a2da4247809280a7036421e814903d6011a021c19317c1003602d80431802))) (q (q (ReplayFast.packedGroup 6 0x297205bc0b7076e002c8568379010102de05b82b70359024618f8090816f02dc00e80130ba60edc00582a106d6034405790ad017608ac1cf907310a2424c414892104a20af408a80690c6a05da08ac1150c6a0482068c0b70716042205bc3b7001602dc3df90ad0716288205bc22b073e007400985d3076e002c150836b0f7e02bc856838703be41cc42890931052248412882bd016d02ee1c381de816f2cbc029c635164d014695e8aa6806b02bc0fc80ba803f1d944cf923520860fca00ecffb0459004e87482b7003e004c1db800b006a02f41c5838702d205c40ef801d0502086c0318d6500e601444d882f3025e068c0cf8d18803b002c1db8013003e00d41bc80bd02e2368c1c381df02d20e2c199802f13be007402981a9016e068c0cf82f3083e348470f821f00c900d6091812714ce03e40748c1704b5007e00f8145056e0edc005825b017a0524009838b06f20e1c0b880350dba034420f845f030650e4119872302360a048038fe2823705c40c1823907160edc0ea821f053d03460ef817901a20ccc4ef81a9005d0346140821b1aca0bcc24140358016007c0a283b7017a05c41c3837907160adc0a48077002649c41bd90f5006a01444ef846b025d024e55780818722050a00fc2b7003e096a02dc143028e0e740b1401f82ea4d640058013003e016c2c181690299016e00583b7215a463439f923524f1007e00583b7215a03a405e8141182e002c1db80bd01d2004c0948025003e422415688f1248a277c20f8387097a0832009c3b70016065c040801301a202f40a0811d0236088c8568763005a23cc1c1817526ae40bc39f800500b6105c203809313bd034600583b7010203a40688223044a010a009c0130459020615b83b70016096c0098080832f08b428c83b7001642b4009802d28de065a117c7bf14b904be00583b7070e0de411780e902da120c03980351aca013c20e82f308e628e451e839f025e1ee452e422f80160edc1c3837921d242b4140820d0666277a111c2b704b5087e1c390a321ea185c19e413d83c2004c09e42118e4e02ba106c33f03bd06e620f81b906f5082e1d6825a822b2cbc15e811483e707f40f9414b82960ee41534203822e07fe58787bf027d07f637b847508de333a0eec68d12f906761c382b705f60f220aec695117a01aa08fc1dd04ed03ce2238174815737c470281951a31025652680ab0b710206040817100a9020604090bb206a2a342094081800a02541c18080812b01540028a71230603cc2a6816d06f2277c8c6870f26ae0f1c8b480f702ba047404a8063275903ce0028a710ec603cc28a84350c8e48f2079d18303560bac7e6811f13bd020604080f2832f1cfc0f4870f0e1a1c1c1bc800b076e0e2c8c19233090a00140cb943928ce1a3422f8463211203a40b8816900ca03cc0ea820313bd065e00281130356016c78185151f3e067481a8169032e380a02dc41f1fda016c2b38411213907e65138b2d089e2aba0e3c065226506be0e38e7b1aa206bc78141c79a7a071a060c50f0eaa179406040ef85a21d94077833880bb17f402e411f82b214640c193d30b61009e013801f023e0cda0f9ce6712f639820f8cacd052a051a04fcb07013d07ae0a482e8834b046456f40bb94ba1ef40b04081834a02ea034c069010100c60348030802b01a400a402f80d200ba0efc0690a0907760348e5283b701a414c41cb80d2108a019c069006506fe034944a836f01a43a6411980d204620dac069080506ce0348e2a836301a413041ad80d225820d5c069137d069e03490c0834301a45a1419980d22c8a0c9c0691465063e03489fa82ef01a4595417380d22ce20b2c0691639058e0348a8282c301a452d415380d22cca0a3c0691681050e0348aac827f01a4586413980d22b2a09ac06915c504ce0348b10824b01a4589412180d22d1208ac06916a9044e03485d0821701a450b410980d22892083c06914bd03ee0348b35155e2d045878b2d14ba1d6403840f381e603ec7ca85311bc103ee299852f1bd103ce27c8f9a81e31e3c28f8da681df4c540a940ed80d22d04075c0690bca2c32006c0690019039e0bb815f0b6d0396034847681bb076439c883681b7003c53040d994ca29ea06ac5f906f63bfa065c1450195033e38b8308819b17341a5405d8a1e1cdc02e4093847e024c1b4401b8f0e006a065d1510eca0ca2064ca67262a062205dc0bb17323be42988da8818b0e2c0f940c18e76444205fc39f02a209d2045c08b08a502ee5cc852f0a6a36b205bce3d1db6067c7b740b380964e6a00dc2cb0736145c335801b0a2e40aa04fc169013d028630f8046813f05ac0014093848200aa047c2db28d9023611882730cee0c52045c3f708260642039d391188a34140cf8072811310c499f4083873a0bf203ec5c314b207d450e407585f60e12038c5fd0e6a0b243c4850f10b6026a033c37900a901763c483b280b702cc92540558782002c1e14051852e28d2021c3af0ad500de76c8e0d06363b1200ac1871c560642005c2b70016005401b8ad100d2173a01bcffb002b005400583bd01b60eec12d803700fa070c282802f00aa46cc8b48d11206a01440214055802a096c1dd807d2366036c01b81c31a225184150828b00aa297455782ad0062209c3238b2c80ab1efc1cf8aac80a3191c187402f8806) (ReplayFast.packedGroup 6 0x16ec0248aa9045a1d7c0268a2116760384040803300b2295c597894900a5016611680590ebe2cea02cc1730b7e2c642e18ac70ea61b141cf814f02e6013451088e1212624840de805792be2c248f18ade809b0e2c02a404982b60432021c755059219b201ec1d900e100de2bf8312804b0ea41c582ad22020232000c2b7075a096c156800103d20edc00583a507520a14012830500da43dc20480cf016e185c0f3871d0e460b5c08181bb009224a40ed4025800204441d48413004a0eb4017828505660ad412d83b70016017c4c284470ab6000c0488117023e17e41bd8325034900961d6825b0566018c0378b8900ee09ec14382ad00020edc01281eb00da43dc31a871d08c900968b391770e221192010c7bf163d0056108814680030adc10580d1056e1dcc1db800b004200041918187050a005407b80370a76009476c8da519c2351c09b803d017209fc76282130086315c1ee8eeb20c249cc0448ee8808703441db800b006e009476c801500020adc1d6802103be2ed413f8ec5042633840c382851a8e02e401e8da5026e0c8c3b9831107460474195804d206500de01083b7001600040c3801501ee0a140c880d1056e0eb42c1812326e60e8c3b2832f00ee410c39f81df24f200dc2e5841f042a262449f838c806f06cc08991f5090a16ac0028c2103720dec20a8376804b09fc15b83ad001600841db800103be1d8c0c3801501a200940d1803706220f7431a82ad02fe428c2b2838c806f0adc1d6800b00420edc00081df002a061c068805700b215cc021803680b3002c1d682b700420edc000801500ae077c29d80d1030e0a1455b877309f6018c02c8bdd023600da02cc01500420edc0058001030e411c19583a30a7603441428ab70ee6010c4fb804d809a10940254057823a00ba021c2210ec600540058021076e00040c8818701a20eb482383a30656013415d83af008631ec2d380ba809b428c25e8205131100de24f92e30719009601083b7001600040c3828501a2005455b8323056e1dcc6868d611ab604dc109802506220fa2012c4c10a7603dc3b98c57208e0f746b5807720c249c499f84311ad1005601083b7001600040c382850322034415b8773075a09a40ab85910b4e17dc2fa84a90a7609fc00a906108ce40bc0318cb3004a392c02b880b101a41e443684eb00b238ba012cda519c2351c706803726621ffc096400181a20edc0059035004a40d406883b700160a142c8804d00c2088415683a5050e09ec25e89890f1e16bc00083750361013600580d1076e40d41428157042e13940438021056e1dcc1d6807f156e04ec0e088f510160254026407f801603441db9035050a055c10b816b26f6021c01082b70ee60eb46708d471c1a04c403f87eb012b41e41a48117012101fe03f80b925ea027c7734087a06a008406882b70ee60edc0058763004a0a149d9815702560524817935915621dfc31a8a871f760ab4851887d00c2021c70685131d89021e10b84e5156e210c4b3804d100e066c40d89fd1ab5018675b8d5703363872012c2850129008606883b700160a140108167206a0252010c025056e0eb40ef828501ae03441db800b00c2088412f84bd039a008424683af074a0a1c1d486b122a2025411e859080c30a141db800b176a021c03080e301660bcc68681951b3102ce6ab81951d01021e5da815707020bcc684819b1aad01860b78087076e002c96692e325be23cc0a280f7074615fc059946f28a1009615b83ad03be0a1406b80d10ee60edc005822501e6018403b812b028200945da849f020a05bc00181150a764a445ee8955023710c44fb4105831647cc082402582820adc1db825f097a12341d480250c6a40bc0944105976a2f7424f89550862038c082803d032a23d474040e3874e3a4a030c00b076e0eb406880d7050a089407982b703be1dcc031804700c210943238115030213ec24684ff176a2f744aa805710121fcc24f89f70a76049c091832f01c61304421811b1e1a083c798411b91ea39fc6d94115800a40d41a740f3812a059c0b7814d0a72000a068c2ad074a0392065c07b02b6133c15840bb931217d449f8561046902de0a28c571866009425e409183fe2c2200fc01f00a90206014805480670e7c1d08033008201d40338a6a80671eac0198045815e51840db40418f5600bca308080806b1244149401f878e004e1b5800b076e004c00e80b706f200d404890ad01a201144ef87650082087415a82ad003e09e414180cb017628d48b4846102e203cc1868247203607c205dc32d155e077c1648789028e2cec0188b35000a1a541148b1f022a0c745668459046e1ac405d4115921e24344ba845d14ca2c3c1028b2c819748740f4802901962a32022c01d016e0de4557801d00160edc04890ad070e077c1c580b705420dac1648147167600c4115922910a2213c4148251165a18d439f8b35005a01145874091803a088a01ac01d002600d404880d1044500d61c3838b06f202dc00e800b022a096c3538034822b19dc1c3838b06f202dc00e8013076e002c1b5828100820454016873f0175045625a90ad005e277c0ef85f9099604540a38b3b155e00c4587873503ea045c05d86b10c2a2b348d781fc822b17d447d8acd000a051c557908d161d01063b28041066600b40f240d18e1200b461840bb83f2)) (q (ReplayFast.packedGroup 6 0x38c01f81e121aa00ac0fd87ef275e00248d78097019216ec0f090d5007e1fbc9fe80330026350c6bc86e5001a0352015c1e1003e00cc1c390d5007e08b43c78d430bf2134426b877b0efa03d401585bb0b964ff4006c1e1003e0e64019838706f243546a18031019e024c11581ed001a0012015c78f072a313c39185210a3e02148d7802b05220a3c088403f9fca01e40f092df02b200fc05a845f0dba4354019801f070e05b40b8828f05220ea416c804904c6134c6a1809f051a1854004811503e50126a1c81830e46075430b9232807f078402b81e1003e0ea46a1815b03c200cc0b881550026007c01f836b21aa4ddc96f814f045a1e3c3bd877d04ba03c428680ff00ca359403980a30062033c04981b500d20b9c17a91370f1250ea01fc1d303a24be417186dd0bf203da00cc01900660de41b590d51a8615bc2b9841f075200fc31a81b503fe024c018811500d21d74115908f0106213c5779180807f006486a803f08aa00cc1c3807903ee350c20f80e30dba14942c28149019e04546c98e4305e6388a01fcd43083e3f94004940b014a02840898e330dd100662b7877301a201fc040844721aa00cc7fd838700f216140fb812b0292006420f85f5022606ac7818ded1eba3cb47bb80c705e6033200cc0330ade01ec22f803f2872147c03791c90032012405d403f800a15bc07180d100660de401f838706d64354030856f00fe002405c82950d4201bc22385850292020403d8399235e313c07f825d058a0142030c56f01c60344019837900ea00fc1c3806100fe002405c829500f61cf40aa80ff03a6097201fc08100fe502c223803306f216140a4838721aa01e40fb84ed02560dac00487730366061403e82a318c22b744298bab019a086417982a9015620bc01f87f50fbe0f848ec407d8b4a16ec037808100fe002403d8399051e0c0c348825d058a0014028c0b908361e6452c807d121a014454e40e3a2a207841d4801e8193040c0a280c88173078400f800d83c200341bc8032801b00042b781e10ae602e403a801d000e01fc04080ed21aa00cc004836b00de038c0f8800d0286058c041815281c7058c07681430342072c0c980e30266042c041812481c71e24287915b0e961cec08340b9875202e2065c38701dd02e66a181471a8607fc36085730a1e27ac0b140178b52056400b40b7839222440c640a58356044c07181af262a4f0a04ec45f0bd203f2048c73f231a0154324864700020c4a004c01d00122b32031c0630716025405c809101964a1a004c067001204e4043c7bf00ea0e22004ca8b0272045c07987bf014a28f45378abb016e282c1c58abb073a04e439a836f00120b3448c911c801304e41b78009016e282c3ab8735131e262c3c2911d123a246c4ba88ef000a14ac043809c816f04e41b78e492126248488e40a582721ef40578117151604e43df8a3d14de0dbc0408ac3012a282c72481d91fc2026c002409581a20184052838b012a02da08bc1390f7e001c1c44115840606d2058c0b1163d04461b381d480cf0e94033410f8f7e0422086c37907320152082c1a7028d035e31a80d6820715d4374819f03e503de11c81d503ba4b5a079ca8b0592167a066c219019903566ca80d481c7044c0d58e0080db0df4734806c81a7465c1369475145501b69298e0c809301b41494035888a034c01a804881c3051c52e8a2716da2cb206cc5192902493206bc0d9140103168f186df0189024e36f8092800f067400340d1856e001a03ac075000d006600c8006819f1b7c0ef40cb8892001a02cc6df00b102ee2ee800681730e5c00340b7903e001a059c6df037d029698c8006812f1b7c04b40a18dbe336204fc6df11b5025617d8006812323fc003408d85be001a044c2bf000d021e852800681031904003407f9256001a03dc0a5000d01de36f818e80df18e4003406d8dd6001a031c6d1000d0186367800680931b7c285402980520122013c771004d01661ee8582806700cc02a4057870e00cc029404d827a007a003c007000901260198080806f1d8c39f80550efe19240008036806700041e4402f82a208a41b782c90cc2197c1ac909b26dd001e1168ffb1676001c554802f02e61ccc0198a5706de012453f896b064e2884584804d0002001c55482c9073a00bc0b9836f0e661d5c4c1851116320b3448c896b14420e2ca0b8ac7223a1b2c9da8ade8093001c554803314ae0b2401781730e6601041c58a21073e07d2020c3a900a900ce1168053070e00041e481c503860fcc0198a7f05a2043c32380a0806708b41c3805300020f240e181c507e62cbc3a98941000e2aa401781730e6625ac2748a211632078c14d80430296078428c80e6800f00bc1a6887b167601040198b19000e44b452b403386f2032a017c01d006605cc2df8b190b862b1c22c85bb045a0004017838707920714021814b03c2057c0704043870e4d640738408805f05cc2e18ac7005e2d34510402f82e61e5c52b85bb0b7e2c6403d8aa9167600cc1cc85c3158e1ccc3c192292126248402480431612478c56f911d075200ba024c5bb02e616fc58c807b15522cec2e18ac70df6143c02b403382e616fc58c85c3158e11642dd822d0e661e0c0248aa90f2e1d7c59d804d144200cc584850f00a6010c52b4053870e0152019c1730b7e2c642e18ac708b2) (q (ReplayFast.packedGroup 6 0x17f40a3813f02c21b040604001803a006400a860d045a001400b82ff00ea000400d85bb0b9600241f380e1073e033c00c80230f7e0112011c0151292042200dc01705fe00641a6800101ca08b400287630a320ea4013808f079616dc00d801308a1006e3b183a9011e146401383cb0b6e01947e6878f00360f1415a90f5056601b41d7811d00460d3c02f83f11381006e3b183a9011e146401383cb0b6e3f340e181c5268a039c10083af008e11041a74001845a005c17f87630a320e2c00083a9004a009c047829b0b6d00061168005002e000400d838b00ea00a4a3980328053007408c401b802a172c00483e70b760e2c03a806b10ea219c5a581d704da05ec23d40018716000402a4017802a001401a801710a225d45a690e30011005e01c8035071608b428c8019002a183400b85cb2266517489380a9029e431421e808b0202238c025822720d5005e00e803500320d344ef822d0a3200543068009003600dc00b8ae5009a00a452e404d803a07c40a38005002a00241f38737045a0dbc0ae8062802f00740a3822d0ec6001400c878f1f963f3422d814f002e1b2c52e4037800a005400483e7045a00e401a876300321e3c3ab8037009a0be40f48161009e04d422f82071f9617a4044815301b237fc1ff84e6809f005400483e70716257c48e897510ee2d2c156806303ae504423c404d845a00a400e8019069a00d401c8015045a00dc3ab800500120f9c1c589df00c60ab402681350166257c2f3844b11022474056887701a6026423c404d9f963f340aa816f25f209b201bc037045900e600e8163150a00d41168b4d006f1efc0314035803a00641a689df002a00dc01a8a311292280201ac01d003200141a689df006a00dc02280e5002a00e422c8a590011011600e801514ba289c0ec802b245100e600e801905960d3401b80e5006a277c00a80050e6e17f401c822b22162b4c5e590930b7614ac29489211f9a037488e8a4280731d5c00c82cb069a039400a869b000a1cdc28c89f5007216ec2e582cd03da002448c86690d964fbc9a940398a3200647e685b7141e053c947895e806f00a41164035845a058c01a80298a321d8c0dd80530052459c0e280e7029500d600e8109028e001400c834d002a03940b08e4903b20d04428911d12ea04d45a591e30011006611680670031006ea0583fb07fa431482b8704803300740a18aaf0f7e007401a801914d6006c00a8aaf01a201fc0468a9114060d0488e4035806a002400d8143002a001401d8063140500d600e80928037007451c8093000d006600c801d0089006600e9461155e050c3df8074802b005400d822d00ea1efc00e801b045a2cb439f801900e900b600e80b1153d006e1168015005a00dc04087bf003a2a1452e8735009a2c3c3ae8035163e019c00d8aae806b007452e80390d660204027800900ce00d2027cb4d0071013601c8081009a031402680390d660204033801d0012297401acaaf03e200741b787350d2a1e644878231006a0b6443b809907b62b92026c01d14ba00e45a6801d163e002454280050c6a2cd42ff875b0186014201cc067003a01a452e8a2706e6015c1638735009a1d8c040873f0f062abc03781f52452213c02780f1003a16ec7e68519040a1e3c5138a5d0ec61cfc00281f10c6a191c358921b08b2071c59a859900b2073c32490fb0e0a238c023852b01ea00e402f80a71b8d013e00e804f163d01be00e89de80d31efc0404057803a06d4040404d803a02040da80810f7e0132028c067155d013600e8a27003a2c3c52e82c70f0618d459a8067155e01344ef9228809b213c22e8004806f0074016801508362cb453d8757006e01340288069162a015c50e8095071e2b6a02bc01d165a015c00a4069803a2cb400a8061143a015e4b5806715490146026805100ae2874030c08d00c5015e0168a5514f6013400a8057052a002202bc01d006e019c00a8b2d154a01441b785bb01a201fc0378adb164a168404187e51609014600a8b15009f16fc002404d803a2cb43df8014805b007400a8007005a1efc5964037803a2cb4086839d154900b61c3804c802b05dc0168387006e0054026c033038607141ae4015803a44b400a4037870e0244116403587162bf2016c01d006a08b4016816302c2051c3c280670286016c01b8119223a247448c884d2452043c1c58b4d00121a5c225863502a605f40264037803a00b4033805b028600d4116814702c61d5c3608161009e0424072922910aa424c0b289210f5e03ac04e8036809f00740338143045a05840a386b3071608c416c8165017e013601b813e805b08b401a873f003302448c6802d0031012602a804d231900d601a803f80ea08b201ac01d0102019c00a402b9fc2026a00fc05d109d006600c937301f24b7c8a8822d0056078400f83c7182e03a200fc0190752454200cc22d03c200cc1c3802b001a350c00f80bd054a000400c8d7917c646e4372877b0efa0cd407a8189006a035200fc1e100660e1c1bc90d5005600346a1816902da262400f800100322f8c01f8c93009e359403981ef0906092c1798076807f3f948794019805600340f08018805700346a185f4801b07846a18fe5007e0034019801f002600ac2fc80e310f2110c26480a104e216142e584950292313a015c1e1007e003407182a4801b) (ReplayFast.packedGroup 5 0x30002019c0a1400180ce007400280010b7e0054004822d000e003c03a80030bfa28e453582cf0eae1714457890d2106458454880951405002600e800300ce024a000c0010006019c54f4003803a000400a800300122c7c0b287310016003450c81ab12d50036005800100060c441a68009005a02bc031801d00020024010816480170074000800902ca000c58f8757169a286432287bf2126034403f892112be2b5a004c005003a144400a873700060b2c188834d000206642fe8009028e016c3ab88ef109e22bc082815111d1002600e8511002a1cdc00185bf12162b4c5138b4d24ce0022001c01d000a1704001800b036a001a005c01d002a000c0b1869b000a000453c85bf0a222a142e0860d14620dbc16a890f121a25d41e9916f0ea6002453e8b4d01ad000e002800b003a003400880150b8201d430692670f7e002400180da801b0074000800c80230074000802f001b021c58f400b803a00142e08075002a1cdc00085fd028e059436085110bbe002c0b091110ea6054c1d492350091002e000816502a200542e0860d01be075c4a780090007037c1d48b4d23c9000600e801500320004005800d0022000c0b18a8514ea1d5401e80048007007400a800d002207640008019000a000c587813f00561912001c01d000a0054006801103b200641158003069a0b9407287390bfa1d7428780711796051a008c01d000600641a6800d05ca039400580010212289c5008257142a1efc06880110bc2283c03f8009211a0012008c0030002285400580191402005448d805d0009003600e822d00060034003801300221efc5134013803a08b40068007000a002c0008019002a051c09f81630d82017448d89e680230074116800d000e002c0da801d003208b40068007002a001400082cb002201740ff401186e208ac42783530732014a006c01d000a002c0018001003200545188a5d149e05844fa801f0c89002e01f822d000600543068001001a010400980050022001400b800b00361efc00e800300320d340728015059220cc7f080010c1a289c02280fb007644dc1cc86d70012053c33d82708023007400a860d0002000c0068019002e002c0ff80310f7e143c00882091669006e00e8003002a0764018400d81963fac06f4003a1aa00041c580030036003411689410492010a001c003003701841164003802a001439b8002801700741174003803a00041c5801b0b961ae4a2e80a9016e000c005859c80370024002801d000200643c480150bfa07fc067850f0592006c0a387550ad1006e1b78a58802f00740008019002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32936 : (runProg 6 (evenMask 217) (s32936,get4 s32936 0) p32936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [48, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [46] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h92 h96 h106 h112 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32936 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 Z948 87),(R (R Z5095 u48 48) u112 112),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1770,Z6309,Z1770,Z1770⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7184,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3686,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1161 87),(R (R Z5491 u48 48) u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1951,Z6557,Z1951,Z1951⟩,⟨(R u117 Z2744 117),Z7310,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z436,Z3862,Z436,Z436⟩,⟨Z1322,(R (R Z5789 u48 48) u112 112),Z1322,Z1322⟩,⟨(R Z2077 u112 112),Z6871,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2927 57),Z7479,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4398,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1534 78),Z6054,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2278,Z7039,Z2278,Z2278⟩,⟨Z3105,Z7743,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z5174 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1816,Z6372,Z1816,Z1816⟩,⟨Z2613,Z7209,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z262 78),Z3726,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1182,Z5564,Z1182,Z1182⟩,⟨Z1973,Z6654,Z1973,Z1973⟩,⟨(R u53 Z2761 53),Z7367,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3886,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1358,Z5827,Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z6908,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),Z7528,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4528 u48 48) u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1572 15),Z6130,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2320,Z7070,Z2320,Z2320⟩,⟨(R Z3205 u128 128),Z7799,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3582,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),Z5362,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6453,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2703 116),(R Z7244 u92 92),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u4 Z345 4),Z3776,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1226 96),(R (R Z5680 u48 48) u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2007,Z6738,Z2007,Z2007⟩,⟨(R u53 Z2808 53),Z7411,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4174,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1397,(R (R Z5852 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2195,Z6932,Z2195,Z2195⟩,⟨(R u121 Z2976 121),Z7606,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4634,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z6193,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨Z2356,Z7097,Z2356,Z2356⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3635,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1115,Z5407,Z1115,Z1115⟩,⟨(R u117 Z1913 117),(R Z6514 u92 92),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z7268,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z384,Z3809,Z384,Z384⟩,⟨(R u121 Z1280 121),(R (R Z5735 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2028,Z6783,Z2028,Z2028⟩,⟨(R u64 Z2868 64),(R Z7440 u92 92),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4298,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1495,Z5972,Z1495,Z1495⟩,⟨Z2228,(R Z6982 u92 92),Z2228,Z2228⟩,⟨(R u121 Z3027 121),(R Z7691 u92 92),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z890,(R (R Z4671 u48 48) u112 112),Z890,Z890⟩,⟨Z1723,Z6253,Z1723,Z1723⟩,⟨Z2418,Z7137,Z2418,Z2418⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z961 87),Z5114,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1787,Z6324,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7190,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3692,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1165 87),Z5508,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1957,Z6578,Z1957,Z1957⟩,⟨(R u117 Z2749 117),(R Z7332 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3874,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1337 u92 92),(R (R Z5798 u48 48) u112 112),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2081 u112 112),Z6886,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2931 121),Z7508,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4482,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1539 96),Z6078,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2292 u106 106),Z7043,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7751,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),Z5179,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1825 4),Z6392,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2645 116),Z7220,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u78 Z274 78),Z3732,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5568 u48 48) u112 112),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z1977,Z6674,Z1977,Z1977⟩,⟨(R u117 Z2781 117),Z7384,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4130,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1378,(R (R Z5840 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2141,Z6913,Z2141,Z2141⟩,⟨(R u57 Z2947 57),Z7549,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R (R Z4562 u48 48) u106 106) u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z6140,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2328,Z7074,Z2328,Z2328⟩,⟨Z3209,Z7827,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3587,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,(R Z5376 u106 106),Z1087,Z1087⟩,⟨Z1871,Z6470,Z1871,Z1871⟩,⟨(R u116 Z2707 116),Z7250,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u4 Z352 4),Z3783,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R (R Z5690 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2011,Z6752,Z2011,Z2011⟩,⟨(R u53 Z2820 53),Z7417,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4188,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1419 u32 32),Z5862,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2210,Z6937,Z2210,Z2210⟩,⟨Z2999,(R Z7640 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4650 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z6202,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2382,Z7115,Z2382,Z2382⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3642,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1120,Z5417,Z1120,Z1120⟩,⟨Z1929,Z6533,Z1929,Z1929⟩,⟨(R u53 Z2729 53),Z7280,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3830,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1293,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1293,Z1293⟩,⟨(R Z2051 u48 48),Z6790,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u116 Z2891 116),Z7447,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u78 Z684 78),Z4338,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1499,Z5989,Z1499,Z1499⟩,⟨Z2237,Z6995,Z2237,Z2237⟩,⟨(R u121 Z3037 121),(R Z7699 u92 92),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z901,Z4688,Z901,Z901⟩,⟨Z1734,Z6270,Z1734,Z1734⟩,⟨Z2438,Z7141,Z2438,Z2438⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5150 u48 48) u106 106) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1796,Z6336,Z1796,Z1796⟩,⟨(R Z2582 u52 52),Z7194,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u65 Z214 65),Z3712,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1172 87),(R (R Z5535 u48 48) u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1964,Z6606,Z1964,Z1964⟩,⟨Z2753,Z7340,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z478 78),Z3878,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1341,Z5809,Z1341,Z1341⟩,⟨(R u57 Z2089 57),Z6895,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2935 121),(R Z7514 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4488 u48 48) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u78 Z1543 78),Z6101,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2297,Z7048,Z2297,Z2297⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7763,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3548,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5320 u48 48) u112 112),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1836 4),Z6410,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z7228,Z2665,Z2665⟩⟩,⟨⟨(R Z304 u23 23),Z3738,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u87 Z1212 87),Z5573,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1990,Z6692,Z1990,Z1990⟩,⟨(R u117 Z2785 117),Z7398,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4150 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1387,(R (R Z5844 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2149,(R Z6921 u92 92),Z2149,Z2149⟩,⟨(R u57 Z2951 57),(R Z7578 u92 92),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4586 u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1592,Z6156,Z1592,Z1592⟩,⟨Z2342,Z7079,Z2342,Z2342⟩,Z3257⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3594,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,(R (R Z5390 u48 48) u112 112),Z1098,Z1098⟩,⟨(R u53 Z1888 53),Z6484,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u116 Z2714 116),Z7254,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u68 Z366 68),Z3789,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1265 121),(R Z5713 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2018,Z6760,Z2018,Z2018⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7427,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u15 Z615 15),Z4268,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1453,Z5869,Z1453,Z1453⟩,⟨Z2217,Z6942,Z2217,Z2217⟩,⟨(R u57 Z3003 57),Z7660,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4660 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z6218,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7123 u92 92),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3325⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3651,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,(R (R Z5457 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1937,Z6541,Z1937,Z1937⟩,⟨(R u53 Z2736 53),Z7297,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3839,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1300,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1300,Z1300⟩,⟨(R Z2056 u48 48),Z6823,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2909 u128 128),Z7455,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z688 78),Z4362,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1509,Z6006,Z1509,Z1509⟩,⟨Z2241,Z7003,Z2241,Z2241⟩,⟨(R u121 Z3041 121),(R Z7706 u92 92),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z913,(R Z5078 u106 106),Z913,Z913⟩,⟨Z1739,Z6282,Z1739,Z1739⟩,⟨(R Z2448 u112 112),Z7174,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R (R Z5165 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,Z6361,Z1808,Z1808⟩,⟨(R u116 Z2600 116),Z7199,(R u116 Z2600 116),(R u116 Z2600 116)⟩⟩,⟨⟨Z228,Z3719,Z228,Z228⟩,⟨(R u87 Z1178 87),(R Z5550 u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1968,Z6618,Z1968,Z1968⟩,⟨(R u53 Z2757 53),Z7353,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z517,Z3882,Z517,Z517⟩,⟨Z1347,(R (R Z5819 u48 48) u112 112),Z1347,Z1347⟩,⟨(R u121 Z2121 121),Z6903,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),Z7523,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4512,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1553,Z6114,Z1553,Z1553⟩,⟨Z2310,Z7058,Z2310,Z2310⟩,⟨Z3183,Z7782,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3574,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5333 u48 48) u112 112),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1853 68),Z6434,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2697 116),Z7235,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u4 Z335 4),Z3746,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),Z5586,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2002,Z6725,Z2002,Z2002⟩,⟨(R u117 Z2789 117),Z7402,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4164 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1391 u92 92),(R (R Z5848 u48 48) u112 112),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2161,Z6925,Z2161,Z2161⟩,⟨(R u57 Z2955 57),Z7593,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4622 u48 48) u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1635 96),Z6174,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2347,Z7089,Z2347,Z2347⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3620,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1107,(R (R Z5400 u48 48) u112 112),Z1107,Z1107⟩,⟨(R u117 Z1905 117),(R Z6497 u92 92),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2718 116),Z7262,(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨(R u68 Z373 68),Z3803,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1274 121),Z5730,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2024,Z6779,Z2024,Z2024⟩,⟨(R u117 Z2846 117),(R Z7434 u92 92),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4287 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1472,Z5923,Z1472,Z1472⟩,⟨Z2222,Z6956,Z2222,Z2222⟩,⟨(R u57 Z3013 57),Z7670,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z882,(R (R Z4664 u48 48) u112 112),Z882,Z882⟩,⟨(R u65 Z1700 65),Z6234,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2414 15),Z7131,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3677,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1156 87),(R (R Z5481 u48 48) u112 112),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1947,Z6550,Z1947,Z1947⟩,⟨(R u117 Z2740 117),Z7301,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3858,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,(R (R (R Z5772 u48 48) u106 106) u112 112),Z1310,Z1310⟩,⟨Z2062,Z6844,Z2062,Z2062⟩,⟨(R u57 Z2920 57),Z7463,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4393 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6038,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2264 u48 48),Z7012,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3076 u52 52),Z7733,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z917,Z5084,Z917,Z917⟩,⟨(R Z1762 u106 106),Z6302,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2452 u79 79) u112 112),Z7179,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3465,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 Z954 87),(R (R Z5108 u48 48) u112 112),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1771,Z6310,Z1771,Z1771⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7185,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3689,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1162 87),(R (R Z5492 u48 48) u112 112),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1952,Z6558,Z1952,Z1952⟩,⟨(R u117 Z2745 117),Z7314,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z440,Z3866,Z440,Z440⟩,⟨Z1334,Z5794,Z1334,Z1334⟩,⟨(R Z2078 u112 112),Z6878,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2928 57),Z7483,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4400,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1536 78),Z6061,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2289 u106 106) u112 112),Z7040,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7744,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5175 u48 48) u112 112),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1817,Z6378,Z1817,Z1817⟩,⟨(R Z2634 u52 52),Z7212,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u78 Z263 78),Z3727,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1195,Z5565,Z1195,Z1195⟩,⟨Z1974,Z6658,Z1974,Z1974⟩,⟨(R u53 Z2762 53),Z7371,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3891,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1363,Z5837,Z1363,Z1363⟩,⟨(R Z2131 u106 106),Z6909,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2944 121),Z7531,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4548,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1580 96),Z6132,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2321,(R Z7071 u92 92),Z2321,Z2321⟩,⟨(R Z3206 u128 128),Z7804,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3583,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R Z5366 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u68 Z1862 68),Z6454,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2704 116),(R Z7245 u92 92),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u4 Z346 4),Z3778,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1228 96),(R (R Z5687 u48 48) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2008,Z6740,Z2008,Z2008⟩,⟨(R u53 Z2809 53),(R Z7412 u92 92),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4182,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1398,Z5855,Z1398,Z1398⟩,⟨Z2196,Z6934,Z2196,Z2196⟩,⟨(R u121 Z2977 121),Z7619,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4642,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),Z6194,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2365,Z7098,Z2365,Z2365⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3637,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1116,Z5411,Z1116,Z1116⟩,⟨(R u117 Z1914 117),(R Z6518 u92 92),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),Z7272,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨Z1282,(R (R Z5736 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2029,Z6785,Z2029,Z2029⟩,⟨(R u64 Z2874 64),(R Z7441 u92 92),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4306,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1496,Z5974,Z1496,Z1496⟩,⟨Z2230,(R Z6988 u92 92),Z2230,Z2230⟩,⟨(R u121 Z3028 121),(R Z7692 u92 92),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z895,(R (R Z4672 u48 48) u112 112),Z895,Z895⟩,⟨Z1724,Z6262,Z1724,Z1724⟩,⟨(R u15 Z2419 15),Z7138,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z967,(R (R Z5131 u48 48) u112 112),Z967,Z967⟩,⟨Z1788,Z6326,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7191 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3696,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1166 87),(R (R Z5525 u48 48) u112 112),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1961,Z6581,Z1961,Z1961⟩,⟨(R u117 Z2750 117),Z7335,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z464,Z3875,Z464,Z464⟩,⟨(R Z1338 u92 92),(R (R Z5799 u48 48) u112 112),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2082 u112 112),(R Z6890 u92 92),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2932 121),Z7509,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4485 u48 48) u112 112),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z6086,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2293 u112 112),Z7044,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7755,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z5188,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),Z6402,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2647 116),Z7221,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z277,Z3733,Z277,Z277⟩,⟨(R Z1208 u32 32),(R (R Z5569 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1982,Z6677,Z1982,Z1982⟩,⟨(R u117 Z2782 117),Z7385,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z546,Z4134,Z546,Z546⟩,⟨Z1379,(R (R Z5841 u48 48) u112 112),Z1379,Z1379⟩,⟨Z2143,Z6914,Z2143,Z2143⟩,⟨(R u57 Z2948 57),Z7554,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R Z4564 u48 48) u106 106) u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1586 96),Z6146,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2330,Z7076,Z2330,Z2330⟩,⟨Z3211,Z7837,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R Z5378 u106 106),Z1088,Z1088⟩,⟨(R u53 Z1874 53),Z6478,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2709 116),Z7251,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u4 Z353 4),Z3784,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R (R Z5691 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2012,Z6754,Z2012,Z2012⟩,⟨(R u117 Z2833 117),Z7419,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4254,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),Z5863,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2212,Z6938,Z2212,Z2212⟩,⟨(R u57 Z3000 57),Z7648,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4652 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z6210,Z1659,Z1659⟩,⟨(R u78 Z2383 78),(R Z7118 u92 92),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3644,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1121,(R (R Z5424 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1931,Z6536,Z1931,Z1931⟩,⟨(R u53 Z2731 53),Z7287,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3833,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1294,(R Z5757 u106 106),Z1294,Z1294⟩,⟨(R Z2052 u48 48),Z6798,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u116 Z2897 116),Z7448,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4342 u48 48) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1500,Z5990,Z1500,Z1500⟩,⟨Z2238,Z6996,Z2238,Z2238⟩,⟨(R u121 Z3038 121),(R Z7700 u92 92),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z903,Z4702,Z903,Z903⟩,⟨Z1735,Z6272,Z1735,Z1735⟩,⟨Z2439,Z7142,Z2439,Z2439⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R Z5154 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,Z6338,Z1802,Z1802⟩,⟨Z2585,Z7195,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z218 65),Z3713,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1175 87),Z5538,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1965,Z6610,Z1965,Z1965⟩,⟨(R u53 Z2754 53),(R Z7343 u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3879,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1342,Z5816,Z1342,Z1342⟩,⟨(R u57 Z2091 57),Z6898,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2936 121),(R Z7516 u92 92),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4490,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1544,Z6108,Z1544,Z1544⟩,⟨Z2299,Z7050,Z2299,Z2299⟩,⟨Z3158,Z7771,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3563,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z5325,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1839 u52 52),Z6418,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2693 116),Z7230,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u87 Z317 87),Z3739,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5576,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z1995,Z6716,Z1995,Z1995⟩,⟨(R u117 Z2786 117),Z7399,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4154,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1388 u92 92),(R (R Z5845 u48 48) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2151,Z6922,Z2151,Z2151⟩,⟨(R u57 Z2952 57),(R Z7582 u92 92),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4594 u48 48) u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u87 Z1594 87),Z6160,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2344,Z7085,Z2344,Z2344⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3595,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,Z5396,Z1101,Z1101⟩,⟨(R u53 Z1891 53),(R Z6493 u92 92),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u116 Z2715 116),Z7258,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R u68 Z367 68),Z3791,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R (R Z5718 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2021,Z6761,Z2021,Z2021⟩,⟨(R u117 Z2843 117),Z7428,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4275 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1469,Z5870,Z1469,Z1469⟩,⟨Z2219,Z6943,Z2219,Z2219⟩,⟨(R u57 Z3010 57),Z7661,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4661 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z6220,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,(R Z7124 u92 92),Z2401,Z2401⟩,Z3327⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3656,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,(R (R (R Z5466 u48 48) u106 106) u112 112),Z1126,Z1126⟩,⟨Z1939,Z6545,Z1939,Z1939⟩,⟨(R u117 Z2737 117),Z7298,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3840,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1302,Z1302⟩,⟨Z2057,Z6825,Z2057,Z2057⟩,⟨(R u57 Z2916 57),Z7457,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4374,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1518,Z6014,Z1518,Z1518⟩,⟨Z2242,Z7005,Z2242,Z2242⟩,⟨Z3052,(R Z7719 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z914,Z5080,Z914,Z914⟩,⟨Z1744,Z6284,Z1744,Z1744⟩,⟨(R (R Z2449 u79 79) u112 112),Z7176,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z5171,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,Z6362,Z1813,Z1813⟩,⟨(R u116 Z2601 116),(R Z7204 u92 92),(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨(R Z249 u14 14),Z3721,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1179 87),(R (R Z5552 u48 48) u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1969,Z6634,Z1969,Z1969⟩,⟨(R u53 Z2758 53),Z7358,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z523,Z3883,Z523,Z523⟩,⟨Z1349,(R (R Z5820 u48 48) u112 112),Z1349,Z1349⟩,⟨(R u121 Z2123 121),Z6905,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z7525,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4520,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1565 15),(R Z6126 u92 92),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2316,Z7062,Z2316,Z2316⟩,⟨Z3201,Z7787,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3575,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5339,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6436,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2699 116),(R Z7238 u92 92),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u4 Z339 4),Z3756,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),(R (R Z5656 u48 48) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2003,Z6728,Z2003,Z2003⟩,⟨Z2805,Z7405,Z2805,Z2805⟩⟩,⟨⟨(R u4 Z563 4),Z4166,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1392 u92 92),(R (R Z5849 u48 48) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2189,Z6926,Z2189,Z2189⟩,⟨(R u57 Z2956 57),Z7599,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4624 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1640 96),Z6185,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2348,Z7091,Z2348,Z2348⟩,Z3263⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3629,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R (R Z5401 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u117 Z1907 117),(R Z6502 u92 92),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z7265,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3805,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1276 121),(R (R Z5732 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2025,Z6780,Z2025,Z2025⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7435 u92 92),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4288 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1473,Z5939,Z1473,Z1473⟩,⟨Z2223,Z6961,Z2223,Z2223⟩,⟨(R u57 Z3014 57),Z7674,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z885,(R (R Z4666 u48 48) u112 112),Z885,Z885⟩,⟨Z1706,Z6236,Z1706,Z1706⟩,⟨Z2415,Z7132,Z2415,Z2415⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3680,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1157 87),(R (R Z5488 u48 48) u112 112),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1948,Z6552,Z1948,Z1948⟩,⟨(R u117 Z2741 117),Z7303,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3859,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1311,(R (R (R Z5773 u48 48) u106 106) u112 112),Z1311,Z1311⟩,⟨Z2066,Z6845,Z2066,Z2066⟩,⟨(R u57 Z2921 57),Z7464,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4394 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1530 96),Z6040,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2266,Z7031,Z2266,Z2266⟩,⟨(R u116 Z3086 116),Z7736,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z938 u23 23),Z5086,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1763 u106 106),Z6304,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2507,Z7180,Z2507,Z2507⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z956 87),Z5109,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1773,Z6318,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7188,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3690,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1163 87),(R (R Z5493 u48 48) u112 112),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1954,Z6560,Z1954,Z1954⟩,⟨(R u117 Z2747 117),Z7316,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z450,Z3868,Z450,Z450⟩,⟨(R Z1335 u92 92),(R (R Z5796 u48 48) u112 112),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2079,Z6884,Z2079,Z2079⟩,⟨(R u57 Z2929 57),(R Z7490 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4406,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1537 96),Z6070,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2290 u106 106) u112 112),Z7041,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7745,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R Z5176 u48 48) u112 112),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1818,Z6386,Z1818,Z1818⟩,⟨(R Z2635 u52 52),Z7215,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u78 Z268 78),Z3729,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1198,(R (R Z5566 u48 48) u112 112),Z1198,Z1198⟩,⟨Z1975,Z6660,Z1975,Z1975⟩,⟨(R u53 Z2763 53),Z7377,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z543,Z4126,Z543,Z543⟩,⟨Z1364,(R (R Z5838 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2137,Z6910,Z2137,Z2137⟩,⟨(R u121 Z2945 121),Z7535,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4552,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6136,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2322,Z7072,Z2322,Z2322⟩,⟨(R Z3207 u128 128),Z7805,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,Z5372,Z1082,Z1082⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6462,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2705 116),Z7248,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u4 Z347 4),Z3780,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,(R (R Z5688 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2009,Z6745,Z2009,Z2009⟩,⟨(R u53 Z2817 53),Z7413,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4184,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1415 u32 32),Z5858,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2198,(R Z6935 u92 92),Z2198,Z2198⟩,⟨(R u121 Z2979 121),Z7620,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4644,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6196,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2370 u14 14) u48 48),Z7101,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3639,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1118,Z5413,Z1118,Z1118⟩,⟨(R u117 Z1917 117),(R Z6520 u92 92),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2727 53),Z7275,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3826,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R (R Z5737 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2030,Z6787,Z2030,Z2030⟩,⟨(R u64 Z2879 64),Z7444,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4308,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1497,Z5982,Z1497,Z1497⟩,⟨Z2233,(R Z6989 u92 92),Z2233,Z2233⟩,⟨(R u121 Z3029 121),(R Z7693 u92 92),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z897,Z4678,Z897,Z897⟩,⟨Z1726,Z6264,Z1726,Z1726⟩,⟨(R u15 Z2420 15),Z7139,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,Z5137,Z970,Z970⟩,⟨Z1789,Z6330,Z1789,Z1789⟩,⟨Z2560,Z7192,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z212 65),Z3707,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1167 87),Z5528,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1962,Z6582,Z1962,Z1962⟩,⟨(R u117 Z2751 117),Z7337,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3876,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1339,(R (R Z5800 u48 48) u112 112),Z1339,Z1339⟩,⟨Z2083,Z6891,Z2083,Z2083⟩,⟨(R u121 Z2933 121),(R Z7512 u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4486 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1541 96),Z6088,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2294 u106 106) u112 112),Z7045,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7759,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3546,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),Z5192,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1831 4),(R Z6406 u92 92),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2648 116),Z7223,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z281,Z3735,Z281,Z281⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R Z5570 u48 48) u112 112),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z1984,Z6678,Z1984,Z1984⟩,⟨(R u117 Z2783 117),Z7389,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4142,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1381,(R (R Z5842 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2145,Z6917,Z2145,Z2145⟩,⟨(R u57 Z2949 57),Z7561,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4570 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z6150,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2334,Z7077,Z2334,Z2334⟩,⟨(R u64 Z3221 64),Z7843,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3591,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1090,(R Z5381 u106 106),Z1090,Z1090⟩,⟨(R u53 Z1879 53),Z6480,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u116 Z2710 116),Z7252,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u68 Z361 68),Z3786,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1250 57),(R (R Z5692 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2013,Z6756,Z2013,Z2013⟩,⟨(R u117 Z2834 117),(R Z7423 u92 92),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z595 u92 92),Z4258,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1447,Z5864,Z1447,Z1447⟩,⟨Z2215,Z6939,Z2215,Z2215⟩,⟨(R u57 Z3001 57),Z7656,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4656 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z6212,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u78 Z2384 78),(R Z7119 u92 92),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3647,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1123,Z5430,Z1123,Z1123⟩,⟨Z1933,Z6537,Z1933,Z1933⟩,⟨(R u53 Z2732 53),Z7295,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3835,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,(R (R (R Z5761 u48 48) u106 106) u112 112),Z1296,Z1296⟩,⟨(R Z2054 u48 48),Z6803,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u116 Z2898 116),Z7449,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4344 u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1505,Z5998,Z1505,Z1505⟩,⟨Z2239,Z6997,Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R Z7701 u92 92),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z908,Z4714,Z908,Z908⟩,⟨Z1736,Z6278,Z1736,Z1736⟩,⟨Z2441,Z7167,Z2441,Z2441⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z5158 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1803,Z6340,Z1803,Z1803⟩,⟨(R u116 Z2598 116),Z7196,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u65 Z219 65),Z3716,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1176 87),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1966,Z6614,Z1966,Z1966⟩,⟨(R u53 Z2755 53),(R Z7347 u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z493,Z3880,Z493,Z493⟩,⟨Z1344,(R (R Z5817 u48 48) u112 112),Z1344,Z1344⟩,⟨(R u57 Z2093 57),Z6901,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2937 121),(R Z7519 u92 92),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4498,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u78 Z1545 78),Z6110,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2302,Z7053,Z2302,Z2302⟩,⟨(R u64 Z3170 64),Z7772,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3566,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z5326,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),Z6422,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2694 116),Z7232,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z329 u79 79),Z3741,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5582,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z1998,Z6719,Z1998,Z1998⟩,⟨(R u117 Z2787 117),(R Z7400 u92 92),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4158,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1389 u92 92),(R (R Z5846 u48 48) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2154,Z6923,Z2154,Z2154⟩,⟨(R u57 Z2953 57),(R Z7584 u92 92),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4596 u48 48) u112 112),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u87 Z1597 87),Z6170,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2345,Z7086,Z2345,Z2345⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R (R Z5397 u48 48) u112 112),Z1103,Z1103⟩,⟨(R u117 Z1900 117),(R Z6494 u92 92),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2716 116),Z7259,(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R u68 Z371 68),Z3792,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),Z5723,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2022,Z6775,Z2022,Z2022⟩,⟨(R u117 Z2844 117),Z7430,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4282,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1470,Z5871,Z1470,Z1470⟩,⟨Z2220,(R Z6948 u92 92),Z2220,Z2220⟩,⟨(R u57 Z3011 57),Z7663,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z859,(R (R Z4662 u48 48) u112 112),Z859,Z859⟩,⟨(R u65 Z1694 65),Z6222,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2412,Z7128,Z2412,Z2412⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3674,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,(R (R Z5474 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1942,Z6546,Z1942,Z1942⟩,⟨(R u117 Z2738 117),Z7299,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3841,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1304,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1304,Z1304⟩,⟨Z2059,(R Z6836 u92 92),Z2059,Z2059⟩,⟨(R u57 Z2917 57),Z7458,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4382 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 Z1527 96),Z6020,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2244,Z7006,Z2244,Z2244⟩,⟨Z3068,(R Z7720 u92 92),Z3068,Z3068⟩⟩,⟨⟨Z915,(R (R Z5081 u48 48) u112 112),Z915,Z915⟩,⟨(R Z1760 u106 106),Z6294,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7177 u92 92),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R (R Z5172 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,Z6364,Z1814,Z1814⟩,⟨(R u116 Z2602 116),Z7205,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R Z250 u14 14),Z3722,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1180 87),Z5553,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1971,Z6638,Z1971,Z1971⟩,⟨(R u53 Z2759 53),Z7359,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z529,Z3884,Z529,Z529⟩,⟨Z1352,(R (R Z5821 u48 48) u112 112),Z1352,Z1352⟩,⟨(R u121 Z2125 121),(R Z6906 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),Z7526,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4524,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1566,(R Z6128 u92 92),Z1566,Z1566⟩,⟨Z2318,Z7064,Z2318,Z2318⟩,⟨Z3203,Z7788,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3579,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5356 u48 48) u112 112),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1857 68),Z6440,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2700 116),(R Z7239 u92 92),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u4 Z340 4),Z3763,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1223 96),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2004,Z6733,Z2004,Z2004⟩,⟨Z2806,Z7407,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z564 4),Z4168,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1393,(R (R Z5850 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2193,Z6928,Z2193,Z2193⟩,⟨(R u121 Z2973 121),Z7601,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4626,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1646 96),Z6186,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2353,Z7092,Z2353,Z2353⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3632,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1113,(R (R Z5402 u48 48) u112 112),Z1113,Z1113⟩,⟨(R u117 Z1909 117),(R Z6506 u92 92),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2722 53),Z7266,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3806,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1277 121),(R (R Z5733 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2026,Z6781,Z2026,Z2026⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7438 u92 92),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R Z651 u79 79),Z4290,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1476,Z5942,Z1476,Z1476⟩,⟨Z2224,Z6976,Z2224,Z2224⟩,⟨(R u57 Z3015 57),Z7682,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z887,(R (R Z4668 u48 48) u112 112),Z887,Z887⟩,⟨Z1712,Z6246,Z1712,Z1712⟩,⟨(R u15 Z2416 15),Z7133,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3352⟩⟩,⟨⟨⟨Z175,Z3682,Z175,Z175⟩,⟨(R u87 Z1158 87),(R (R Z5489 u48 48) u112 112),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1949,Z6553,Z1949,Z1949⟩,⟨(R u117 Z2742 117),Z7304,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3860,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,(R Z5784 u106 106),Z1313,Z1313⟩,⟨Z2068,Z6852,Z2068,Z2068⟩,⟨(R u57 Z2922 57),Z7475,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4395 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1532 78),Z6042,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2267 u48 48),Z7037,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u116 Z3092 116),Z7737,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z940 u23 23),Z5087,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1764 u106 106),(R Z6306 u92 92),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7181,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3469,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,Z5111,Z958,Z958⟩,⟨Z1782,Z6320,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7189,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3691,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1164 87),Z5506,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1955,Z6570,Z1955,Z1955⟩,⟨(R u117 Z2748 117),Z7317,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3873,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1336 u92 92),(R (R Z5797 u48 48) u112 112),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2080 u112 112),Z6885,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2930 121),Z7491,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4474 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z6074,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z7042 u92 92),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7750,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5177 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u4 Z1822 4),Z6388,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z7217,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z269 78),Z3730,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5567 u48 48) u112 112),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z1976,Z6664,Z1976,Z1976⟩,⟨(R u117 Z2780 117),Z7380,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4128,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1367,(R (R Z5839 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2138,Z6911,Z2138,Z2138⟩,⟨Z2946,Z7536,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z716 15),(R Z4558 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1583 96),Z6138,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2325,Z7073,Z2325,Z2325⟩,⟨(R Z3208 u128 128),Z7812,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1084,(R (R (R Z5375 u48 48) u106 106) u112 112),Z1084,Z1084⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6468,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2706 116),Z7249,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u4 Z351 4),Z3782,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R (R Z5689 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2010,Z6749,Z2010,Z2010⟩,⟨(R u53 Z2818 53),Z7414,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4186,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1418,Z5859,Z1418,Z1418⟩,⟨Z2207,Z6936,Z2207,Z2207⟩,⟨(R u121 Z2981 121),Z7627,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z811,Z4648,Z811,Z811⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6197,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R (R Z2372 u14 14) u48 48),Z7108,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3641,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1119,Z5414,Z1119,Z1119⟩,⟨Z1924,(R Z6524 u92 92),Z1924,Z1924⟩,⟨(R u53 Z2728 53),Z7279,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3827,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1291,Z5752,Z1291,Z1291⟩,⟨Z2033,Z6789,Z2033,Z2033⟩,⟨(R Z2882 u52 52),Z7445,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u78 Z683 78),Z4322,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1498,(R Z5986 u92 92),Z1498,Z1498⟩,⟨Z2236,Z6992,Z2236,Z2236⟩,⟨(R u121 Z3036 121),(R Z7694 u92 92),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z899,Z4686,Z899,Z899⟩,⟨Z1729,Z6268,Z1729,Z1729⟩,⟨(R u15 Z2421 15),Z7140,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3473,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R (R Z5141 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1791,Z6334,Z1791,Z1791⟩,⟨(R Z2581 u52 52),Z7193,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u65 Z213 65),Z3710,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1169 87),Z5531,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1963,Z6602,Z1963,Z1963⟩,⟨(R u117 Z2752 117),Z7339,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3877,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1340 u92 92),(R (R Z5801 u48 48) u112 112),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u57 Z2086 57),Z6893,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),(R Z7513 u92 92),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4487 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z6092,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2295,Z7047,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7760,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3547,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),Z5315,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),Z6409,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2649 116),(R Z7227 u92 92),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u15 Z290 15),Z3737,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u87 Z1211 87),(R (R Z5571 u48 48) u112 112),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1985,Z6690,Z1985,Z1985⟩,⟨(R u117 Z2784 117),Z7392,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4146,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1384,(R (R Z5843 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2147,Z6920,Z2147,Z2147⟩,⟨(R u57 Z2950 57),Z7575,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4584 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u87 Z1590 87),Z6154,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2336,Z7078,Z2336,Z2336⟩,Z3237⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3593,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1093,(R (R Z5383 u48 48) u112 112),Z1093,Z1093⟩,⟨(R u53 Z1885 53),Z6482,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u116 Z2713 116),Z7253,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u68 Z365 68),Z3787,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1251 57),(R (R (R Z5710 u48 48) u106 106) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2014,Z6758,Z2014,Z2014⟩,⟨(R u117 Z2835 117),Z7426,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z599,Z4266,Z599,Z599⟩,⟨Z1448,Z5868,Z1448,Z1448⟩,⟨Z2216,Z6940,Z2216,Z2216⟩,⟨(R u57 Z3002 57),Z7657,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4658 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1680,Z6213,Z1680,Z1680⟩,⟨(R u78 Z2394 78),(R Z7122 u92 92),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3323⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3649,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,(R (R Z5447 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1935,Z6538,Z1935,Z1935⟩,⟨(R u53 Z2735 53),(R Z7296 u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3837,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,(R Z5767 u106 106),Z1299,Z1299⟩,⟨(R Z2055 u48 48),Z6821,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u116 Z2904 116),Z7450,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u78 Z687 78),Z4354,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1507,Z6000,Z1507,Z1507⟩,⟨Z2240,Z6998,Z2240,Z2240⟩,⟨(R u121 Z3040 121),(R Z7702 u92 92),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z911,Z5076,Z911,Z911⟩,⟨Z1737,Z6280,Z1737,Z1737⟩,⟨Z2444,Z7173,Z2444,Z2444⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z5163,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R Z6358 u92 92),Z1805,Z1805⟩,⟨(R u116 Z2599 116),Z7198,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z225,Z3718,Z225,Z225⟩,⟨(R u87 Z1177 87),(R Z5547 u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1967,Z6616,Z1967,Z1967⟩,⟨(R u53 Z2756 53),(R Z7349 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z512 15),Z3881,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1346,(R (R Z5818 u48 48) u112 112),Z1346,Z1346⟩,⟨(R u57 Z2095 57),Z6902,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),Z7522,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4506,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u78 Z1546 78),Z6112,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2306,Z7056,Z2306,Z2306⟩,⟨(R u64 Z3174 64),Z7773,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3568,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),Z5328,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),Z6426,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2696 116),Z7234,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z334,Z3743,Z334,Z334⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5583,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2001,Z6721,Z2001,Z2001⟩,⟨(R u117 Z2788 117),Z7401,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4162 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1390 u92 92),(R (R Z5847 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2157,Z6924,Z2157,Z2157⟩,⟨(R u57 Z2954 57),Z7588,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4614,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1634 96),Z6173,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2346,Z7087,Z2346,Z2346⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3613,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R (R Z5399 u48 48) u112 112),Z1105,Z1105⟩,⟨(R u117 Z1903 117),(R Z6496 u92 92),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2717 116),Z7261,(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨(R u68 Z372 68),Z3801,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R Z5725 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2023,Z6776,Z2023,Z2023⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7431,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4286 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1471,Z5914,Z1471,Z1471⟩,⟨Z2221,Z6949,Z2221,Z2221⟩,⟨(R u57 Z3012 57),Z7664,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z864,(R (R Z4663 u48 48) u112 112),Z864,Z864⟩,⟨(R u65 Z1698 65),Z6224,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,Z7129,Z2413,Z2413⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3675,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,Z5479,Z1128,Z1128⟩,⟨Z1945,Z6549,Z1945,Z1945⟩,⟨(R u117 Z2739 117),Z7300,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,(R (R (R Z5771 u48 48) u106 106) u112 112),Z1305,Z1305⟩,⟨Z2060,Z6839,Z2060,Z2060⟩,⟨(R u57 Z2918 57),Z7462,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4390,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1528 96),Z6034,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2245,Z7011,Z2245,Z2245⟩,⟨(R u64 Z3071 64),(R Z7727 u92 92),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z916,Z5082,Z916,Z916⟩,⟨Z1761,Z6298,Z1761,Z1761⟩,⟨(R (R Z2451 u79 79) u112 112),Z7178,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z5173 u48 48) u112 112),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1815,Z6370,Z1815,Z1815⟩,⟨Z2611,Z7206,Z2611,Z2611⟩⟩,⟨⟨(R Z254 u14 14),Z3725,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1181 87),(R (R Z5559 u48 48) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1972,Z6644,Z1972,Z1972⟩,⟨(R u53 Z2760 53),Z7365,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z535,Z3885,Z535,Z535⟩,⟨Z1353,(R (R Z5822 u48 48) u112 112),Z1353,Z1353⟩,⟨(R u121 Z2126 121),Z6907,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),Z7527,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4526 u48 48) u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1569 15),Z6129,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2319,Z7068,Z2319,Z2319⟩,⟨Z3204,Z7791,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3581,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),Z5361,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),(R Z6450 u92 92),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2701 116),(R Z7242 u92 92),(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u4 Z341 4),Z3775,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1224,(R (R Z5673 u48 48) u112 112),Z1224,Z1224⟩,⟨Z2005,Z6734,Z2005,Z2005⟩,⟨(R u53 Z2807 53),Z7408,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4170,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,(R (R Z5851 u48 48) u112 112),Z1396,Z1396⟩,⟨Z2194,Z6929,Z2194,Z2194⟩,⟨(R u121 Z2974 121),Z7602,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z758,Z4628,Z758,Z758⟩,⟨(R u96 (R Z1653 u92 92) 96),Z6188,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2354,(R Z7096 u92 92),Z2354,Z2354⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3633,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,Z5406,Z1114,Z1114⟩,⟨(R u117 Z1911 117),(R Z6510 u92 92),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2724 53),Z7267,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3808,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R (R Z5734 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2027,(R Z6782 u92 92),Z2027,Z2027⟩,⟨Z2859,(R Z7439 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z679 78),Z4292,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1490,Z5970,Z1490,Z1490⟩,⟨Z2225,Z6979,Z2225,Z2225⟩,⟨(R u121 Z3026 121),(R Z7688 u92 92),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z888,(R (R Z4670 u48 48) u112 112),Z888,Z888⟩,⟨Z1714,Z6248,Z1714,Z1714⟩,⟨(R u15 Z2417 15),Z7134,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3684,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1160 87),(R (R Z5490 u48 48) u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1950,Z6554,Z1950,Z1950⟩,⟨(R u117 Z2743 117),Z7308,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3861,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1319,(R Z5785 u106 106),Z1319,Z1319⟩,⟨Z2072,Z6860,Z2072,Z2072⟩,⟨(R u57 Z2926 57),Z7476,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4396 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1533,Z6044,Z1533,Z1533⟩,⟨Z2276,Z7038,Z2276,Z2276⟩,⟨(R (R Z3101 u92 92) u128 128),Z7738,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z941,(R Z5092 u106 106),Z941,Z941⟩,⟨Z1765,(R Z6308 u92 92),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7182,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32936 ok32936)
